import Telos.Core.Node.Print
import Telos.Core.Node.Key
import Telos.Core.Node.FastType
import Telos.Core.Node.Shared
import Telos.Frontend.Elab
import Telos.Preprocess.Options
import Telos.Core.Profile

/-!
# SMT-LIB scripts

Reads an SMT-LIB script of declarations, `(simplify t)` and `(assert t)` commands,
as cvc5 accepts. `Telos/Frontend/Simplify.lean` rewrites each simplified `t`;
`Telos/Frontend/PostAsserts.lean` preprocesses the assertions.

Terms are read into nodes directly (`Telos/Frontend/Elab.lean`), as Logos's
parser reads them: the symbols of CPC are those of its table, so a term means
what it means in a CPC proof. The script is first read up to its terms
(`prepareScript`): declarations and commands are recorded, and the terms to
read (`items`) are collected with the declarations as the reader's inputs.
`telos-reader-check` (`ReaderCheck/`) reads the same items through Logos's
parser and checks that the two agree. Only proof output uses that parser in telos.

Supported commands: `declare-const`, `declare-fun`, `declare-sort`,
`define-sort`, `declare-datatypes` and `declare-datatype`, `define-fun`,
`simplify`, `assert`, `check-sat`, `set-logic` and `set-option` (cvc5's options,
with safe mode's rules: `Cvc5Options.lean`). After the `check-sat`, `get-model`,
`get-value`, `get-proof`, `echo` and `get-info` are also supported (`Run.lean`).
`set-info` and `exit` are ignored.
Scripts of `simplify` queries have no assertions. Otherwise a script has one
query: its assertions, then `check-sat`. Incremental scripts are not supported
(no assertion after a `check-sat`, no `push`, `pop`, `check-sat-assuming` or
`reset`).
The term reader handles indexed literals `(_ bvN w)` and `(_ char #xN)`.
A `define-fun` is a macro, as Eunoia's `define`: its uses are expanded when the
script is read, and it is not recorded.
Everything else is an error. Logos's datatypes have no constructor or selector
names; the front end reads them from the declarations, for printing
(`DtNames`).
-/

namespace Telos.Frontend

/-- SMT-LIB's implicit casts of mixed arithmetic, as cvc5's parser makes them
(Logos's typing has none): an integer argument of `/`, or of an operation or
comparison with a real argument, or a branch of an `ite` with a real one, is
cast with `to_real` (an integer constant becomes the rational); `to_real` of a
real is dropped. Not part of the theorems, which are about the result (`TRUSTED.md`). -/
def castMixedArith (n : Node) : Node :=
  n.rebuild fun op cs =>
    let k := op.getKind
    let isR := fun (c : Node) => c.typeHint == some .real
    let isI := fun (c : Node) => c.typeHint == some .integer
    let toR := fun (c : Node) => if !isI c then c else match c with
      | .const (.integer i) => .const (.rational i)
      | c => Node.mkNode .TO_REAL #[c]
    if k == .TO_REAL && cs.size == 1 && isR cs[0]! then cs[0]!
    else if k == .DIVISION then .app op (cs.map toR)
    else if [Kind.ADD, .SUB, .MULT, .LT, .LEQ, .GT, .GEQ, .EQUAL, .DISTINCT].contains k &&
        cs.any isR && cs.any isI then .app op (cs.map toR)
    else if k == .ITE && cs.size == 3 && ((isR cs[1]! && isI cs[2]!) || (isI cs[1]! && isR cs[2]!)) then
      .app op #[cs[0]!, toR cs[1]!, toR cs[2]!]
    else .app op cs

/-- One `(simplify t)` of a script, read back. -/
structure Query where
  /-- The term as written. -/
  source : String
  /-- The term as a node, or why it could not be read. -/
  node : Except String Node

/-- One `(assert t)` of a script, read back, with defined functions expanded. -/
structure Assertion where
  /-- The term as written. -/
  source : String
  /-- The term as a node, or why it could not be read. -/
  node : Except String Node
  /-- `node` with the implicit casts of mixed arithmetic (`castMixedArith`). -/
  cast : Except String Node
  /-- The values its `let`s bind, in the order read (`Elab.State.letValues`),
  with the casts. In a script with definitions, as cvc5's parser reads them,
  and then the assertion so read (`Elab.readParsed`). -/
  lets : Array Node

/-- An assertion read as `node`, whose `let`s bind the values `lets`. The casts
are made in all of them at once, so that the values and the assertion share
their terms in memory: the order of node ids is looked up for the terms of the
assertion, and two copies are equal only by a comparison in full. -/
def Assertion.ofRead (source : String) (node : Except String Node) (lets : Array Node) : Assertion :=
  match node with
  | .error e => ⟨source, node, .error e, #[]⟩
  | .ok n =>
    let cs := (castMixedArith (Node.mkNode .AND (lets.push n))).getChildren
    ⟨source, node, .ok (cs.back?.getD n), cs.pop⟩

/-- A declared symbol: its name and its declaration as cvc5 prints it in a
benchmark (`declare-fun`, `declare-sort`, `declare-datatypes`). A datatype
declaration declares several names. With the numbers of assertions and of
definitions before it, for the order of node ids. -/
structure Symbol where
  names : List String
  decl : String
  asserts : Nat := 0
  defs : Nat := 0

/-- What an item of the script (a term read) is (`Prepared.items`). -/
inductive ItemKind where
  | assert
  | simplify
  /-- A term of a `get-value`. -/
  | value
  /-- A declared constant or function, read back for its type. -/
  | decl
  deriving BEq, Inhabited

/-- A command of a script that produces output, in order (`telos FILE` runs
them as cvc5 does: `Telos/Frontend/Run.lean`). -/
inductive Command where
  | checkSat
  | getModel
  | getProof
  /-- `(get-value (t₁ … tₙ))`: the terms, read back. -/
  | getValue (terms : List Query)
  | simplify (q : Query)
  | echo (s : String)
  | getInfo (key : String)
  /-- `check-sat-assuming`, with its source: a query telos does not support. -/
  | checkSatAssuming (src : String)
  /-- Another command telos does not support, with its source: an error when run. -/
  | unsupported (src : String)
  deriving Inhabited

/-- A script, read. -/
structure Script where
  /-- The declarations, as written; they head each printed proof. -/
  decls : List String
  names : Eunoia.Names
  queries : List Query
  dtNames : DtNames := {}
  /-- Declared uninterpreted sorts of arity zero and their reader IDs. -/
  declaredSorts : Array (String × Nat) := #[]
  assertions : List Assertion := []
  /-- The logic of `set-logic`. -/
  logic : Option String := none
  /-- The decision mode of `(set-option :decision MODE)`, if any. -/
  decision : Option String := none
  /-- The declared sorts, datatypes and constants, in order. -/
  symbols : List Symbol := []
  /-- The declared constants and functions, read back: their names and nodes
  (`Node.var`, with their types), in order. -/
  declared : List (String × Node) := []
  /-- The commands that produce output, in order. -/
  commands : List Command := []
  /-- `(set-option :produce-models true)`. -/
  produceModels : Bool := false
  /-- `(set-option :produce-proofs true)`. -/
  produceProofs : Bool := false
  /-- Every `(set-option :key value)`, in order (`Cvc5Options.lean` checks and
  applies them with the command line's). -/
  options : Array (String × String) := #[]
  /-- The definitions as cvc5's parser reads them, each with the number of
  assertions before it, for the order of node ids (`DefinitionOrder.lean`). -/
  definitions : Array (Nat × Elab.Definition) := #[]
  /-- The declared constructors without fields, as terms (`Elab.State.nullaryCons`),
  also for the order of node ids. -/
  nullaryCons : List Node := []
  /-- The reader's warnings (`Elab.State.warnings`), silenced by `-q`. -/
  warnings : Array String := #[]

/-- The terms of the script's `get-value` commands. -/
def Script.valueTerms (sc : Script) : List Node :=
  sc.commands.flatMap fun
    | .getValue ts => ts.filterMap fun q => q.node.toOption
    | _ => []

def ignored : List String := ["set-option", "set-info", "exit"]

/-! ## Commands and notations read as others

SMT-LIB notations that cvc5 reads, written as what Logos's parser reads, before
the script is read (`desugar`): `define-sort` (a sort macro, expanded),
`define-const` (a `define-fun`), a term named by `(! t :named n)` outside
binders (`n` is then a `define-fun` after the command), a quoted symbol `|x|`
of a simple symbol `x` (`x`), `(as c T)` of a Boolean or of a declared symbol
that is not overloaded (`c`), and cvc5's legacy tester `(is-C t)` of a
constructor `C` (`((_ is C) t)`). -/

/-- A sort macro (`define-sort`): its name, its parameters and its body, in which
the macros before it are expanded. -/
structure SortMacro where
  name : String
  params : List String
  body : Sexp

/-- The sort `s` with its macros expanded. No parameter has the name of a sort
(`newSortNames`), so that an expansion captures nothing. -/
def expandSort (ms : List SortMacro) : Sexp → Except String Sexp
  | .atom a => match ms.find? (·.name == Elab.canon a) with
    | some ⟨_, [], body⟩ => return body
    | some _ => throw s!"the sort {a} is used without arguments"
    | none => return .atom a
  | .expr (.atom h :: args) => do
    if h == "_" then return .expr (.atom h :: args)
    let args ← args.attach.mapM fun ⟨x, _⟩ => expandSort ms x
    let some m := ms.find? (·.name == Elab.canon h) | return .expr (.atom h :: args)
    if m.params.isEmpty || m.params.length != args.length then
      throw s!"{h} is applied to {args.length} sorts"
    return subst (m.params.zip args) m.body
  | s => return s
where
  subst (σ : List (String × Sexp)) : Sexp → Sexp
    | .atom a => ((σ.find? (·.1 == Elab.canon a)).map (·.2)).getD (.atom a)
    | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => subst σ x)

/-- The variables of a binder, or the selectors of a constructor, with the
macros of their sorts expanded. -/
def expandSorted (ms : List SortMacro) (xs : List Sexp) : Except String (List Sexp) :=
  xs.mapM fun
    | .expr [x, T] => return .expr [x, ← expandSort ms T]
    | x => return x

/-- The term `s` with the macros of its sorts expanded: those of the variables
of its quantifiers, and of `(as t T)`. A macro is no term, and a term may have
its name. -/
def expandTermSorts (ms : List SortMacro) : Sexp → Except String Sexp
  | .atom a => return .atom a
  | .expr xs => do
    let ys ← xs.attach.mapM fun ⟨x, _⟩ => expandTermSorts ms x
    match xs, ys with
    | [.atom "as", _, T], [_, t, _] => return .expr [.atom "as", t, ← expandSort ms T]
    | [.atom q, .expr vs, _], [_, _, body] =>
      if q == "forall" || q == "exists" then
        return .expr [.atom q, .expr (← expandSorted ms vs), body]
      return .expr ys
    | _, _ => return .expr ys

/-- The command `s` with its sort macros expanded. -/
def expandSorts (ms : List SortMacro) (s : Sexp) : Except String Sexp := do
  if ms.isEmpty then return s
  match s with
  | .expr [.atom "declare-const", x, T] => return .expr [.atom "declare-const", x, ← expandSort ms T]
  | .expr [.atom "declare-fun", f, .expr args, T] =>
    return .expr [.atom "declare-fun", f, .expr (← args.mapM (expandSort ms)), ← expandSort ms T]
  | .expr [.atom "define-const", x, T, t] =>
    return .expr [.atom "define-const", x, ← expandSort ms T, ← expandTermSorts ms t]
  | .expr [.atom "define-fun", f, .expr ps, T, t] =>
    return .expr [.atom "define-fun", f, .expr (← expandSorted ms ps), ← expandSort ms T, ← expandTermSorts ms t]
  | .expr [.atom "declare-datatype", x, body] => return .expr [.atom "declare-datatype", x, ← datatype body]
  | .expr [.atom "declare-datatypes", ds, .expr bodies] =>
    return .expr [.atom "declare-datatypes", ds, .expr (← bodies.mapM datatype)]
  | s => expandTermSorts ms s
where
  datatype : Sexp → Except String Sexp
    | .expr [.atom "par", ps, .expr cs] => return .expr [.atom "par", ps, .expr (← cs.mapM constructor)]
    | .expr cs => return .expr (← cs.mapM constructor)
    | s => return s
  constructor : Sexp → Except String Sexp
    | .expr (c :: sels) => return .expr (c :: (← expandSorted ms sels))
    | c => return c

/-- The names that the command `s` gives to sorts, and to parameters of sorts. -/
def newSortNames : Sexp → List String × List String
  | .expr [.atom "declare-sort", x, _] => (atoms [x], [])
  | .expr [.atom "define-sort", x, .expr ps, _] => (atoms [x], atoms ps)
  | .expr [.atom "declare-datatype", x, body] => (atoms [x], params body)
  | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] =>
    (atoms (ds.filterMap fun | .expr (x :: _) => some x | _ => none), bodies.flatMap params)
  | _ => ([], [])
where
  atoms (xs : List Sexp) : List String := xs.filterMap fun | .atom a => some (Elab.varName a) | _ => none
  params : Sexp → List String
    | .expr [.atom "par", .expr ps, _] => atoms ps
    | _ => []

/-- A quoted symbol `|x|` that needs no bars, as `x`. -/
def unquote (a : String) : String :=
  if 3 ≤ a.length && a.front == '|' && a.back == '|' then
    let x := ((a.drop 1).dropEnd 1).toString
    if isUnquotedSymbol x && !Elab.reserved x then x else a
  else a

/-- The terms named by `(! t :named n)` in `s`, outside binders. -/
def namedTerms : Sexp → List (String × Sexp)
  | .expr [.atom "!", t, .atom ":named", .atom n] => namedTerms t ++ [(n, t)]
  | .expr xs =>
    let binder := match xs.head? with
      | some (.atom q) => ["forall", "exists", "let", "lambda"].contains q
      | _ => false
    if binder then [] else xs.attach.flatMap fun ⟨x, _⟩ => namedTerms x
  | _ => []

/-- The term notations above, in `s`, with the constructors `cons` (a legacy
tester `is-C` is one only if `is-C` is not a declared symbol). An ascription of
one of the constants `declared` is dropped, which are not overloaded: that of an
overloaded one tells which it is. -/
def termNotations (cons : List String) (declared : String → Bool) : Sexp → Sexp
  | .atom a => .atom (unquote a)
  | .expr [.atom "as", .atom c, T] =>
    if declared (unquote c) || ((T matches .atom "Bool") && (c == "true" || c == "false")) then .atom (unquote c)
    else .expr [.atom "as", .atom (unquote c), T]
  | .expr (.atom h :: args) =>
    let args := args.attach.map fun ⟨x, _⟩ => termNotations cons declared x
    let c := (h.drop 3).toString
    if h.startsWith "is-" && cons.contains c then
      .expr (.expr [.atom "_", .atom "is", .atom c] :: args)
    else .expr (.atom (unquote h) :: args)
  | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => termNotations cons declared x)

/-- `s` with the atoms of `σ` replaced (under binders that do not rebind
them). -/
def substAtoms (σ : List (String × Sexp)) : Sexp → Sexp
  | .atom a => match σ.find? (·.1 == a) with
    | some (_, t) => t
    | none => .atom a
  | .expr [.atom q, .expr bs, body] =>
    if ["forall", "exists", "let", "lambda"].contains q then
      let bound := bs.filterMap fun b => match b with
        | .expr (.atom x :: _) => some x
        | _ => none
      let σ' := σ.filter fun (x, _) => !bound.contains x
      let bs := if q != "let" then bs else bs.attach.map fun ⟨b, h⟩ => match b, h with
        | .expr [x, t], _ => .expr [x, substAtoms σ t]
        | b, _ => b
      .expr [.atom q, .expr bs, substAtoms σ' body]
    else .expr [.atom q, .expr (bs.attach.map fun ⟨x, _⟩ => substAtoms σ x), substAtoms σ body]
  | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => substAtoms σ x)
termination_by s => sizeOf s
decreasing_by all_goals sexp_decreasing

/-- `s` without the names of its terms (`(! t :named n)`). -/
def stripNames : Sexp → Sexp
  | .expr [.atom "!", t, .atom ":named", .atom _] => stripNames t
  | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => stripNames x)
  | a => a

/-- `s` without any annotation but those of quantifiers (their patterns). -/
def stripAttrs : Sexp → Sexp
  | .expr [.atom q, .expr vs, .expr (.atom "!" :: t :: as)] =>
    if q == "forall" || q == "exists" then
      .expr [.atom q, .expr vs, .expr (.atom "!" :: stripAttrs t :: as)]
    else .expr [.atom q, stripAttrs (.expr vs), stripAttrs t]
  | .expr (.atom "!" :: t :: _) => stripAttrs t
  | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => stripAttrs x)
  | a => a

/-- The atoms of `s`, counted. -/
def countAtoms (m : Std.HashMap String Nat) : Sexp → Std.HashMap String Nat
  | .atom a => m.alter a fun k => some (k.getD 0 + 1)
  | .expr xs => xs.attach.foldl (fun m ⟨x, _⟩ => countAtoms m x) m

/-- The constructors a datatype declaration declares. -/
def declaredCons : Sexp → List String
  | .expr [.atom "declare-datatypes", _, .expr bodies] => bodies.flatMap consOf
  | .expr [.atom "declare-datatype", _, body] => consOf body
  | _ => []
where
  consOf : Sexp → List String
    | .expr [.atom "par", _, .expr cs] => cs.filterMap name
    | .expr cs => cs.filterMap name
    | _ => []
  name : Sexp → Option String
    | .expr (.atom c :: _) => some c
    | .atom c => some c
    | _ => none

/-- **The commands, desugared** (see above). -/
def desugar (ss : List Sexp) : Except String (List Sexp) := do
  let mut macros : List SortMacro := []
  -- the names of sorts, as cvc5's parser has them: none is given twice
  let mut sorts : Std.HashSet String := sortsOf "ALL"
  let mut cons : List String := []
  -- the symbols `is-C` the script declares (not legacy testers)
  let mut userIs : List String := []
  let mut out : Array Sexp := #[]
  -- the symbols, and whether each is a constant that is not overloaded
  let mut declared : Std.HashMap String Bool := {}
  let atoms : Std.HashMap String Nat := ss.foldl countAtoms {}
  for s in ss do
    if let .expr [.atom "set-logic", .atom l] := s then sorts := sortsOf l
    let (names, params) := newSortNames s
    if let some x := (names ++ params).find? sorts.contains then
      throw s!"Symbol '{x}' previously declared as a type"
    sorts := sorts.insertMany names
    match s with
    | .expr [.atom "define-sort", .atom n, .expr ps, body] =>
      let ps := ps.filterMap fun | .atom p => some (Elab.canon p) | _ => none
      macros := ⟨Elab.canon n, ps, ← expandSort macros body⟩ :: macros
      continue
    | _ => pure ()
    match s with
    | .expr (.atom d :: .atom x :: _) =>
      if (d == "declare-fun" || d == "declare-const" || d == "define-fun" || d == "define-const") &&
          x.startsWith "is-" then
        userIs := (x.drop 3).toString :: userIs
    | _ => pure ()
    match s with
    | .expr (.atom d :: .atom x :: _) =>
      let isConst := d == "declare-fun" || d == "declare-const"
      if isConst || d == "define-fun" || d == "define-const" then
        declared := declared.alter (unquote x) fun k => some (isConst && k.isNone)
    | _ => pure ()
    let s := termNotations (cons.filter (!userIs.contains ·)) (declared.getD · false) (← expandSorts macros s)
    let s := match s with
      | .expr [.atom "define-const", n, ty, t] => .expr [.atom "define-fun", n, .expr [], ty, t]
      | s => s
    cons := cons ++ declaredCons s
    declared := declared.insertMany ((declaredCons s).map (·, false))
    -- the named terms of a command that are used, in it or (as definitions after
    -- it) in the next ones
    let names := match s with
      | .expr [.atom "assert", t] => namedTerms t
      | .expr [.atom "define-fun", _, .expr [], _, t] => namedTerms t
      | _ => []
    let names := (names.filter fun (n, _) => atoms.getD n 0 > 1).map fun (n, t) => (n, stripNames t)
    let here := countAtoms {} s
    let s := if names.any fun (n, _) => here.getD n 0 > 1 then
        names.foldl (fun s σ => substAtoms [σ] s) (stripNames s)
      else s
    let s := match s with
      | .expr [.atom "define-fun", f, args, ty, t] => .expr [.atom "define-fun", f, args, ty, stripAttrs t]
      | s => s
    out := out.push s
    declared := declared.insertMany (names.map fun (n, _) => (n, false))
    for (n, t) in names do
      out := out.push (.expr [.atom "define-fun", .atom n, .expr [], .atom "Bool", stripAttrs t])
  return out.toList
where
  sortsOf (logic : String) : Std.HashSet String :=
    .ofList (((Preprocess.Logic.parse logic).toOption.getD {}).sortNames)

/-- `(and t)`, `(or t)`, `(+ t)` and `(* t)` written as `t`, as cvc5's parser
reads them (Logos's would read `(and t true)`, which telos does not). -/
def unaryOps : Sexp → Sexp
  | .expr [.atom op, t] =>
    if ["and", "or", "+", "*"].contains op then unaryOps t else .expr [.atom op, unaryOps t]
  | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => unaryOps x)
  | a => a

/-! ## cvc5's numerals

cvc5 prints a constant of type `Real` with an integral value as an integer
numeral (`1`), a negative constant as `(- 1)`, and a non-integral one as
`(/ 3 2)` or `(/ (- 3) 2)`. Read as terms, these are ill typed in CPC next to
reals (`(>= x 1)` for a real `x`), and they are not constants. When reading
cvc5's output (`--no-preprocess`, replay), `cvc5Numerals` writes them as the
literals they denote: `-1` for an integer, `3/2` (with `n/1` for an integral
value) for a real, which Logos's parser reads as constants. -/

/-- The arithmetic type of a term, as far as `cvc5Numerals` needs it. -/
inductive NumTy where
  | int | real | other
  /-- An array, with the types of its indices and elements (a numeral read
  or stored in it is a real where they are). -/
  | array (idx elem : NumTy)
  deriving BEq, Inhabited

/-- The arithmetic type named by a sort. -/
def NumTy.ofSort : Sexp → NumTy
  | .atom "Int" => .int
  | .atom "Real" => .real
  | .expr [.atom "Array", i, e] => .array (NumTy.ofSort i) (NumTy.ofSort e)
  | _ => .other

/-- An integer numeral, `n` or `(- n)`. -/
def intLit? : Sexp → Option Int
  | .atom a => if !a.isEmpty && a.all Char.isDigit then a.toNat?.map Int.ofNat else none
  | .expr [.atom "-", .atom a] =>
    if !a.isEmpty && a.all Char.isDigit then a.toNat?.map (- Int.ofNat ·) else none
  | _ => none

/-- A rational literal as cvc5 prints one: an integer numeral, or `(/ a b)` of
integer numerals with `b ≠ 0`. -/
def ratLit? (s : Sexp) : Option Rat :=
  match intLit? s with
  | some i => some i
  | none => match s with
    | .expr [.atom "/", a, b] => do
      let a ← intLit? a
      let b ← intLit? b
      if b == 0 then none else some ((a : Rat) / b)
    | _ => none

/-- The literal of a rational of type `Real`. -/
def realAtom (q : Rat) : Sexp := .atom s!"{q.num}/{q.den}"

/-- The operators whose arguments have one arithmetic type. -/
def arithOps : List String := ["+", "-", "*", "<", "<=", ">", ">=", "=", "distinct", "abs"]

/-- A declared symbol: the type of its results (`other` if overloaded with
different ones), and the types of the arguments of each of its declarations. -/
structure NumDecl where
  ret : NumTy
  args : List (List NumTy)

/-- Is a numeral a real as the `i`-th of `n` arguments of the symbol? If one of
its declarations takes an integer there, it is an integer, as cvc5 reads it. -/
def NumDecl.realArg (d : NumDecl) (n i : Nat) : Bool :=
  let is (T : NumTy) : Bool := d.args.any fun as => as.length == n && as[i]? == some T
  is .real && !is .int

/-- What a name is bound to: a term of some type, or a numeral (by a `let`),
which `cvc5Numerals` puts in its places. -/
inductive NumLocal where
  | term (T : NumTy)
  | numeral (t : Sexp)
  deriving Inhabited

/-- Numerical types of script declarations and the current binder scope. The
scope is a persistent map: an input may nest thousands of `let`s (QF_BV/sage),
whose scopes share all but their own bindings. -/
structure NumEnv where
  globals : Std.HashMap String NumDecl := {}
  locals : NameMap NumLocal := {}
  /-- Whether a numeral may be bound (else `numeral?` need not look for one). -/
  numerals : Bool := false

def NumEnv.lookup (e : NumEnv) (x : String) : Option NumTy :=
  match e.locals.find? x with
  | some (.term T) => some T
  | some (.numeral _) => some .int
  | none => e.globals[x]?.map (·.ret)

/-- Bind `x`, hiding an outer binding of it. -/
def NumEnv.bindLocal (e : NumEnv) (x : String) (T : NumTy) : NumEnv :=
  { e with locals := e.locals.insert x (.term T) }

/-- The numeral that a `let` binds to `x`. -/
def NumEnv.numeral? (e : NumEnv) (x : String) : Option Sexp :=
  if !e.numerals then none else
  match e.locals.find? x with
  | some (.numeral t) => some t
  | _ => none

/-- `s` with the numerals bound by `let`s in their places, where it may be a
numeral or a rational literal (`ratLit?`) with them. -/
def NumEnv.literal (e : NumEnv) : Sexp → Sexp
  | .atom a => (e.numeral? a).getD (.atom a)
  | .expr [.atom "-", a] => .expr [.atom "-", atom a]
  | .expr [.atom "/", a, b] => .expr [.atom "/", minus a, minus b]
  | s => s
where
  atom : Sexp → Sexp
    | .atom a => (e.numeral? a).getD (.atom a)
    | s => s
  minus : Sexp → Sexp
    | .expr [.atom "-", a] => .expr [.atom "-", atom a]
    | s => atom s

mutual
  /-- The arithmetic type of `s`, for the types `env` of the symbols. -/
  def numTy (env : NumEnv) : Sexp → NumTy
    | .atom a =>
      if !a.isEmpty && a.all Char.isDigit then .int
      -- a decimal (`1.5`) or a fraction (`3/2`): digits with one `.` or `/`
      -- (a symbol may contain `.` or `/`, as Verus's `lib!config.SIZE.?`)
      else if (a.front.isDigit && a.all (fun c => c.isDigit || c == '.' || c == '/')
          && (a.toList.filter (fun c => c == '.' || c == '/')).length == 1) then .real
      else (env.lookup a).getD .other
    | s@(.expr (.atom h :: args)) =>
      if (ratLit? s).isSome then (if h == "/" then .real else .int)
      else if h == "/" || h == "to_real" then .real
      else if h == "to_int" then .int
      else if h == "ite" then match args with
        | [_, t, e] => let a := numTy env t; if a == .real || numTy env e == .real then .real else a
        | _ => .other
      else if h == "let" then match args with
        | [.expr bs, body] => numTy (letEnv env bs) body
        | _ => .other
      else if h == "!" then match args with
        | t :: _ => numTy env t
        | _ => .other
      else if ["+", "-", "*", "abs"].contains h then
        if args.attach.any fun ⟨t, _⟩ => numTy env t == .real then .real
        else if args.isEmpty then .other else .int
      else if h == "select" then match args with
        | a :: _ => match numTy env a with
          | .array _ e => e
          | _ => .other
        | _ => .other
      else if h == "store" then match args with
        | a :: _ => numTy env a
        | _ => .other
      else (env.lookup h).getD .other
    | _ => .other
  termination_by s => sizeOf s
  decreasing_by all_goals sexp_decreasing
  /-- The symbols bound by a `let`. -/
  def letEnv (env : NumEnv) (bs : List Sexp) : NumEnv :=
    bs.attach.foldl (fun e ⟨b, h⟩ => match b, h with
      | .expr [.atom x, t], _ => e.bindLocal x (numTy env t)
      | _, _ => e) env
  termination_by sizeOf bs
  decreasing_by all_goals sexp_decreasing
end

/-- With the declaration of `name`, which may be overloaded. -/
private def NumEnv.declare (e : NumEnv) (name : String) (args : List Sexp) (ret : Sexp) : NumEnv :=
  let ret := NumTy.ofSort ret
  let args := args.map NumTy.ofSort
  { e with globals := e.globals.alter name fun
      | none => some ⟨ret, [args]⟩
      | some d => some ⟨if d.ret == ret then ret else .other, args :: d.args⟩ }

/-- `s` with its numerals in positions of type `Real` written as real
literals (SMT-LIB reads a numeral there as a real; CPC as an integer); `real`
when `s` is in such a position. With `fold` (cvc5's output), its integer
constants `(- n)` and rational constants `(/ a b)` are written as the literals
they denote too. -/
def cvc5Numerals (env : NumEnv) (fold real : Bool) (s : Sexp) : Sexp :=
  let lit := env.literal s
  let lit? : Option Rat := if fold then ratLit? lit else (intLit? lit).map (fun i => (i : Rat))
  match lit? with
  | some q =>
    if real || q.den != 1 then realAtom q
    else if fold then .atom (toString q.num) else lit
  | none =>
    match s with
    | .expr (.atom h :: args) =>
      let all (real : Bool) : List Sexp := args.attach.map fun ⟨t, _⟩ => cvc5Numerals env fold real t
      if let some t := env.numeral? h then .expr (t :: all false)
      else if arithOps.contains h then
        .expr (.atom h :: all (args.any (numTy env · == .real) ||
          (real && ["+", "-", "*", "abs"].contains h)))
      else if h == "/" then .expr (.atom h :: all true)
      else if h == "to_real" then .expr (.atom h :: all false)
      else if h == "select" || h == "store" then
        -- the index, and the stored element, by the array's type
        let (it, et) := match args.head?.map (numTy env) with
          | some (.array i e) => (i, e)
          | _ => (.other, .other)
        .expr (.atom h :: args.attach.zipIdx.map fun (⟨t, _⟩, k) =>
          cvc5Numerals env fold (k != 0 && (if k == 1 then it else et) == .real) t)
      else if let some d := env.globals[h]? then
        let n := args.length
        if d.args.any (·.contains .real) && (env.locals.find? h).isNone then
          .expr (.atom h :: args.attach.zipIdx.map fun (⟨t, _⟩, i) =>
            cvc5Numerals env fold (d.realArg n i) t)
        else .expr (.atom h :: all false)
      else if h == "ite" then match args with
        | [c, t, e] =>
          let r := real || numTy env t == .real || numTy env e == .real
          .expr [.atom h, cvc5Numerals env fold false c, cvc5Numerals env fold r t,
            cvc5Numerals env fold r e]
        | _ => .expr (.atom h :: all false)
      else if h == "let" then match args with
        | [.expr bs, body] =>
          -- (a `let` that binds a name twice is left as it is, for the
          -- elaborator to refuse: the numerals would hide one of the bindings)
          let names := bs.filterMap fun
            | .expr [.atom x, _] => some x
            | _ => none
          if names.eraseDups.length != names.length then .expr (.atom h :: all false) else
          -- a numeral bound by the `let` is put in its places, where its type
          -- (`Int` or `Real`) is that of the place
          let nums := bs.filterMap fun
            | .expr [.atom x, t] =>
              let t := env.literal t
              if (intLit? t).isSome then some (x, t) else none
            | _ => none
          let bs' := bs.attach.filterMap fun ⟨b, h⟩ => match b, h with
            | .expr [.atom x, t], _ =>
              if nums.any (·.1 == x) then none
              else some (.expr [.atom x, cvc5Numerals env fold false t])
            | b, _ => some b
          let env' := letEnv env bs
          let env' := if nums.isEmpty then env' else { env' with
            locals := nums.foldl (fun m (x, t) => m.insert x (.numeral t)) env'.locals
            numerals := true }
          let body := cvc5Numerals env' fold real body
          if bs'.isEmpty then body else .expr [.atom h, .expr bs', body]
        | _ => .expr (.atom h :: all false)
      else if h == "forall" || h == "exists" || h == "lambda" then match args with
        | .expr vs :: rest =>
          -- the bound variables, with their sorts
          let env' := vs.foldl (fun e v => match v with
            | .expr [.atom x, ty] => e.bindLocal x (NumTy.ofSort ty)
            | _ => e) env
          .expr (.atom h :: .expr vs :: rest.attach.map fun ⟨t, _⟩ => cvc5Numerals env' fold false t)
        | _ => .expr (.atom h :: all false)
      else .expr (.atom h :: all false)
    | .expr xs => .expr (xs.attach.map fun ⟨x, _⟩ => cvc5Numerals env fold false x)
    | a => a
termination_by sizeOf s
decreasing_by all_goals sexp_decreasing

/-- A datatype declaration as read: its constructors, each with its name and
its selectors' names and declared types, and the names of its parameters. -/
structure DtDeclared where
  cons : Array (String × Array (String × Sexp))
  params : List String := []

/-- The names of the constructors and selectors of a declaration. -/
def DtDeclared.consNames (dd : DtDeclared) : List String :=
  dd.cons.toList.flatMap fun (c, ss) => c :: ss.toList.map (·.1)

/-- With the constructors of a datatype, which a function may overload: a
numeral stays an integer in a field of type `Int`. (One in a field of type `Real`
is cast later, with the other terms there.) -/
private def NumEnv.declareCons (e : NumEnv) (dd : DtDeclared) : NumEnv :=
  dd.cons.foldl (fun e (c, sels) =>
    let int := fun | (_, .atom "Int") => Sexp.atom "Int" | _ => .atom "other"
    e.declare c (sels.toList.map int) (.atom "other")) e

/-- The constructors of a datatype declaration, `((C (s T) …) …)`, or
`(par (P …) ((C (s T) …) …))` for a parametric one. -/
def readConstructors (cs : Sexp) : Except String DtDeclared := do
  let .expr cs := cs | throw s!"bad datatype constructors: {sexpText cs}"
  let (params, cs) ← match cs with
    | [.atom "par", .expr ps, .expr cs] =>
      pure (← ps.mapM fun | .atom p => pure p | p => throw s!"bad parameter: {sexpText p}", cs)
    | .atom "par" :: _ => throw s!"bad parametric datatype: {sexpText (.expr cs)}"
    | cs => pure ([], cs)
  let cons ← cs.toArray.mapM fun c => match c with
    | .atom c => pure (c, #[])
    | .expr (.atom c :: sels) => do
      let sels ← sels.toArray.mapM fun
        | .expr [.atom s, ty] => pure (s, ty)
        | s => throw s!"bad selector: {sexpText s}"
      pure (c, sels)
    | c => throw s!"bad constructor: {sexpText c}"
  return { cons, params }

/-- Use the instances that the term reader built, including nested field
types that do not occur in any constant's declaration. -/
def mkDtNames (dts : Array (String × DtDeclared)) (st : Elab.State) : DtNames :=
  let instOf := st.instOf
  let sorts := st.sorts
  { sort := fun i => sorts[i - 1]?
    cons := fun d i => (dts.find? (·.1 == d)) >>= fun (_, dd) => dd.cons[i]? |>.map (·.1)
    sel := fun d i j => (dts.find? (·.1 == d)) >>= fun (_, dd) => dd.cons[i]? >>= fun (_, ss) => ss[j]? |>.map (·.1)
    instArgs := fun s => ((instOf.get? s).map (·.2.2)).getD [] }

/-- The term has a macro with arguments as a value (not applied), or an element
`@S_i` of a sort. -/
def hasFnValue (macros : List String) : Sexp → Bool
  | .atom a => macros.contains a || a.startsWith "@"
  | .expr (.atom _ :: args) => args.attach.any fun ⟨x, _⟩ => hasFnValue macros x
  | .expr xs => xs.attach.any fun ⟨x, _⟩ => hasFnValue macros x

/-- A script read up to its terms: its commands, and the inputs of the reader
of terms (`Elab.readInputs`), whose results are the items (`Prepared.items`) in order. -/
structure Prepared where
  decls : Array String := #[]
  /-- The declared constants and functions in order. -/
  consts : Array String := #[]
  dts : Array (String × DtDeclared) := #[]
  /-- The terms read (assertions, queries, the terms of `get-value`, the
  declared constants), in order, with their sources. -/
  items : Array (ItemKind × String) := #[]
  /-- The commands that produce output, with the items they read. -/
  cmds : Array (Command ⊕ (Bool × List Nat)) := #[]
  produceModels : Bool := false
  produceProofs : Bool := false
  options : Array (String × String) := #[]
  logic : Option String := none
  decision : Option String := none
  symbols : Array Symbol := #[]
  /-- The inputs of the reader of terms: the declarations, and the items' terms. -/
  inputs : Array Elab.Input := #[]
  /-- The names of terms (`(! t :named n)`), definitions that cvc5's parser
  expands; and whether there are others. -/
  named : List String := []
  hasDefinitions : Bool := false

/-- Read a script up to its terms. Numerals in positions of type `Real` are
reals (`cvc5Numerals`). With `cvc5Output`, the script is cvc5's output (its
preprocessed assertions, a replayed trace), whose constants are read as cvc5
prints them. -/
def prepareScript (input : String) (cvc5Output : Bool := false) : Except String Prepared := do
  let ss ← Profile.time "frontend" (fun _ => "read s-expressions") fun _ => readSexps input
  let named := ss.flatMap fun
    | .expr [.atom "assert", t] | .expr [.atom "define-fun", _, .expr [], _, t] => (namedTerms t).map (·.1)
    | _ => []
  let ss ← Profile.time "frontend" (fun _ => "desugar") fun _ => desugar ss
  let mut decls := #[]
  let mut consts : Array String := #[]
  let mut typeDeclared := false
  let mut dts : Array (String × DtDeclared) := #[]
  -- the sources of the terms read (assertions, queries, the terms of
  -- `get-value`, the declared constants), in order
  let mut items : Array (ItemKind × String) := #[]
  -- the commands that produce output, with the items they read
  let mut cmds : Array (Command ⊕ (Bool × List Nat)) := #[]
  let mut produceModels := false
  let mut produceProofs := false
  let mut options : Array (String × String) := #[]
  let mut logic : Option String := none
  let mut decision : Option String := none
  let mut symbols : Array Symbol := #[]
  -- the symbols placed (`Symbol.asserts`), and the assertions and definitions so far
  let mut placed := 0
  let mut asserts := 0
  let mut defs := 0
  let mut checkSat := false
  -- the arithmetic types of the symbols (of the return types of functions)
  let mut numEnv : NumEnv := {}
  -- the inputs of the direct reader: the declarations, and the items' terms
  let mut direct : Array Elab.Input := #[]
  let macros := ss.filterMap fun
    | .expr [.atom "define-fun", .atom f, .expr (_ :: _), _, _] => some f
    | _ => none
  for s in ss do
    for i in [placed:symbols.size] do symbols := symbols.modify i ({ · with asserts, defs })
    placed := symbols.size
    match s with
    | .expr (.atom "assert" :: _) => asserts := asserts + 1
    | .expr (.atom "define-fun" :: .atom f :: _) => if !named.contains f then defs := defs + 1
    | _ => pure ()
    let s := unaryOps s
    let s : Sexp := match s with
      | .expr [.atom "assert", t] => .expr [.atom "assert", cvc5Numerals numEnv cvc5Output false t]
      | .expr [.atom "simplify", t] => .expr [.atom "simplify", cvc5Numerals numEnv cvc5Output false t]
      | .expr [.atom "define-fun", f, .expr ps, ret, t] =>
        -- the parameters, with their sorts, shadow the symbols
        let env := ps.foldl (fun e p => match p with
          | .expr [.atom x, ty] => e.bindLocal x (NumTy.ofSort ty)
          | _ => e) numEnv
        .expr [.atom "define-fun", f, .expr ps, ret,
          cvc5Numerals env cvc5Output (NumTy.ofSort ret == .real) t]
      | s => s
    match s with
    | .expr [.atom "declare-const", .atom x, ty] => numEnv := numEnv.declare x [] ty
    | .expr [.atom "define-fun", .atom x, .expr ps, ret, _] =>
      let args := ps.filterMap fun | .expr [_, ty] => some ty | _ => none
      numEnv := numEnv.declare x args ret
    | .expr [.atom "declare-fun", .atom x, args, ret] =>
      let args := match args with | .expr as => as | _ => []
      numEnv := numEnv.declare x args ret
    | _ => pure ()
    match s with
    | .expr [.atom "set-option", .atom ":decision", .atom m] => decision := some m
    | .expr [.atom "set-option", .atom ":produce-models", .atom v] => produceModels := v == "true"
    | .expr [.atom "set-option", .atom ":produce-proofs", .atom v] => produceProofs := v == "true"
    | _ => pure ()
    match s with
    | .expr [.atom "set-option", .atom k, v] =>
      if k.startsWith ":" then
        let v := match v with
          | .atom a => if a.length ≥ 2 && a.startsWith "\"" && a.endsWith "\"" then ((a.drop 1).dropEnd 1).toString else a
          | v => sexpText v
        options := options.push ((k.drop 1).toString, v)
    | _ => pure ()
    match s with
    | .expr (.atom c :: _) =>
      if ignored.contains c then continue
      match s with
      | .expr [.atom "set-logic", .atom l] => logic := some l
      | .expr [.atom "check-sat"] =>
        checkSat := true
        cmds := cmds.push (.inl .checkSat)
      | .expr [.atom "get-model"] => cmds := cmds.push (.inl .getModel)
      | .expr [.atom "get-proof"] => cmds := cmds.push (.inl .getProof)
      | .expr [.atom "echo", .atom str] => cmds := cmds.push (.inl (.echo str))
      | .expr [.atom "get-info", .atom key] => cmds := cmds.push (.inl (.getInfo key))
      | .expr [.atom "get-value", .expr ts] =>
        -- a function, or an element of a sort, as a value
        if ts.any (hasFnValue macros) then
          cmds := cmds.push (.inl (.unsupported (sexpText s)))
          continue
        let mut is := []
        for t in ts do
          let src := sexpText t
          let t := cvc5Numerals numEnv cvc5Output false t
          direct := direct.push (.term t)
          is := is ++ [items.size]
          items := items.push (.value, src)
        cmds := cmds.push (.inr (false, is))
      | .expr [.atom "declare-const", .atom x, ty] =>
        -- a sort (Eunoia's `(declare-const x Type)`), unless `Type` is a sort the
        -- script declared, as Logos's parser reads it then: its constants are
        -- numbered with the others (`constName`)
        let isSort := (ty matches .atom "Type") && !typeDeclared
        direct := direct.push (.cmd s)
        if isSort then typeDeclared := typeDeclared || x == "Type" else consts := consts.push x
        decls := decls.push (sexpText s)
        symbols := symbols.push { names := [x], decl := sexpText (.expr [.atom "declare-fun", .atom x, .expr [], ty]) }
        if !isSort then
          items := items.push (.decl, x)
      | .expr [.atom "declare-fun", .atom x, .expr args, ret] =>
        consts := consts.push x
        direct := direct.push (.cmd s)
        -- Eunoia has no `declare-fun`; a function is a constant of arrow type.
        let ty := if args.isEmpty then ret else .expr (.atom "->" :: args ++ [ret])
        decls := decls.push (sexpText (.expr [.atom "declare-const", .atom x, ty]))
        symbols := symbols.push { names := [x], decl := sexpText s }
        items := items.push (.decl, x)
      | .expr [.atom "declare-sort", .atom x, _] =>
        direct := direct.push (.cmd s)
        typeDeclared := typeDeclared || x == "Type"
        let src := sexpText s
        decls := decls.push src
        symbols := symbols.push { names := [x], decl := src }
      | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] =>
        if ds.length != bodies.length then throw s!"bad datatype declaration: {sexpText s}"
        direct := direct.push (.cmd s)
        let mut names : List String := []
        for (d, body) in ds.zip bodies do
          match d with
          | .expr [.atom name, .atom _] =>
            let dd ← readConstructors body
            numEnv := numEnv.declareCons dd
            dts := dts.push (name, dd)
            names := names ++ name :: dd.consNames
          | _ => throw s!"bad datatype declaration: {sexpText s}"
        let src := sexpText s
        decls := decls.push src
        symbols := symbols.push { names := names, decl := src }
      | .expr [.atom "declare-datatype", .atom name, body] =>
        let dd ← readConstructors body
        numEnv := numEnv.declareCons dd
        dts := dts.push (name, dd)
        direct := direct.push (.cmd s)
        -- As `declare-datatypes`, which Logos's parser reads.
        let arity := Sexp.atom (toString dd.params.length)
        let src := sexpText (.expr [.atom "declare-datatypes", .expr [.expr [.atom name, arity]], .expr [body]])
        decls := decls.push src
        symbols := symbols.push { names := name :: dd.consNames, decl := src }
      -- a macro: its uses are expanded where read
      | .expr [.atom "define-fun", .atom _, .expr _, _, _] =>
        direct := direct.push (.cmd s)
      | .expr [.atom "simplify", t] =>
        direct := direct.push (.term t)
        cmds := cmds.push (.inr (true, [items.size]))
        items := items.push (.simplify, sexpText t)
      | .expr [.atom "assert", t] =>
        if checkSat then throw "incremental scripts are not supported: an assertion after check-sat"
        direct := direct.push (.term t)
        items := items.push (.assert, sexpText t)
      | .expr (.atom "check-sat-assuming" :: _) =>
        cmds := cmds.push (.inl (.checkSatAssuming (sexpText s)))
      | .expr (.atom c :: _) =>
        -- commands that only produce output are reported when run
        if ["get-assertions", "get-assignment", "get-unsat-core", "get-unsat-assumptions",
            "get-option", "get-difficulty", "get-learned-literals",
            "get-timeout-core", "get-abduct", "get-interpolant", "get-qe", "block-model",
            "get-instantiations", "get-proof", "get-unsat-core-lemmas"].contains c then
          cmds := cmds.push (.inl (.unsupported (sexpText s)))
        else throw s!"unsupported command: {sexpText s}"
      | _ => throw s!"unsupported command: {sexpText s}"
    | _ => throw s!"unsupported command: {sexpText s}"
  for i in [placed:symbols.size] do symbols := symbols.modify i ({ · with asserts, defs })
  return { decls, consts, dts, items, cmds, produceModels,
           produceProofs, options, logic, decision, symbols, inputs := direct, named,
           hasDefinitions := ss.any fun
             | .expr (.atom "define-fun" :: .atom f :: _) => !named.contains f
             | _ => false }

/-- The script, from the nodes of its items (or why each was not read). -/
def Prepared.build (p : Prepared) (reads : Array (Except String Node)) (st : Elab.State) : Script := Id.run do
  -- the terms as cvc5's parser reads them, if it reads them otherwise (only for
  -- the order of node ids: without them on an error)
  let (definitions, parsed) := if !p.hasDefinitions then (#[], #[]) else
    match (Elab.readParsed p.inputs p.named.contains).run st with
    | .ok r _ => r
    | .error .. => (#[], #[])
  let mut asserts := 0
  let mut queriesR : List Query := []
  let mut assertionsR : List Assertion := []
  let mut byItem : Std.HashMap Nat Query := {}
  let mut declaredR : List (String × Node) := []
  for ((k, src), i) in p.items.toList.zipIdx do
    let r := reads[i]?.getD (.error "internal error: a lost item")
    match k with
    | .simplify | .value =>
      let q : Query := ⟨src, r⟩
      byItem := byItem.insert i q
      if k == .simplify then queriesR := q :: queriesR
    | .assert =>
      let lets := if definitions.isEmpty then st.itemLets[i]? else parsed[asserts]?
      asserts := asserts + 1
      assertionsR := .ofRead src r (lets.getD #[]) :: assertionsR
    | .decl => if let .ok n := r then declaredR := (src, n) :: declaredR
  let commands := p.cmds.toList.map fun
    | .inl c => c
    | .inr (true, is) => .simplify (byItem.get? (is.headD 0) |>.getD ⟨"", .error "internal error: a lost query"⟩)
    | .inr (false, is) => .getValue (is.map fun i => (byItem.get? i).getD ⟨"", .error "internal error: a lost term"⟩)
  let declared := declaredR.reverse
  let dtNames := mkDtNames p.dts st
  let sorts := st.sorts
  let dts := p.dts
  let sortNames := Thunk.mk fun _ =>
    let names := sorts.foldl (fun names d => names.insert (Elab.varName d.1)) ({} : Std.HashSet String)
    dts.foldl (fun names d => names.insert (Elab.varName d.1)) names
  { decls := p.decls.toList, names := { dt := dtNames, sortNames }, queries := queriesR.reverse, dtNames,
    declaredSorts := st.declaredSorts, nullaryCons := if p.dts.isEmpty then [] else st.nullaryCons,
    assertions := assertionsR.reverse, logic := p.logic, decision := p.decision,
    symbols := p.symbols.toList, declared, commands, produceModels := p.produceModels,
    produceProofs := p.produceProofs, options := p.options, warnings := st.warnings,
    definitions := definitions.map fun (i, d) =>
      (i, { d with terms := (castMixedArith (Node.mkNode .AND (d.terms.push Node.mkTrue))).getChildren.pop }) }

/-- The modes that print one result for the assertions of the script, whatever its
commands, refuse a `check-sat-assuming`: the result would ignore its assumptions. -/
def Script.checkQueries (sc : Script) : Except String Unit :=
  match sc.commands.findSome? fun | .checkSatAssuming src => some src | _ => none with
  | some src => throw s!"unsupported command: {src}"
  | none => return ()

/-- Read a script (`prepareScript`), its terms directly (`Elab.readInputs`). -/
def readScript (input : String) (cvc5Output : Bool := false) : Except String Script := do
  let p ← prepareScript input cvc5Output
  match Profile.time "frontend" (fun _ => "read terms") fun _ => (Elab.readInputs p.inputs).run {} with
  | .ok reads st => return p.build reads st
  | .error e _ => throw e

end Telos.Frontend
