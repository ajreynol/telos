import Telos.Core.Node.OfEo
import Telos.Core.Node.Print
import Telos.Core.Node.Key
import Telos.Core.Proof.Eunoia
import Telos.Core.Node.SmtTypeFast
import Telos.Frontend.Elab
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
parser and checks that the two agree; telos itself does not link that parser.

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
Bit-vector numerals `(_ bvN w)` are read as `#b…` literals (`bvNumerals`).
A `define-fun` is a macro, as Eunoia's `define`: its uses are expanded when the
script is read, and it is not recorded.
Everything else is an error. Logos's datatypes have no constructor or selector
names; the front end reads them from the declarations, for printing
(`DtNames`).
-/

open Eo
open Logos
open SmtEval

namespace Telos.Frontend

/-- `s` as text, as `Sexp.serialize` writes it, in linear time: `serialize`
copies the text of a term into that of its parent, which is quadratic in the
depth of nested `let`s. -/
partial def sexpText (s : Sexp) : String := go "" s
where
  go (out : String) : Sexp → String
    | .atom a => out ++ a
    | .expr [] => out ++ "()"
    | .expr (s :: ss) => (ss.foldl (fun out s => go (out.push ' ') s) (go (out.push '(') s)).push ')'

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

/-- A declared symbol: its name and its declaration as cvc5 prints it in a
benchmark (`declare-fun`, `declare-sort`, `declare-datatypes`). A datatype
declaration declares several names. -/
structure Symbol where
  names : List String
  decl : String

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
  /-- A command telos does not support, with its source: an error when run. -/
  | unsupported (src : String)
  deriving Inhabited

/-- A script, read. -/
structure Script where
  /-- The declarations, as written; they head each printed proof. -/
  decls : List String
  names : Eunoia.Names
  queries : List Query
  dtNames : DtNames := {}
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

def ignored : List String := ["set-option", "set-info", "exit"]

/-- The SMT-LIB bit-vector numerals `(_ bvN w)` of `s` written as binary
literals `#b…` of width `w`, which Logos's parser reads. -/
partial def bvNumerals : Sexp → Sexp
  | .expr [.atom "_", .atom v, .atom w] =>
    match (if v.startsWith "bv" then (v.drop 2).toString.toNat? else none), w.toNat? with
    | some n, some w =>
      if w == 0 then .expr [.atom "_", .atom v, .atom (toString w)] else
      let bits := (List.range w).reverse.map fun i => if n.testBit i then '1' else '0'
      .atom ("#b" ++ String.ofList bits)
    | _, _ => .expr [.atom "_", .atom v, .atom w]
  | .expr xs => .expr (xs.map bvNumerals)
  | a => a

/-! ## Commands and notations read as others

SMT-LIB notations that cvc5 reads, written as what Logos's parser reads, before
the script is read (`desugar`): `define-sort` (a sort macro, expanded),
`define-const` (a `define-fun`), a term named by `(! t :named n)` outside
binders (`n` is then a `define-fun` after the command), a quoted symbol `|x|`
of a simple symbol `x` (`x`), `(as c T)` of a Boolean or a declared symbol (`c`), and cvc5's legacy
tester `(is-C t)` of a constructor `C` (`((_ is C) t)`). -/

/-- `s` with the sort macros of `defs` (name, parameters, body) expanded. -/
partial def expandSorts (defs : List (String × List String × Sexp)) (s : Sexp) : Sexp :=
  if defs.isEmpty then s else
  match s with
  | .atom a => match defs.find? (·.1 == a) with
    | some (_, [], body) => expandSorts defs body
    | _ => s
  | .expr (.atom h :: args) =>
    let args := args.map (expandSorts defs)
    match defs.find? (·.1 == h) with
    | some (_, ps, body) =>
      if ps.length == args.length && !ps.isEmpty then
        expandSorts defs (subst (ps.zip args) body)
      else if ps.isEmpty then .expr (expandSorts defs (.atom h) :: args)
      else .expr (.atom h :: args)
    | none => .expr (.atom h :: args)
  | .expr xs => .expr (xs.map (expandSorts defs))
where
  subst (σ : List (String × Sexp)) : Sexp → Sexp
    | .atom a => match σ.find? (·.1 == a) with
      | some (_, t) => t
      | none => .atom a
    | .expr xs => .expr (xs.map (subst σ))

/-- A quoted symbol `|x|` of a simple symbol `x`, as `x`. -/
def unquote (a : String) : String :=
  if 3 ≤ a.length && a.front == '|' && a.back == '|' then
    let x := ((a.drop 1).dropEnd 1).toString
    if !x.isEmpty && x.all Eunoia.isSimpleSymbolChar && !x.front.isDigit then x else a
  else a

/-- The terms named by `(! t :named n)` in `s`, outside binders. -/
partial def namedTerms (s : Sexp) : List (String × Sexp) :=
  match s with
  | .expr [.atom "!", t, .atom ":named", .atom n] => namedTerms t ++ [(n, t)]
  | .expr (.atom q :: _) => if ["forall", "exists", "let", "lambda"].contains q then [] else
      match s with
      | .expr xs => xs.flatMap namedTerms
      | _ => []
  | .expr xs => xs.flatMap namedTerms
  | _ => []

/-- The term notations above, in `s`, with the constructors `cons` (a legacy
tester `is-C` is one only if `is-C` is not a declared symbol). -/
partial def termNotations (cons : List String) (declared : List String := []) : Sexp → Sexp
  | .atom a => .atom (unquote a)
  | .expr [.atom "as", .atom b, .atom "Bool"] => if b == "true" || b == "false" then .atom b
      else if declared.contains (unquote b) then .atom (unquote b)
      else .expr [.atom "as", .atom b, .atom "Bool"]
  | .expr [.atom "as", .atom c, T] =>
    if declared.contains (unquote c) then .atom (unquote c) else .expr [.atom "as", .atom (unquote c), T]
  | .expr (.atom h :: args) =>
    let args := args.map (termNotations cons declared)
    let c := (h.drop 3).toString
    if h.startsWith "is-" && cons.contains c then
      .expr (.expr [.atom "_", .atom "is", .atom c] :: args)
    else .expr (.atom (unquote h) :: args)
  | .expr xs => .expr (xs.map (termNotations cons declared))

/-- `s` with the atoms of `σ` replaced (under binders that do not rebind
them). -/
partial def substAtoms (σ : List (String × Sexp)) : Sexp → Sexp
  | .atom a => match σ.find? (·.1 == a) with
    | some (_, t) => t
    | none => .atom a
  | .expr [.atom q, .expr bs, body] =>
    if ["forall", "exists", "let", "lambda"].contains q then
      let bound := bs.filterMap fun b => match b with
        | .expr (.atom x :: _) => some x
        | _ => none
      let σ' := σ.filter fun (x, _) => !bound.contains x
      let bs := if q != "let" then bs else bs.map fun
        | .expr [x, t] => .expr [x, substAtoms σ t]
        | b => b
      .expr [.atom q, .expr bs, substAtoms σ' body]
    else .expr [.atom q, .expr (bs.map (substAtoms σ)), substAtoms σ body]
  | .expr xs => .expr (xs.map (substAtoms σ))

/-- `s` without the names of its terms (`(! t :named n)`). -/
partial def stripNames : Sexp → Sexp
  | .expr [.atom "!", t, .atom ":named", .atom _] => stripNames t
  | .expr xs => .expr (xs.map stripNames)
  | a => a

/-- `s` without any annotation. -/
partial def stripAttrs : Sexp → Sexp
  | .expr (.atom "!" :: t :: _) => stripAttrs t
  | .expr xs => .expr (xs.map stripAttrs)
  | a => a

/-- The atoms of `s`, counted. -/
partial def countAtoms (m : Std.HashMap String Nat) : Sexp → Std.HashMap String Nat
  | .atom a => m.alter a fun k => some (k.getD 0 + 1)
  | .expr xs => xs.foldl countAtoms m

/-- The symbol is the head of a binder of variables. -/
def isBinderHead (q : String) : Bool := q == "forall" || q == "exists" || q == "lambda"

/-- The variables that the binders in `s` bind. -/
partial def binderVars : Sexp → List String
  | .atom _ => []
  | .expr xs =>
    let here := match xs with
      | .atom q :: .expr vs :: _ => if !isBinderHead q then [] else vs.filterMap fun
        | .expr (.atom x :: _) => some x
        | _ => none
      | _ => []
    here ++ xs.flatMap binderVars

/-- **Binders that do not capture.** A CPC macro substitutes its arguments by
name: in `(forall ((x T)) (let ((y (f x))) (exists ((x T)) (p x y))))`, the `x`
of `y` would be captured by the inner binder. So a bound variable whose name
occurs in the value of a `let` around it, or is one of `avoid`, is renamed to a
symbol that the script does not use (the state has those used). `ren` renames
the variables in scope; `scope` has the symbols of the `let`s' values. -/
partial def renameBinders (avoid : List String) (ren : List (String × String)) (scope : List String) (s : Sexp) :
    StateM (Std.HashSet String) Sexp := do
  match s with
  | .atom a => return .atom ((ren.lookup a).getD a)
  | .expr (.atom q :: .expr vs :: rest) =>
    if isBinderHead q then
      let mut ren := ren
      let mut out : Array Sexp := #[]
      for v in vs do
        match v with
        | .expr (.atom x :: T) =>
          let mut y := x
          if scope.contains x || avoid.contains x then
            let mut k := 1
            while (← get).contains s!"{y}" do
              -- inside the bars of a quoted symbol: `|a b|_1` would be two tokens
              y := if x.length ≥ 2 && x.startsWith "|" && x.endsWith "|" then
                  s!"|{(x.drop 1).dropEnd 1}_{k}|"
                else s!"{x}_{k}"
              k := k + 1
            modify (·.insert y)
          ren := (x, y) :: ren
          out := out.push (.expr (.atom y :: T))
        | v => out := out.push v
      return .expr (.atom q :: .expr out.toList :: (← rest.mapM (renameBinders avoid ren scope)))
    else if q == "let" then
      let bs ← vs.mapM fun
        | .expr [.atom x, t] => return Sexp.expr [.atom x, ← renameBinders avoid ren scope t]
        | b => return b
      let bound := vs.filterMap fun | .expr (.atom x :: _) => some x | _ => none
      -- (only a name that a binder renames needs shadowing)
      let ren := (bound.filter fun x => (ren.lookup x).isSome).map (fun x => (x, x)) ++ ren
      let scope := bs.foldl (fun acc b => match b with
        | .expr [_, t] => (countAtoms {} t).fold (fun acc a _ => a :: acc) acc
        | _ => acc) scope
      return .expr (.atom q :: .expr bs :: (← rest.mapM (renameBinders avoid ren scope)))
    else
      return .expr (.atom ((ren.lookup q).getD q) :: (← (Sexp.expr vs :: rest).mapM (renameBinders avoid ren scope)))
  | .expr xs => return .expr (← xs.mapM (renameBinders avoid ren scope))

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
def desugar (ss : List Sexp) : List Sexp := Id.run do
  let mut sorts : List (String × List String × Sexp) := []
  let mut cons : List String := []
  -- the symbols `is-C` the script declares (not legacy testers)
  let mut userIs : List String := []
  let mut out : Array Sexp := #[]
  let mut declared : List String := []
  let atoms : Std.HashMap String Nat := ss.foldl countAtoms {}
  for s in ss do
    match s with
    | .expr [.atom "define-sort", .atom n, .expr ps, body] =>
      let ps := ps.filterMap fun | .atom p => some p | _ => none
      sorts := (n, ps, expandSorts sorts body) :: sorts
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
      if d == "declare-fun" || d == "declare-const" then declared := unquote x :: declared
    | _ => pure ()
    let s := termNotations (cons.filter (!userIs.contains ·)) declared (expandSorts sorts s)
    let s := match s with
      | .expr [.atom "define-const", n, ty, t] => .expr [.atom "define-fun", n, .expr [], ty, t]
      | s => s
    cons := cons ++ declaredCons s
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
    for (n, t) in names do
      out := out.push (.expr [.atom "define-fun", .atom n, .expr [], .atom "Bool", stripAttrs t])
  -- binders that do not capture: in a macro with arguments, whose binders would
  -- capture the variables of its uses, those bound anywhere else
  let bound := out.map binderVars
  let mut used : Std.HashSet String := atoms.fold (fun u a _ => u.insert a) {}
  let mut res : Array Sexp := #[]
  for h : i in [0:out.size] do
    -- (a command without binders has nothing to rename)
    if (bound[i]?.getD []).isEmpty then
      res := res.push out[i]
      continue
    match out[i] with
    | .expr [.atom "define-fun", f, .expr args, ty, t] =>
      let avoid := if args.isEmpty then [] else (bound.toList.zipIdx.filter (·.2 != i)).flatMap (·.1)
      let params := args.filterMap fun | .expr (.atom x :: _) => some x | _ => none
      let (t, u) := (renameBinders (avoid ++ params) [] [] t).run used
      used := u
      res := res.push (.expr [.atom "define-fun", f, .expr args, ty, t])
    | .expr (.atom c :: rest) =>
      if c == "assert" || c == "simplify" || c == "get-value" then
        let (rest, u) := (rest.mapM (renameBinders [] [] [])).run used
        used := u
        res := res.push (.expr (.atom c :: rest))
      else res := res.push out[i]
    | s => res := res.push s
  return res.toList

/-- `(and t)`, `(or t)`, `(+ t)` and `(* t)` written as `t`, as cvc5's parser
reads them (Logos's would read `(and t true)`, which telos does not). -/
partial def unaryOps : Sexp → Sexp
  | .expr [.atom op, t] =>
    if ["and", "or", "+", "*"].contains op then unaryOps t else .expr [.atom op, unaryOps t]
  | .expr xs => .expr (xs.map unaryOps)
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

/-- Numerical types of script declarations and the current binder scope. The
scope is a persistent map: an input may nest thousands of `let`s (QF_BV/sage),
whose scopes share all but their own bindings. -/
structure NumEnv where
  globals : Std.HashMap String NumTy := {}
  locals : Lean.PersistentHashMap String NumTy := {}

def NumEnv.lookup (e : NumEnv) (x : String) : Option NumTy :=
  (e.locals.find? x).orElse fun _ => e.globals[x]?

/-- Bind `x`, hiding an outer binding of it. -/
def NumEnv.bindLocal (e : NumEnv) (x : String) (T : NumTy) : NumEnv :=
  { e with locals := e.locals.insert x T }

mutual
  /-- The arithmetic type of `s`, for the types `env` of the symbols. -/
  partial def numTy (env : NumEnv) : Sexp → NumTy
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
        if args.any (numTy env · == .real) then .real else if args.isEmpty then .other else .int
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
  /-- The symbols bound by a `let`. -/
  partial def letEnv (env : NumEnv) (bs : List Sexp) : NumEnv :=
    bs.foldl (fun e b => match b with
      | .expr [.atom x, t] => e.bindLocal x (numTy env t)
      | _ => e) env
end

/-- The key of the type of the `i`-th argument of a function. -/
def argKey (f : String) (i : Nat) : String := s!"{f} {i}"

/-- The types of the arguments of `f`, of sorts `args`, if one is `Real`. -/
def argEnv (f : String) (args : List Sexp) : List (String × NumTy) :=
  if args.any (· == .atom "Real") then args.zipIdx.map fun (T, i) => (argKey f i, NumTy.ofSort T) else []

private def NumEnv.declare (e : NumEnv) (name : String) (args : List Sexp) (ret : Sexp) : NumEnv :=
  let globals := e.globals.insert name (NumTy.ofSort ret)
  { e with globals := (argEnv name args).foldr (fun (key, T) m => m.insert key T) globals }

/-- `s` with its numerals in positions of type `Real` written as real
literals (SMT-LIB reads a numeral there as a real; CPC as an integer); `real`
when `s` is in such a position. With `fold` (cvc5's output), its integer
constants `(- n)` and rational constants `(/ a b)` are written as the literals
they denote too. -/
partial def cvc5Numerals (env : NumEnv) (fold real : Bool) (s : Sexp) : Sexp :=
  let lit? : Option Rat := if fold then ratLit? s else (intLit? s).map (fun i => (i : Rat))
  match lit? with
  | some q =>
    if real || q.den != 1 then realAtom q
    else if fold then Sexp.atom (toString q.num) else s
  | none =>
    match s with
    | Sexp.expr (Sexp.atom h :: args) =>
      if arithOps.contains h then
        let realArgs := args.any (numTy env · == .real) ||
          (real && ["+", "-", "*", "abs"].contains h)
        Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold realArgs))
      else if h == "/" then Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold true))
      else if h == "to_real" then Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold false))
      else if h == "select" || h == "store" then match args with
        | a :: rest =>
          -- the index, and the stored element, by the array's type
          let (it, et) := match numTy env a with
            | .array i e => (i, e)
            | _ => (.other, .other)
          let rest := rest.zipIdx.map fun (t, k) =>
            cvc5Numerals env fold ((if k == 0 then it else et) == .real) t
          Sexp.expr (Sexp.atom h :: cvc5Numerals env fold false a :: rest)
        | [] => Sexp.expr [Sexp.atom h]
      else if (env.lookup (argKey h 0)).isSome then
        Sexp.expr (Sexp.atom h :: args.zipIdx.map fun (t, i) =>
          cvc5Numerals env fold (env.lookup (argKey h i) == some .real) t)
      else if h == "ite" then match args with
        | [c, t, e] =>
          let r := real || numTy env t == .real || numTy env e == .real
          Sexp.expr [Sexp.atom h, cvc5Numerals env fold false c, cvc5Numerals env fold r t,
            cvc5Numerals env fold r e]
        | _ => Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold false))
      else if h == "let" then match args with
        | [Sexp.expr bs, body] =>
          -- (a `let` that binds a name twice is left as it is, for the
          -- elaborator to refuse: substituting would take one of the bindings)
          let names := bs.filterMap fun b => match b with
            | Sexp.expr [Sexp.atom x, _] => some x
            | _ => none
          if names.eraseDups.length != names.length then
            Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold false)) else
          -- a numeral bound by the `let` is put in its places, where its type
          -- (`Int` or `Real`) is that of the place
          let nums := bs.filterMap fun b => match b with
            | Sexp.expr [Sexp.atom x, t] => if (intLit? t).isSome then some (x, t) else none
            | _ => none
          let bs := bs.filter fun b => match b with
            | Sexp.expr [Sexp.atom x, _] => !nums.any (·.1 == x)
            | _ => true
          let body := if nums.isEmpty then body else substAtoms nums body
          if bs.isEmpty then cvc5Numerals env fold real body else
          let bs' := bs.map fun b => match b with
            | Sexp.expr [Sexp.atom x, t] => Sexp.expr [Sexp.atom x, cvc5Numerals env fold false t]
            | b => b
          Sexp.expr [Sexp.atom h, Sexp.expr bs', cvc5Numerals (letEnv env bs) fold real body]
        | _ => Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold false))
      else if h == "forall" || h == "exists" || h == "lambda" then match args with
        | Sexp.expr vs :: rest =>
          -- the bound variables, with their sorts
          let env' := vs.foldl (fun e v => match v with
            | Sexp.expr [Sexp.atom x, ty] => e.bindLocal x (NumTy.ofSort ty)
            | _ => e) env
          Sexp.expr (Sexp.atom h :: Sexp.expr vs :: rest.map (cvc5Numerals env' fold false))
        | _ => Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold false))
      else Sexp.expr (Sexp.atom h :: args.map (cvc5Numerals env fold false))
    | Sexp.expr xs => Sexp.expr (xs.map (cvc5Numerals env fold false))
    | a => a

/-- A declared field type, over the parameters `ps` of a parametric datatype. -/
partial def typeTemplate (ps : List String) : Sexp → TypeTemplate
  | .atom a => match ps.idxOf? a with
    | some k => .param k
    | none => .app a []
  | .expr (.atom h :: args) => .app h (args.map (typeTemplate ps))
  | s => .app s.serialize []

/-- A datatype declaration as read: its constructors, each with its name and
its selectors' names and declared types, and the names of its parameters. -/
structure DtDeclared where
  cons : Array (String × Array (String × Sexp))
  params : List String := []

/-- The names of the constructors and selectors of a declaration. -/
def DtDeclared.consNames (dd : DtDeclared) : List String :=
  dd.cons.toList.flatMap fun (c, ss) => c :: ss.toList.map (·.1)

/-- The constructors of a datatype declaration, `((C (s T) …) …)`, or
`(par (P …) ((C (s T) …) …))` for a parametric one. -/
def readConstructors (cs : Sexp) : Except String DtDeclared := do
  let .expr cs := cs | throw s!"bad datatype constructors: {cs.serialize}"
  let (params, cs) ← match cs with
    | [.atom "par", .expr ps, .expr cs] =>
      pure (← ps.mapM fun | .atom p => pure p | p => throw s!"bad parameter: {p.serialize}", cs)
    | .atom "par" :: _ => throw s!"bad parametric datatype: {(Sexp.expr cs).serialize}"
    | cs => pure ([], cs)
  let cons ← cs.toArray.mapM fun c => match c with
    | .atom c => pure (c, #[])
    | .expr (.atom c :: sels) => do
      let sels ← sels.toArray.mapM fun
        | .expr [.atom s, ty] => pure (s, ty)
        | s => throw s!"bad selector: {s.serialize}"
      pure (c, sels)
    | c => throw s!"bad constructor: {c.serialize}"
  return { cons, params }

/-- The names of datatype constructors and selectors, by datatype, and the
templates of the parametric ones. -/
def mkDtNames (dts : Array (String × DtDeclared)) : DtNames where
  cons d i := (dts.find? (·.1 == d)) >>= fun (_, dd) => dd.cons[i]? |>.map (·.1)
  sel d i j := (dts.find? (·.1 == d)) >>= fun (_, dd) => dd.cons[i]? >>= fun (_, ss) => ss[j]? |>.map (·.1)
  template d := (dts.find? (·.1 == d)) >>= fun (_, dd) =>
    if dd.params.isEmpty then none
    else some (dd.params.length,
      dd.cons.toList.map fun (_, ss) => ss.toList.map fun (_, ty) => typeTemplate dd.params ty)

/-- The term has a macro with arguments as a value (not applied), or an element
`@S_i` of a sort. -/
partial def hasFnValue (macros : List String) : Sexp → Bool
  | .atom a => macros.contains a || a.startsWith "@"
  | .expr (.atom _ :: args) => args.any (hasFnValue macros)
  | .expr xs => xs.any (hasFnValue macros)

/-- The names of the instances of parametric datatypes, as the declarations
of the constants `declared` write them. -/
def withParTypes (ss : List Sexp) (declared : List (String × Node)) (dtNames : DtNames) : DtNames :=
  let declTypes : Std.HashMap String Sexp := ss.foldl (init := {}) fun m s => match s with
    | .expr [.atom "declare-const", .atom x, ty] => m.insert x ty
    | .expr [.atom "declare-fun", .atom x, .expr args, ret] =>
      m.insert x (if args.isEmpty then ret else .expr (.atom "->" :: args ++ [ret]))
    | _ => m
  let rec instTypes (T : TypeNode) (ty : Sexp) (acc : List (String × String)) : List (String × String) :=
    match T, ty with
    | .function a r, .expr (.atom "->" :: a' :: rest) =>
      let r' := match rest with
        | [r'] => r'
        | rs => .expr (.atom "->" :: rs)
      instTypes r r' (instTypes a a' acc)
    | .datatype s _, ty => if (parInstanceOf s).isSome then (s, ty.serialize) :: acc else acc
    | _, _ => acc
  termination_by sizeOf T
  -- (the type of a declared constant is the one in its node: `getType` would
  -- type it through Logos, which walks a datatype's whole declaration)
  let parTypes : List (String × String) := declared.foldl (init := []) fun acc (x, n) =>
    match n, declTypes.get? x with
    | .var _ T, some ty => instTypes T ty acc
    | _, _ => acc
  { dtNames with parType := fun s => (parTypes.find? (·.1 == s)).map (·.2) }

/-- A script read up to its terms: its commands, and the inputs of the reader
of terms (`Elab.run`), whose results are the items (`Prepared.items`) in order. -/
structure Prepared where
  /-- The commands, after `desugar`. -/
  commands : List Sexp
  decls : Array String := #[]
  /-- The declared constants (and functions), and sorts, in order. -/
  consts : Array String := #[]
  sorts : Array String := #[]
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

/-- Read a script up to its terms. Numerals in positions of type `Real` are
reals (`cvc5Numerals`). With `cvc5Output`, the script is cvc5's output (its
preprocessed assertions, a replayed trace), whose constants are read as cvc5
prints them. -/
def prepareScript (input : String) (cvc5Output : Bool := false) : Except String Prepared := do
  let ss ← Profile.time "frontend" (fun _ => "read s-expressions") fun _ => Sexp.Parser.manySexps!.run input
  let ss := Profile.time "frontend" (fun _ => "desugar") fun _ => desugar ss
  let mut decls := #[]
  let mut consts : Array String := #[]
  let mut sorts : Array String := #[]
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
  let mut checkSat := false
  -- the arithmetic types of the symbols (of the return types of functions)
  let mut numEnv : NumEnv := {}
  -- the inputs of the direct reader: the declarations, and the items' terms
  let mut direct : Array Elab.Input := #[]
  let macros := ss.filterMap fun
    | .expr [.atom "define-fun", .atom f, .expr (_ :: _), _, _] => some f
    | _ => none
  for s in ss do
    let s := unaryOps (bvNumerals s)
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
          | v => v.serialize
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
          cmds := cmds.push (.inl (.unsupported s.serialize))
          continue
        let mut is := []
        for t in ts do
          let src := sexpText t
          let t := cvc5Numerals numEnv cvc5Output false (bvNumerals t)
          direct := direct.push (.term t)
          is := is ++ [items.size]
          items := items.push (.value, src)
        cmds := cmds.push (.inr (false, is))
      | .expr [.atom "declare-const", .atom x, ty] =>
        -- a sort (Eunoia's `(declare-const x Type)`), unless `Type` is a sort the
        -- script declared, as Logos's parser reads it then: its constants are
        -- numbered with the others (`constName`)
        let isSort := ty == .atom "Type" && !sorts.contains "Type"
        direct := direct.push (.cmd s)
        if isSort then sorts := sorts.push x else consts := consts.push x
        decls := decls.push s.serialize
        symbols := symbols.push ⟨[x], (Sexp.expr [.atom "declare-fun", .atom x, .expr [], ty]).serialize⟩
        if !isSort then
          items := items.push (.decl, x)
      | .expr [.atom "declare-fun", .atom x, .expr args, ret] =>
        consts := consts.push x
        direct := direct.push (.cmd s)
        -- Eunoia has no `declare-fun`; a function is a constant of arrow type.
        let ty := if args.isEmpty then ret else .expr (.atom "->" :: args ++ [ret])
        decls := decls.push (Sexp.expr [.atom "declare-const", .atom x, ty]).serialize
        symbols := symbols.push ⟨[x], s.serialize⟩
        items := items.push (.decl, x)
      | .expr [.atom "declare-sort", .atom x, _] =>
        direct := direct.push (.cmd s)
        sorts := sorts.push x
        decls := decls.push s.serialize
        symbols := symbols.push ⟨[x], s.serialize⟩
      | .expr [.atom "declare-datatypes", .expr ds, .expr bodies] =>
        if ds.length != bodies.length then throw s!"bad datatype declaration: {s.serialize}"
        direct := direct.push (.cmd s)
        let mut names : List String := []
        for (d, body) in ds.zip bodies do
          match d with
          | .expr [.atom name, .atom _] =>
            let dd ← readConstructors body
            dts := dts.push (name, dd)
            names := names ++ name :: dd.consNames
          | _ => throw s!"bad datatype declaration: {s.serialize}"
        decls := decls.push s.serialize
        symbols := symbols.push ⟨names, s.serialize⟩
      | .expr [.atom "declare-datatype", .atom name, body] =>
        let dd ← readConstructors body
        dts := dts.push (name, dd)
        direct := direct.push (.cmd s)
        -- As `declare-datatypes`, which Logos's parser reads.
        let arity := Sexp.atom (toString dd.params.length)
        let s' := Sexp.expr [.atom "declare-datatypes", .expr [.expr [.atom name, arity]], .expr [body]]
        decls := decls.push s'.serialize
        symbols := symbols.push ⟨name :: dd.consNames, s'.serialize⟩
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
      | .expr (.atom c :: _) =>
        -- commands that only produce output are reported when run
        if ["get-assertions", "get-assignment", "get-unsat-core", "get-unsat-assumptions",
            "get-option", "check-sat-assuming", "get-difficulty", "get-learned-literals",
            "get-timeout-core", "get-abduct", "get-interpolant", "get-qe", "block-model",
            "get-instantiations", "get-proof", "get-unsat-core-lemmas"].contains c then
          cmds := cmds.push (.inl (.unsupported s.serialize))
        else throw s!"unsupported command: {s.serialize}"
      | _ => throw s!"unsupported command: {s.serialize}"
    | _ => throw s!"unsupported command: {s.serialize}"
  return { commands := ss, decls, consts, sorts, dts, items, cmds, produceModels,
           produceProofs, options, logic, decision, symbols, inputs := direct }

/-- The script, from the nodes of its items (or why each was not read). -/
def Prepared.build (p : Prepared) (reads : Array (Except String Node)) : Script := Id.run do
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
    | .assert => assertionsR := ⟨src, r⟩ :: assertionsR
    | .decl => if let .ok n := r then declaredR := (src, n) :: declaredR
  let commands := p.cmds.toList.map fun
    | .inl c => c
    | .inr (true, is) => .simplify (byItem.get? (is.headD 0) |>.getD ⟨"", .error "internal error: a lost query"⟩)
    | .inr (false, is) => .getValue (is.map fun i => (byItem.get? i).getD ⟨"", .error "internal error: a lost term"⟩)
  let declared := declaredR.reverse
  let dtNames := withParTypes p.commands declared { mkDtNames p.dts with sort := fun i => p.sorts[i - 1]? }
  let names : Eunoia.Names := { sort := fun i => p.sorts[i - 1]?, dt := dtNames }
  { decls := p.decls.toList, names, queries := queriesR.reverse, dtNames,
    assertions := assertionsR.reverse, logic := p.logic, decision := p.decision,
    symbols := p.symbols.toList, declared, commands, produceModels := p.produceModels,
    produceProofs := p.produceProofs, options := p.options }

/-- Read a script (`prepareScript`), its terms directly (`Elab.run`). -/
def readScript (input : String) (cvc5Output : Bool := false) : Except String Script := do
  let p ← prepareScript input cvc5Output
  let reads ← Profile.time "frontend" (fun _ => "read terms") fun _ => Elab.run p.inputs
  return p.build reads

end Telos.Frontend
