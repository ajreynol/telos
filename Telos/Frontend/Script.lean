import Cpc.Api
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

Terms are read into nodes directly (`Telos/Frontend/Elab.lean`, `Reader.direct`),
as Logos's parser reads them: the symbols of CPC are those of its table, so a
term means what it means in a CPC proof. A script that reader does not read (a
parametric datatype or sort) is read through Logos's parser, as
`--reader=logos` reads every script, and `--reader=compare` checks that the two
read each term alike. Through Logos's parser, the script is rewritten into a
Eunoia input that it accepts: declarations are kept, and `(simplify t)` becomes
the assumption `(assume @sN (= t t))`, from which `t` is taken back. Logos
numbers declared constants and sorts (`UConst i`, `USort i`) in declaration
order; the front end replays that numbering to map constants back to their
names, so that they become `Node.var`s (which `Node.toEo` numbers by name,
`constId`).

Supported commands: `declare-const`, `declare-fun`, `declare-sort`,
`declare-datatypes` and `declare-datatype`, `define-fun`, `simplify`, `assert`,
`check-sat` and `set-logic`; of `set-option`, only `:decision`; `set-info`
and `exit` are ignored.
Scripts of `simplify` queries have no assertions; a benchmark for the
preprocessor has assertions and one `check-sat` after them (incremental scripts
are not supported).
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

/-- What an item of the script read by Logos's parser is (`readScript`). -/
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
  /-- Every `(set-option :key value)`, in order (`Cvc5Opts.lean` checks and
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
      let ren := bound.map (fun x => (x, x)) ++ ren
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
  let bound := out.toList.map binderVars
  let mut used : Std.HashSet String := atoms.fold (fun u a _ => u.insert a) {}
  let mut res : Array Sexp := #[]
  for h : i in [0:out.size] do
    match out[i] with
    | .expr [.atom "define-fun", f, .expr args, ty, t] =>
      let avoid := if args.isEmpty then [] else (bound.zipIdx.filter (·.2 != i)).flatMap (·.1)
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

private structure LetName where
  name : String
  isLocal : Bool

private structure LetLowering where
  used : Std.HashMap String Nat
  next : Nat := 0
  definitions : Array Sexp := #[]

private abbrev LetM := StateT LetLowering (Except String)

private def freshLetName : LetM String := do
  let st ← get
  let mut i := st.next
  while st.used.contains s!"@telos.let{i}" do i := i + 1
  modify fun s => { s with next := i + 1 }
  return s!"@telos.let{i}"

private def defineLet (name : String) (params : List String) (body : Sexp) : LetM Unit :=
  -- CPC reads the arguments before substituting them as terms. The declared
  -- parameter sorts have no effect on a macro.
  let args := params.map fun p => Sexp.expr [.atom p, .atom "Bool"]
  modify fun s => { s with definitions := s.definitions.push (.expr [.atom "define", .atom name, .expr args, body]) }

private def inBinder (env : Std.TreeMap String LetName) (bs : List Sexp) : Std.TreeMap String LetName :=
  bs.foldl (fun env b => match b with
    | .expr [.atom x, _] => env.insert x ⟨x, true⟩
    | _ => env) env

/-- Lower SMT-LIB `let` to CPC definitions. Outside binders a right-hand side
gets a shared definition. Under a binder a macro takes the binding values and
any enclosing variables its body uses. Each right-hand side is read in the
outer scope and is passed as a term, so repeated uses share the parsed term. -/
private partial def lowerLets (env : Std.TreeMap String LetName) (underBinder : Bool) (s : Sexp) : LetM Sexp := do
  match s with
  | .atom a => return .atom ((env[a]?).map (·.name) |>.getD a)
  | .expr [.atom "let", .expr bs, body] =>
    if bs.isEmpty then return ← lowerLets env underBinder body
    let mut bodyEnv := env
    let mut bindings : Array (String × Sexp) := #[]
    let mut names : Std.HashSet String := {}
    for b in bs do
      let .expr [name, t] := b | throw s!"Error: expected a let binding, got {b}"
      let (x, _) ← (Logos.Parser.parseSymbol (T := Term) name).run {}
      if names.contains x then throw s!"Error: repeated let binding {x}"
      names := names.insert x
      let p ← freshLetName
      let value ← lowerLets env underBinder t
      if !underBinder then defineLet p [] value
      bindings := bindings.push (p, value)
      bodyEnv := bodyEnv.insert x ⟨p, underBinder⟩
    if !underBinder then return ← lowerLets bodyEnv false body
    let mut captures : Array (String × String) := #[]
    for (x, binding) in env.toList do
      if !binding.isLocal || names.contains x then continue
      let p ← freshLetName
      captures := captures.push (p, binding.name)
      bodyEnv := bodyEnv.insert x ⟨p, true⟩
    let body ← lowerLets bodyEnv true body
    let used := countAtoms {} body
    captures := captures.filter fun (p, _) => used.contains p
    let f ← freshLetName
    defineLet f (bindings.toList.map Prod.fst ++ captures.toList.map Prod.fst) body
    return .expr (.atom f :: bindings.toList.map Prod.snd ++ captures.toList.map (Sexp.atom ∘ Prod.snd))
  | .expr [.atom q, .expr bs, body] =>
    if isBinderHead q then
      return .expr [.atom q, .expr bs, ← lowerLets (inBinder env bs) true body]
    if q == "as" || q == "_" then return s
    return .expr (← [.atom q, .expr bs, body].mapM (lowerLets env underBinder))
  | .expr xs =>
    if xs.head? == some (.atom "as") || xs.head? == some (.atom "_") then return s
    return .expr (← xs.mapM (lowerLets env underBinder))

private def scriptAssume (name : String) (t : Sexp) : Sexp :=
  .expr [.atom "assume", .atom name, t]

private def scriptQuery (i : Nat) (t : Sexp) : Sexp :=
  scriptAssume s!"@s{i}" (.expr [.atom "=", t, t])

private def parseScriptTerms (cmds : Array Sexp) : Except String (List Term) := do
  let used := cmds.foldl countAtoms {}
  let cmds ← if !used.contains "let" then pure cmds else do
    let (out, _) ← (do
      let mut out := #[]
      for cmd in cmds do
        let cmd ← match cmd with
          | .expr [.atom "define", f, .expr ps, t] =>
            pure (.expr [.atom "define", f, .expr ps, ← lowerLets (inBinder {} ps) (!ps.isEmpty) t])
          | .expr [.atom "assume", .atom name, t] =>
            pure (scriptAssume name (← lowerLets {} false t))
          | _ => pure cmd
        out := (out ++ (← get).definitions).push cmd
        modify fun s => { s with definitions := #[] }
      return out : LetM _).run { used }
    pure out
  return (← parseProof ("\n".intercalate (cmds.toList.map Sexp.serialize))).1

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

/-- Numerical types of script declarations and the current binder scope. -/
structure NumEnv where
  globals : Std.HashMap String NumTy := {}
  locals : List (String × NumTy) := []

def NumEnv.lookup (e : NumEnv) (x : String) : Option NumTy :=
  (e.locals.lookup x).orElse fun _ => e.globals[x]?

def NumEnv.bindLocal (e : NumEnv) (x : String) (T : NumTy) : NumEnv :=
  { e with locals := (x, T) :: e.locals }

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

/-- `nameConsts`, visiting each shared subterm once: the parser shares the terms
of `let`s, which a tree walk unfolds, and computes each constant's number once. -/
unsafe def nameConstsImpl (name : Nat → Option String) (t : Term) : Term :=
  (go t).run' ({}, {})
where
  go (t : Term) : StateM (Std.HashMap USize Term × Std.HashMap Nat Nat) Term := do
    let k := ptrAddrUnsafe t
    if let some r := (← get).1[k]? then return r
    let r ← match t with
      | .UConst i T => do
        let T ← go T
        match (← get).2[i]? with
        | some j => pure (.UConst j T)
        | none =>
          match name i with
          | some s =>
            let j := constId s
            modify fun (m, ids) => (m, ids.insert i j)
            pure (.UConst j T)
          | none => pure (.UConst i T)
      | .Apply f a => pure (.Apply (← go f) (← go a))
      | .Var n T => pure (.Var n (← go T))
      | .UOp1 op i => pure (.UOp1 op (← go i))
      | .UOp2 op i j => pure (.UOp2 op (← go i) (← go j))
      | .UOp3 op i j k => pure (.UOp3 op (← go i) (← go j) (← go k))
      | t => pure t
    modify fun (m, ids) => (m.insert k r, ids)
    return r

/-- Renumber the constants the parser numbered in declaration order by their
names (`constId`), as `Node.toEo` numbers them. -/
@[implemented_by nameConstsImpl]
partial def nameConsts (name : Nat → Option String) : Term → Term
  | .UConst i T =>
    let T := nameConsts name T
    match name i with
    | some s => .UConst (constId s) T
    | none => .UConst i T
  | .Apply f a => .Apply (nameConsts name f) (nameConsts name a)
  | .Var n T => .Var n (nameConsts name T)
  | .UOp1 op i => .UOp1 op (nameConsts name i)
  | .UOp2 op i j => .UOp2 op (nameConsts name i) (nameConsts name j)
  | .UOp3 op i j k => .UOp3 op (nameConsts name i) (nameConsts name j) (nameConsts name k)
  | t => t

/-- The left-hand side of `(= t t)`. -/
def eqLhs? : Term → Option Term
  | .Apply (.Apply (.UOp UserOp.eq) t) _ => some t
  | _ => none

/-- The innermost subterm of `t` that `Node.ofEo` does not read (one whose
arguments it reads), for the error: the operator telos does not support. -/
partial def unreadable (t : Term) : Term :=
  let (_, xs) := eoSpine t
  -- the arguments, with the elements of lists (of `distinct`, of a binder's
  -- variables) in place of the lists
  let rec elems (x : Term) : List Term :=
    match eoSpine x with
    | (.__eo_List_cons, [y, rest]) | (.UOp UserOp._at__at_TypedList_cons, [y, rest]) => y :: elems rest
    | (.__eo_List_cons, _) | (.UOp UserOp._at__at_TypedList_cons, _) => []
    | _ => if x == .__eo_List_nil then [] else [x]
  match (xs.flatMap elems).find? fun x => (Node.ofEo [] x).isNone with
  | some x => unreadable x
  | none => t

/-- The error for a term that `Node.ofEo` does not read. -/
def unsupportedTerm (t : Term) : String :=
  let s := Eunoia.print {} (unreadable t)
  s!"the term uses an operator telos does not support yet: {if s.length ≤ 160 then s else (s.take 160).toString ++ "…"}"

/-- Read a node from a term of the script, with the nodes of the declared
constants `consts` (`Node.ofEoIn`). -/
def toNode (name : Nat → Option String) (t : Term) (consts : Std.HashMap Nat Node := {}) :
    Except String Node :=
  match eqLhs? t with
  | none => .error "internal error: unexpected assumption"
  | some t =>
    let t := nameConsts name t
    match Node.ofEo [] t consts with
    | some n => .ok n
    | none => .error (unsupportedTerm t)

/-- `toNode`, with the cache `c` of `Node.ofEoWith`, and the cache after. -/
def toNodeWith (c : Node.OfEoCache) (name : Nat → Option String) (t : Term)
    (keepCacheOnError : Bool := true) :
    Except String Node × Node.OfEoCache :=
  match eqLhs? t with
  | none => (.error "internal error: unexpected assumption", c)
  | some t =>
    let t := nameConsts name t
    match Node.ofEoWith c [] t keepCacheOnError with
    | (some n, c) => (.ok n, c)
    | (none, c) => (.error (unsupportedTerm t), c)

/-! ### Annotations of quantifiers

Logos's parser has no attributes (`!`: CPC has no patterns). An annotated
quantifier `(forall bs (! body :pattern (p₁ … pₙ) :no-pattern t :qid n))` is
read without its annotation, and its annotation is read on the side: the
quantifier and each term of its annotation are read as assumptions of their
own, in the binders and `let`s around the quantifier (`Frame`), then put back
on the quantifier's node as its pattern list (`INST_PATTERN_LIST`). A `:named`
term is read as its term. -/

/-- A binder or `let` around a subterm. -/
inductive Frame where
  | binder (head : String) (bs : Sexp)
  | lets (bs : Sexp)

/-- `s` in the frames (the innermost first). -/
def wrapFrames (fs : List Frame) (s : Sexp) : Sexp :=
  fs.foldl (fun s f => match f with
    | .binder h bs => .expr [.atom h, bs, s]
    | .lets bs => .expr [.atom "let", bs, s]) s

/-- The number of binders of the frames. -/
def Frame.binders (fs : List Frame) : Nat := (fs.filter fun | .binder .. => true | _ => false).length

/-- An element of an annotation: a pattern, an excluded term, or `:qid`. -/
inductive AnnotElem where
  | pattern (ts : List Sexp)
  | noPattern (t : Sexp)
  | qid (name : String)

/-- An annotated quantifier: its frames, the quantifier without its
annotation, and the annotation. -/
structure Annot where
  /-- The command it is in. -/
  item : Nat := 0
  frames : List Frame
  quant : Sexp
  bs : Sexp
  elems : List AnnotElem

/-- The attributes of a `!`: the annotation's elements, and whether all are
supported. -/
partial def readAttrs : List Sexp → Except String (List AnnotElem)
  | [] => pure []
  -- (cvc5's parser ignores an empty pattern)
  | .atom ":pattern" :: .expr [] :: rest => readAttrs rest
  | .atom ":pattern" :: .expr ts :: rest => return .pattern ts :: (← readAttrs rest)
  | .atom ":no-pattern" :: t :: rest => return .noPattern t :: (← readAttrs rest)
  | .atom ":qid" :: .atom n :: rest => return .qid n :: (← readAttrs rest)
  | .atom ":named" :: .atom _ :: rest => readAttrs rest
  -- (cvc5 ignores these)
  | .atom ":skolemid" :: _ :: rest | .atom ":weight" :: _ :: rest => readAttrs rest
  | a :: _ => throw s!"unsupported attribute: {a.serialize}"

/-- `s` without its annotations, and the annotated quantifiers in it. -/
partial def stripAnnots (fs : List Frame) (s : Sexp) : Except String (Sexp × Array Annot) := do
  match s with
  | .expr [.atom q, bs, body] =>
    if q == "forall" || q == "exists" then
      let fs' := Frame.binder q bs :: fs
      match body with
      | .expr (.atom "!" :: b :: attrs) =>
        let (b', as) ← stripAnnots fs' b
        let elems ← readAttrs attrs
        let quant := Sexp.expr [.atom q, bs, b']
        if elems.isEmpty then return (quant, as)
        return (quant, as.push { frames := fs, quant, bs, elems })
      | _ =>
        let (b', as) ← stripAnnots fs' body
        return (.expr [.atom q, bs, b'], as)
    else if q == "let" then
      let (bs', as₁) ← stripAnnots fs bs
      -- the frame has the bindings without their annotations (`bs'`), since
      -- the terms read in it go to Logos's parser
      let (b', as₂) ← stripAnnots (Frame.lets bs' :: fs) body
      return (.expr [.atom q, bs', b'], as₁ ++ as₂)
    else
      let (cs, as) ← stripList fs [bs, body]
      return (.expr (.atom q :: cs), as)
  | .expr [.atom "!", t, .atom ":named", .atom _] => stripAnnots fs t
  | .expr (.atom "!" :: _) => throw s!"unsupported annotation: {s.serialize}"
  | .expr cs =>
    let (cs', as) ← stripList fs cs
    return (.expr cs', as)
  | s => return (s, #[])
where
  stripList (fs : List Frame) (cs : List Sexp) : Except String (List Sexp × Array Annot) :=
    cs.foldlM (fun (acc, as) c => do
      let (c', as') ← stripAnnots fs c
      return (acc ++ [c'], as ++ as')) ([], #[])

/-- The assumptions that read an annotation: its quantifier, then each term
of its patterns and excluded terms, each as `(forall bs (= t t))`, in the
frames. -/
def Annot.reads (a : Annot) : List Sexp :=
  let term (t : Sexp) := wrapFrames a.frames (.expr [.atom "forall", a.bs, .expr [.atom "=", t, t]])
  wrapFrames a.frames a.quant :: a.elems.flatMap fun
    | .pattern ts => ts.map term
    | .noPattern t => [term t]
    | .qid _ => []

/-- The node of `t` read in `k` binders: its body below them. -/
def peelBinders : Nat → Node → Node
  | 0, n => n
  | k + 1, n => peelBinders k (n.getChildren[1]?.getD n)

/-- The string constant of a name. -/
def strConst (s : String) : Node := .const (.string (s.toList.map Char.toNat))

/-- The quantifier and its pattern list, from the nodes its assumptions read
(`Annot.reads`). -/
def Annot.build (a : Annot) (nodes : List Node) : Option (Node × Node) := do
  let k := Frame.binders a.frames
  let q ← nodes.head?
  let q := peelBinders k q
  let mut rest := nodes.tail
  let term (n : Node) : Node := ((peelBinders (k + 1) n).getChildren[0]?).getD n
  let mut ps : Array Node := #[]
  for e in a.elems do
    match e with
    | .pattern ts =>
      let (here, more) := (rest.take ts.length, rest.drop ts.length)
      rest := more
      ps := ps.push (.app (.kind .INST_PATTERN) (here.map term).toArray)
    | .noPattern _ =>
      let some t := rest.head? | none
      rest := rest.tail
      ps := ps.push (.app (.kind .INST_NO_PATTERN) #[term t])
    | .qid n => ps := ps.push (.app (.kind .INST_ATTRIBUTE) #[strConst "qid", strConst n])
  let .app (.kind k) #[_, _] := q | none
  if !k.isQuantifier then none else
    return (q, .app (.kind .INST_PATTERN_LIST) ps)

/-- Attach the pattern lists in `σ`, looking up each quantifier before its
children change and attaching its list after visiting the nested quantifiers.
Cache each result to preserve sharing of `let` subterms. -/
partial def annotate (σ : Std.HashMap Key Node) (n : Node) : Node :=
  if σ.isEmpty then n else (visit n).run' {}
where
  visit (n : Node) : StateM (Std.HashMap Key Node) Node := do
    match n with
    | .app op cs =>
      let key : Key := ⟨n⟩
      if let some result := (← get)[key]? then return result
      let patterns := σ[key]?
      let cs ← cs.mapM visit
      let result := Node.app op (patterns.elim cs cs.push)
      modify (·.insert key result)
      return result
    | n => return n

/-- The term has a macro with arguments as a value (not applied), or an element
`@S_i` of a sort. -/
partial def hasFnValue (macros : List String) : Sexp → Bool
  | .atom a => macros.contains a || a.startsWith "@"
  | .expr (.atom _ :: args) => args.any (hasFnValue macros)
  | .expr xs => xs.any (hasFnValue macros)

/-- How the terms of a script are read into nodes. -/
inductive Reader where
  /-- By Logos's parser, then `Node.ofEo`. -/
  | logos
  /-- Directly (`Elab.lean`); a script it does not read, through Logos's parser. -/
  | direct
  /-- Both, failing on the first term they read differently. -/
  | compare
  deriving BEq, Inhabited

/-- The smallest subterms where two nodes differ. -/
partial def firstDiff (a b : Node) : Node × Node :=
  match a, b with
  | .app f cs, .app g ds =>
    if f == g && cs.size == ds.size then
      match (cs.zip ds).find? (fun (c, d) => c != d) with
      | some (c, d) => firstDiff c d
      | none => (a, b)
    else
      match f, g with
      | .node _ x, .node _ y => if x != y then firstDiff x y else (a, b)
      | _, _ => (a, b)
  | _, _ => (a, b)

/-- The first item read differently by the two readers, as an error. -/
def compareReads (items : Array (ItemKind × String)) (old new : Array (Except String Node)) :
    Except String Unit := do
  for i in [0:items.size] do
    let src := (items[i]!).2
    let src := if src.length ≤ 200 then src else (src.take 200).toString ++ "…"
    match old[i]?, new[i]? with
    | some (.ok a), some (.ok b) =>
      if a != b then
        let (x, y) := firstDiff a b
        let shw (n : Node) : String := ((toString (repr n)).take 1500).toString
        throw s!"reader mismatch on item {i} ({src}):\n logos:  {a}\n direct: {b}\n at logos:  {shw x}\n at direct: {shw y}"
    | some (.error _), some (.error _) => pure ()
    | some (.ok a), some (.error e) =>
      throw s!"reader mismatch on item {i} ({src}): logos reads {a}, direct fails: {e}"
    | some (.error e), some (.ok b) =>
      throw s!"reader mismatch on item {i} ({src}): direct reads {b}, logos fails: {e}"
    | _, _ => throw s!"reader mismatch: item {i} ({src}) is missing"

/-- Read a script. Numerals in positions of type `Real` are reals
(`cvc5Numerals`). With `cvc5Output`, the script is cvc5's output (its
preprocessed assertions, a replayed trace), whose constants are read as cvc5
prints them. -/
def readScript (input : String) (cvc5Output : Bool := false) (reader : Reader := .direct) :
    Except String Script := do
  let ss ← Profile.time "frontend" (fun _ => "read s-expressions") fun _ => Sexp.Parser.manySexps!.run input
  let ss := Profile.time "frontend" (fun _ => "desugar") fun _ => desugar ss
  let mut decls := #[]
  let mut eunoia : Array Sexp := #[]
  let mut consts : Array String := #[]
  let mut sorts : Array String := #[]
  let mut dts : Array (String × DtDeclared) := #[]
  -- the sources of the terms Logos's parser reads (assertions, queries, the
  -- terms of `get-value`, the declared constants), in order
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
  let mut annots : Array Annot := #[]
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
          let src := t.serialize
          let t := cvc5Numerals numEnv cvc5Output false (bvNumerals t)
          eunoia := eunoia.push (scriptQuery items.size t)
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
        eunoia := eunoia.push s
        symbols := symbols.push ⟨[x], (Sexp.expr [.atom "declare-fun", .atom x, .expr [], ty]).serialize⟩
        if !isSort then
          eunoia := eunoia.push (scriptQuery items.size (.atom (Eunoia.symbol x)))
          items := items.push (.decl, x)
      | .expr [.atom "declare-fun", .atom x, .expr args, ret] =>
        consts := consts.push x
        direct := direct.push (.cmd s)
        -- Eunoia has no `declare-fun`; a function is a constant of arrow type.
        let ty := if args.isEmpty then ret else .expr (.atom "->" :: args ++ [ret])
        decls := decls.push (Sexp.expr [.atom "declare-const", .atom x, ty]).serialize
        eunoia := eunoia.push s
        symbols := symbols.push ⟨[x], s.serialize⟩
        eunoia := eunoia.push (scriptQuery items.size (.atom (Eunoia.symbol x)))
        items := items.push (.decl, x)
      | .expr [.atom "declare-sort", .atom x, _] =>
        direct := direct.push (.cmd s)
        sorts := sorts.push x
        decls := decls.push s.serialize
        eunoia := eunoia.push s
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
        eunoia := eunoia.push s
        symbols := symbols.push ⟨names, s.serialize⟩
      | .expr [.atom "declare-datatype", .atom name, body] =>
        let dd ← readConstructors body
        dts := dts.push (name, dd)
        direct := direct.push (.cmd s)
        -- As `declare-datatypes`, which Logos's parser reads.
        let arity := Sexp.atom (toString dd.params.length)
        let s' := Sexp.expr [.atom "declare-datatypes", .expr [.expr [.atom name, arity]], .expr [body]]
        decls := decls.push s'.serialize
        eunoia := eunoia.push s'
        symbols := symbols.push ⟨name :: dd.consNames, s'.serialize⟩
      -- A macro, as Eunoia's `define` (without the return type).
      | .expr [.atom "define-fun", .atom f, .expr args, _, body] =>
        direct := direct.push (.cmd s)
        eunoia := eunoia.push (.expr [.atom "define", .atom f, .expr args, body])
      | .expr [.atom "simplify", t] =>
        direct := direct.push (.term t)
        let (t, as) ← stripAnnots [] t
        annots := annots ++ as.map ({ · with item := items.size })
        cmds := cmds.push (.inr (true, [items.size]))
        eunoia := eunoia.push (scriptQuery items.size t)
        items := items.push (.simplify, t.serialize)
      | .expr [.atom "assert", t] =>
        if checkSat then throw "incremental scripts are not supported: an assertion after check-sat"
        direct := direct.push (.term t)
        let (t, as) ← stripAnnots [] t
        annots := annots ++ as.map ({ · with item := items.size })
        eunoia := eunoia.push (scriptAssume s!"@s{items.size}" t)
        items := items.push (.assert, t.serialize)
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
  let constName := fun i => consts[i - 1]?
  let dtNames := { mkDtNames dts with sort := fun i => sorts[i - 1]? }
  let names : Eunoia.Names :=
    { sort := fun i => sorts[i - 1]?, dt := dtNames }
  -- the terms read directly, unless the script is one the direct reader does not read
  let directReads : Option (Array (Except String Node)) :=
    if reader == .logos then none else
      Profile.time "frontend" (fun _ => "read terms directly") fun _ => (Elab.run direct).toOption
  let build (reads : Array (Except String Node)) (dtNames : DtNames) : Script := Id.run do
    let mut queriesR : List Query := []
    let mut assertionsR : List Assertion := []
    let mut byItem : Std.HashMap Nat Query := {}
    let mut declaredR : List (String × Node) := []
    for ((k, src), i) in items.toList.zipIdx do
      let r := reads[i]?.getD (.error "internal error: a lost item")
      match k with
      | .simplify | .value =>
        let q : Query := ⟨src, r⟩
        byItem := byItem.insert i q
        if k == .simplify then queriesR := q :: queriesR
      | .assert => assertionsR := ⟨src, r⟩ :: assertionsR
      | .decl => if let .ok n := r then declaredR := (src, n) :: declaredR
    let commands := cmds.toList.map fun
      | .inl c => c
      | .inr (true, is) => .simplify (byItem.get? (is.headD 0) |>.getD ⟨"", .error "internal error: a lost query"⟩)
      | .inr (false, is) => .getValue (is.map fun i => (byItem.get? i).getD ⟨"", .error "internal error: a lost term"⟩)
    { decls := decls.toList, names := { names with dt := dtNames }, queries := queriesR.reverse,
      dtNames, assertions := assertionsR.reverse, logic, decision, symbols := symbols.toList,
      declared := declaredR.reverse, commands, produceModels, produceProofs, options }
  if reader == .direct then
    if let some reads := directReads then return build reads dtNames
  -- the annotations, read after the assertions
  for a in annots do
    for r in a.reads do
      eunoia := eunoia.push (scriptAssume s!"@a{eunoia.size}" r)
  let assums ← Profile.time "frontend" (fun _ => "Logos's parser") fun _ => parseScriptTerms eunoia
  let read := items.toList.zip assums
  -- the declared constants, each read once: their occurrences share its node,
  -- whose type is computed once (`Node.ofEoIn`). By their numbers (`constId`
  -- of the name), so only when no two declarations have the same name.
  let distinctNames := (consts.foldl (fun (m : Std.HashSet String) c => m.insert c) {}).size == consts.size
  -- (with one cache, so that the constants of a type share it: `OfEoCache.types`)
  let (cmap, c₀) : Std.HashMap Nat Node × Node.OfEoCache := if !distinctNames then ({}, {}) else
    read.foldl (init := ({}, {})) fun (m, c) ((k, src), t) =>
      if k != .decl then (m, c) else
      match toNodeWith c constName t (keepCacheOnError := false) with
      | (.ok n@(.var x _), c) => (if x == src then m.insert (constId x) n else m, c)
      | (_, c) => (m, c)
  -- Share nodes across reads, keeping only the declared constants on failure.
  let mut cache : Node.OfEoCache := { types := c₀.types, dtDecls := c₀.dtDecls, consts := cmap }
  -- the annotated quantifiers
  let mut aux := assums.drop items.size
  -- (by command: the same quantifier may have other annotations elsewhere)
  let mut σs : Std.HashMap Nat (Std.HashMap Key Node) := {}
  for a in annots do
    let k := a.reads.length
    let mut nodes : List Node := []
    for t in (aux.take k).reverse do
      let (r, c) := Node.ofEoWith cache [] (nameConsts constName t) (keepCacheOnError := false)
      cache := c
      if let some n := r then nodes := n :: nodes
    aux := aux.drop k
    if nodes.length == k then
      if let some (q, patterns) := a.build nodes then
        σs := σs.insert a.item (((σs.get? a.item).getD {}).insert ⟨q⟩ patterns)
  let read := read.zipIdx
  let mut queriesR : List Query := []
  let mut assertionsR : List Assertion := []
  let mut byItem : Std.HashMap Nat Query := {}
  let mut declaredR : List (String × Node) := []
  for (((k, src), t), i) in read do
    if k == .simplify || k == .value then
      let (r, c) := toNodeWith cache constName t (keepCacheOnError := false)
      cache := c
      let q : Query := ⟨src, r.map (annotate ((σs.get? i).getD {}))⟩
      byItem := byItem.insert i q
      if k == .simplify then queriesR := q :: queriesR
    else if k == .assert then
      let t := nameConsts constName t
      let (r, c) := Node.ofEoWith cache [] t (keepCacheOnError := false)
      cache := c
      assertionsR := ⟨src, match r with
        | some n => .ok (annotate ((σs.get? i).getD {}) n)
        | none => .error (unsupportedTerm t)⟩ :: assertionsR
    else if k == .decl then
      let (r, c) := toNodeWith cache constName t (keepCacheOnError := false)
      cache := c
      if let .ok n := r then declaredR := (src, n) :: declaredR
  let queries := queriesR.reverse
  let assertions := assertionsR.reverse
  let declared := declaredR.reverse
  -- the instances of parametric datatypes, as the declarations write them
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
  let parTypes : List (String × String) := declared.foldl (init := []) fun acc (x, n) =>
    match n.getType, declTypes.get? x with
    | some T, some ty => instTypes T ty acc
    | _, _ => acc
  let dtNames := { dtNames with parType := fun s => (parTypes.find? (·.1 == s)).map (·.2) }
  let names : Eunoia.Names := { names with dt := dtNames }
  let commands := cmds.toList.map fun
    | .inl c => c
    | .inr (true, is) => .simplify (byItem.get? (is.headD 0) |>.getD ⟨"", .error "internal error: a lost query"⟩)
    | .inr (false, is) => .getValue (is.map fun i => (byItem.get? i).getD ⟨"", .error "internal error: a lost term"⟩)
  if reader == .compare then
    if let some reads := directReads then
      -- the items as Logos's parser read them, in order
      let old : Array (Except String Node) := read.toArray.map fun (((k, _), _), i) =>
        match k with
        | .simplify | .value => (byItem.get? i).map (·.node) |>.getD (.error "lost")
        | .assert => .error "assert"
        | .decl => .error "decl"
      let old := Id.run do
        let mut old := old
        let mut j := 0
        for (((k, _), _), i) in read do
          if k == .assert then
            old := old.set! i ((assertions[j]?).map (·.node) |>.getD (.error "lost"))
            j := j + 1
        let mut decl := declared
        for (((k, src), _), i) in read do
          if k == .decl then
            match decl with
            | (x, n) :: rest => if x == src then old := old.set! i (.ok n); decl := rest
            | [] => pure ()
        return old
      -- (a declared constant Logos's path does not keep is not compared)
      let reads := reads.mapIdx fun i r =>
        let o := old[i]?.getD (.error "lost")
        if (items[i]?.map (·.1)) == some ItemKind.decl && o.toOption.isNone then o else r
      compareReads items old reads
  return { decls := decls.toList, names, queries, dtNames, assertions, logic, decision,
           symbols := symbols.toList, declared, commands, produceModels, produceProofs, options }

end Telos.Frontend
