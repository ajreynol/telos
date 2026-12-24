import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Frontend.Script
import Telos.Frontend.DefinitionOrder
import Telos.Core.Node.PrintLet
import Telos.Preprocess.Preprocess
import Telos.Preprocess.ProofExt
import Telos.Core.Proof.Shared
import Telos.Core.Node.Shared
import Telos.Core.Node.CheckedType

/-!
# `-o post-asserts`

Preprocesses the assertions of a benchmark (`Telos/Preprocess/`) and prints the
result as cvc5 does with `-o post-asserts`: the logic, the declarations the
result uses (sorts and datatypes first, then constants and functions, each in
declaration order), the assertions, and `check-sat`.

Skolems are printed as cvc5 prints them, as declared symbols named after their
identifier (`@purify_1`, `@int_div_by_zero_2`), declared after the other
symbols. cvc5 numbers them in the order it creates them, from a counter it
shares with other internal symbols; telos numbers them from 1 in the order
they occur in the output, so the names agree only up to renaming.

The definitions of the variables that non-clausal simplification solved are
printed as `define-fun`s, as cvc5 prints its top-level substitutions, and the
variables are not declared.

Terms are printed as cvc5 prints them by default (`--dag-thresh=1`), their
shared subterms bound by `let` (`Telos/Core/Node/PrintLet.lean`).

Deviations from cvc5: `define-fun`s are macros, expanded when the script is
read, so they are not printed, nor are the `(assert true)` that cvc5 keeps in
their place.

With a proof (`telos --post-asserts --proof`), the CPC proof of
`(= (and a₁ … aₙ true true) C)` follows, for `aᵢ` the input assertions and `C`
the conjunction of the preprocessed assertions and the definitions (the
pipeline, `Telos/Preprocess/Pipeline.lean`), in which the skolems are their
CPC terms (`(@purify t)` for `@purify_k`). It is built from the pipeline's
certificate after preprocessing (`Proof.emitProof` with
`Preprocess.preprocessExt`), printed with shared terms defined once
(`Proof.renderShared`). The output does not depend on whether a proof is
produced (`postAssertsFull_output`).
-/

namespace Telos.Frontend

/-- The symbols of an SMT-LIB text: its tokens other than parentheses, a quoted
symbol (`|a b|`) or a string as one. -/
def tokens (s : String) : List String :=
  let (ts, t, _) := s.foldl (init := (([] : List String), "", none)) fun (ts, t, quote) c =>
    match quote with
    | some q => if c == q then ((t.push c) :: ts, "", none) else (ts, t.push c, quote)
    | none =>
      if c == '|' || c == '"' then (t :: ts, String.singleton c, some c)
      else if c == '(' || c == ')' || c.isWhitespace then (if t.isEmpty then ts else t :: ts, "", none)
      else (ts, t.push c, none)
  (t :: ts).filter (!·.isEmpty)

/-- The declarations needed by the texts `ts`: those of the symbols they use,
and of the symbols those declarations use, in the order of `syms`. Linear in
the size of the texts: the symbols are found by name in a hash map. -/
def usedSymbols (syms : List Symbol) (ts : List String) : List Symbol := Id.run do
  let syms := syms.toArray
  let mut byName : Std.HashMap String (Array Nat) := {}
  for h : i in [0:syms.size] do
    for n in syms[i].names do
      byName := byName.insert n ((byName.getD n #[]).push i)
  let mut usedDecls : Std.HashSet String := {}
  let mut seenToks : Std.HashSet String := {}
  let mut work : Array String := (ts.flatMap tokens).toArray
  while 0 < work.size do
    let t := work.back!
    work := work.pop
    if seenToks.contains t then continue
    seenToks := seenToks.insert t
    for i in byName.getD t #[] do
      let some sym := syms[i]? | continue
      let d := sym.decl
      if !usedDecls.contains d then
        usedDecls := usedDecls.insert d
        work := work ++ (tokens d).toArray
  return syms.toList.filter fun s => usedDecls.contains s.decl

/-- The skolems of the nodes `ns` that are not inside another skolem, each once,
in order of first occurrence. Each shared subterm is visited once. -/
partial def topSkolems (ns : List Node) : Array Node :=
  (ns.foldl (fun st n => go n st) (({} : Std.HashSet Key), #[])).2
where
  go (n : Node) (st : Std.HashSet Key × Array Node) : Std.HashSet Key × Array Node :=
    match n with
    | .skolem .. => if st.1.contains ⟨n⟩ then st else (st.1.insert ⟨n⟩, st.2.push n)
    | .app op cs =>
      if st.1.contains ⟨n⟩ then st else
      let st := (st.1.insert ⟨n⟩, st.2)
      cs.foldl (fun st c => go c st) (match op with | .node _ f => go f st | _ => st)
    | _ => st

/-- `n` with each skolem of `σ` replaced by its symbol. Each shared subterm is
visited once, and stays shared. -/
partial def substSkolems (σ : Std.HashMap Key Node) (n : Node) : Node :=
  if σ.isEmpty then n else (go n).run' {}
where
  go (n : Node) : StateM (Std.HashMap Key Node) Node := do
    match n with
    | .skolem .. => return σ.getD ⟨n⟩ n
    | .app op cs =>
      if let some r := (← get)[(⟨n⟩ : Key)]? then return r
      let op ← match op with
        | .node k f => .node k <$> go f
        | op => pure op
      let r := .app op (← cs.mapM go)
      modify (·.insert ⟨n⟩ r)
      return r
    | n => return n

/-- The declaration of a symbol of type `T`, a function for an arrow type. -/
def declareFun (N : DtNames) (name : String) (T : TypeNode) : String :=
  let rec args : TypeNode → List TypeNode × TypeNode
    | .function a r => let (as, r) := args r; (a :: as, r)
    | T => ([], T)
  let (as, r) := args T
  s!"(declare-fun {name} ({" ".intercalate (as.map (·.toSmtLibWith N))}) {r.toSmtLibWith N})"

/-- The skolems of the nodes `ns`, each with the symbol that names it
(`@purify_1`, …, numbered in order of first occurrence) and its declaration. -/
def namedSkolems (N : DtNames) (ns : List Node) : List (Node × Node × String) :=
  (topSkolems ns).toList.zipIdx.filterMap fun (k, i) => do
    let .skolem id _ := k | none
    let T ← k.typeHint
    let name := s!"{id.name}_{i + 1}"
    return (k, Node.var name T, declareFun N name T)

/-- The symbol of each skolem of the nodes `ns` (`namedSkolems`). -/
def skolemSymbols (N : DtNames) (ns : List Node) : Std.HashMap Key Node :=
  .ofList ((namedSkolems N ns).map fun (k, v, _) => (⟨k⟩, v))

/-- The skolems of the assertions `ns` named as symbols (`@purify_1`, …), and
their declarations. -/
def nameSkolems (N : DtNames) (ns : List Node) : List Node × List String :=
  (ns.map (substSkolems (skolemSymbols N ns)), (namedSkolems N ns).map (·.2.2))

/-- The assertions of the script, as nodes (`define-fun`s expanded): what the
solver's correctness theorems are about. The hint gives a source location
for an obviously non-Boolean assertion. Check all assertions with one shared
typing cache before passing them to the solver. -/
def inputAssertions (sc : Script) : Except String (List Node) := do
  let as ← sc.assertions.mapM fun a => match a.cast with
    | .ok n =>
      if n.typeHint == some .boolean then pure n
      else throw s!"the assertion is not a well-typed formula: {a.source}"
    | .error e => throw s!"{e}: {a.source}"
  if Node.allCheckedBool as then return as
  else throw "an assertion is not a well-typed formula"

/-- The assertions of `sc`, and the preprocessing options for its logic and
the user's options `u`. -/
def ppInput (sc : Script) (u : Preprocess.UserOptions) :
    Except String (Preprocess.PPOptions × List Node) := do
  let logic ← Preprocess.Logic.parse (sc.logic.getD "ALL")
  let opts := Preprocess.PPOptions.ofLogic logic u
  let as ← inputAssertions sc
  return (opts, as)

/-- cvc5's node ids for the script `sc` with the assertions `as`,
approximated (`NodeOrder`): the symbols and the terms of the assertions in the
order cvc5's parser creates them (`DefinitionOrder.lean` for a script with
definitions). The nodes that
preprocessing creates are added from its certificate (`PassOrder`,
`Frontend.preprocessed`). -/
def inputOrder (sc : Script) (as : List Node) : NodeOrder :=
  -- the symbols declared before all terms, and the others at their places
  let (early, late) := sc.symbols.partition fun s => s.asserts == 0 && s.defs == 0
  let decls := early.flatMap (·.names)
  let consName : Node → Option String := fun
    | .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) #[] =>
      match T with
      | .datatype s _ => sc.dtNames.cons (DtNames.baseName s) i
      | _ => none
    | _ => none
  let late : Array (Nat × Nat × List Node) := if late.isEmpty then #[] else
    let add := fun (m : Std.HashMap String (List Node)) (x, n) => m.insert x (n :: m.getD x [])
    let terms := (sc.declared ++ sc.nullaryCons.filterMap fun c => (consName c).map (·, c)).foldl add {}
    late.toArray.map fun s => (s.asserts, s.defs, s.names.flatMap fun x => terms.getD x [])
  if sc.definitions.isEmpty then
    let lets := sc.assertions.map (·.lets.toList)
    NodeOrder.ofInput decls (lets.zipWith (fun ls a => ls ++ [a]) as) (late.map fun (i, _, ts) => (i, ts))
      sc.nullaryCons consName
  else
    (DefinitionOrder.number (.ofDecls decls) late sc.definitions (sc.assertions.toArray.map (·.lets)) as).withConstructors
      sc.nullaryCons consName

/-- Print the assertions `out` and definitions `defs` as cvc5's `-o post-asserts`
does (or `-o pre-asserts`, the tag). -/
def printPostAsserts (sc : Script) (out : Array Node) (defs : List Node) (tag : String := "post-asserts") : String :=
  -- the definitions `(= x t)`, printed as `define-fun`s; skolems named in both
  let defPairs := defs.filterMap fun
    | .app (.kind .EQUAL) #[.var x T, t] => some (x, T, t)
    | _ => none
  let (named, skolemDecls) := Profile.time "print" (fun _ => "nameSkolems") fun _ =>
    nameSkolems sc.dtNames (out.toList ++ defPairs.map (·.2.2))
  let k := out.size
  let out := named.take k
  let defLines := (defPairs.zip (named.drop k)).map fun ((x, T, _), t) =>
    s!"(define-fun {x} () {T.toSmtLibWith sc.dtNames} {t.toSmtLibLet sc.dtNames})"
  let asserts := Profile.time "print" (fun _ => "assertions") fun _ =>
    out.map fun n => s!"(assert {n.toSmtLibLet sc.dtNames})"
  let defined := defPairs.map (·.1)
  let decls := (Profile.time "print" (fun _ => "usedSymbols") fun _ => usedSymbols sc.symbols (asserts ++ defLines)).filter fun s =>
    !s.names.any defined.contains
  let isType (s : Symbol) := s.decl.startsWith "(declare-sort" || s.decl.startsWith "(declare-datatype"
  let lines := [s!";; {tag} start", s!"(set-logic {sc.logic.getD "ALL"})"] ++
    (decls.filter isType ++ decls.filter (!isType ·)).map (·.decl) ++ defLines ++ skolemDecls ++
    asserts ++ ["(check-sat)", s!";; {tag} end"]
  "\n".intercalate lines ++ "\n"

/-- The symbols of `sc`, the constants and functions with the types they were
read with, not as written. -/
def readSymbols (sc : Script) : List Symbol := Id.run do
  let mut left := sc.declared
  let mut out := #[]
  for s in sc.symbols do
    match s.names with
    | [x] =>
      -- (an overloaded name has a declaration for each type, in order)
      if let some (_, n@(.var _ T)) := left.find? (·.1 == x) then
        if s.decl.startsWith "(declare-fun" then
          left := left.erase (x, n)
          let args := " ".intercalate (T.getArgTypes.map (·.toSmtLibWith sc.dtNames))
          out := out.push { s with decl := s!"(declare-fun {x} ({args}) {T.getRangeType.toSmtLibWith sc.dtNames})" }
          continue
      out := out.push s
    | _ => out := out.push s
  return out.toList

/-- The output of `--pre-asserts`: the assertions as telos reads them, which the
solver's correctness theorems are about, before preprocessing. The definitions
are expanded. `scripts/check/reader-cvc5.py` compares them with the script. -/
def preAsserts (sc : Script) : Except String String := do
  sc.checkQueries
  let as ← inputAssertions sc
  return printPostAsserts { sc with symbols := readSymbols sc } as.toArray [] (tag := "pre-asserts")

/-- The CPC proof of the preprocessing `p` of the assertions `as`, printed in
parentheses as cvc5's `get-proof` prints a proof. -/
def ppProof (sc : Script) (as : List Node) (p : Preprocess.Pipeline (Preprocess.inputNode as)) :
    Except String String := do
  let steps ← Profile.time "proof" (fun _ => "emit") fun _ =>
    Proof.emitProof p (X := Preprocess.preprocessExt)
  if steps.isEmpty then throw "preprocessing did not change the assertions"
  let text := Profile.time "proof" (fun _ => "print") fun _ =>
    Proof.renderShared sc.names sc.decls steps (Preprocess.inputNode as) p.1
  return "(\n" ++ text ++ ")\n"

/-- The result of `--post-asserts`: the output, and the proof if requested. -/
structure PPResult where
  output : Except String String
  proof : Option (Except String String) := none

/-- Preprocess the assertions of `sc` and print the result as cvc5's
`-o post-asserts` does, with the user's options `u` and the defaults of the
script's logic (`ALL` if it has none). With `withProof`, include the CPC
proof. The output is computed from the pipeline alone (`postAssertsFull_output`). -/
def postAssertsFull (sc : Script) (u : Preprocess.UserOptions := {}) (withProof : Bool := false) :
    PPResult :=
  match sc.checkQueries *> ppInput sc u with
  | .error e => { output := .error e }
  | .ok (opts, as) =>
    if as.isEmpty then { output := .ok (printPostAsserts sc #[] []) }
    else
      let p := Preprocess.preprocessCert as opts (inputOrder sc as)
      { output := .ok (printPostAsserts sc (Preprocess.Pipeline.assertions p) (Preprocess.Pipeline.defs p))
        proof := if withProof then some (ppProof sc as p) else none }

/-- The output of `--post-asserts`. -/
def postAsserts (sc : Script) (u : Preprocess.UserOptions := {}) : Except String String :=
  (postAssertsFull sc u).output

/-- The output does not depend on whether a proof is produced. -/
theorem postAssertsFull_output (sc : Script) (u : Preprocess.UserOptions) (b₁ b₂ : Bool) :
    (postAssertsFull sc u b₁).output = (postAssertsFull sc u b₂).output := by
  unfold postAssertsFull
  split <;> (try split) <;> rfl

end Telos.Frontend
