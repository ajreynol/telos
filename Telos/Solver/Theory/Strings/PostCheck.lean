import Telos.Solver.Theory.Strings.RegExpSolver

/-!
# The full-effort check of the theory of strings

A port of the full-effort check of cvc5's `TheoryStrings` (`postCheck`, with its
`Strategy`), for word equations with lengths (Stage 9, stage 1 of
`docs/theory-engine-plan.md`): the steps of the strategy, in cvc5's order, until
one has something to process (`runStrategy`), and the processing of the
pending inferences in the theory engine's monad (`doPending`), facts, then
lemmas.

The solvers are a chain of modules, each importing the one before it, as
cvc5's classes (`docs/cvc5-map.md`): `InferenceManager` (with the helpers and
the skolem cache), `BaseSolver`, `CoreSolver`, `ExtfSolver` (with
`CodePointSolver`), `RegExpSolver`, and this module.

The cardinality of the alphabet is not checked (it only matters for more than
196608 classes of one length).

cvc5 compares node ids in places (`std::map`s of nodes, the oldest variable of
a class): telos uses its approximation of them (`NodeOrder`). The arithmetic
entailment of `stringCheckEntailLen` is approximated by the rewriter. These
only decide which inference is made, as do the orders of iteration.
-/

namespace Telos.Solver.Strings

open Uf.EE

/-- `runStrategy` at full effort: the steps, until one has something to process.
-/
def runStrategy : EEM Unit := do
  let steps : List (EEM Unit) := [checkInit, checkConstantEquivalenceClasses, checkExtfEval 0,
    checkCycles, checkFlatForms, checkExtfReductions 1, checkNormalFormsEqProp, checkNormalFormsEq, checkExtfEval 1,
    checkNormalFormsDeq, checkCodes, checkLengthsEqc, checkExtfReductions 2, checkMemberships]
  for s in steps do
    s
    if ← hasProcessed then return

/-! ## Processing the pending inferences, in the theory engine's monad -/

section
variable {m : Type → Type} [Monad m] (ops : Ops m)

/-- `assertInternalFact`: the terms of an equality registered, then the fact
asserted to the engine with the conjunction of its premises as its reason,
unless it holds, and the pending conflict (`notifyFact`). -/
def assertInternalFact (ii : Inference) : m Unit := do
  let exp := ii.exp.foldl (fun a p => flattenAnd p a) #[]
  let lit := ii.conc
  let (atom, pol) := match lit with
    | .app (.kind .NOT) #[a] => (a, false)
    | _ => (lit, true)
  let expn := mkAndN exp
  ops.run (note (.fact stringsTheory ii.id lit expn))
  if let .app (.kind .EQUAL) #[a, b] := atom then
    registerTerm ops a
    registerTerm ops b
  ops.run do
    if let .app (.kind .EQUAL) #[a, b] := atom then
      if !pol && isStringLike a then
        modifyStrings fun s => { s with disequalities := s.disequalities.push (Node.eqNode a b) }
    modifyStrings fun s => { s with sentFacts := s.sentFacts + 1 }
    let id := ii.id
    let P := (match expn with
      | .app (.kind .AND) ps => ps
      | e => #[e]).filter (· != Node.mkTrue)
    if InferProofCons.provable id P then
      modifyStrings fun s =>
        let F : Key := ⟨Node.mkNode .IMPLIES #[InferProofCons.premiseFormula P, lit]⟩
        let old := s.factProofs.getD F []
        let new := old ++ [(id, P, lit)]
        if old.any (·.1 == id) then s else { s with factProofs := s.factProofs.insert F new }
    let holds ← match atom with
      | .app (.kind .EQUAL) #[a, b] =>
        if !(← hasTerm a) || !(← hasTerm b) then pure false
        else if pol then areEqual a b else areDisequal a b false
      | _ => do
        if !(← hasTerm atom) then pure false
        else areEqual atom (Node.mkBool pol)
    if !holds then
      -- (the fact with the premises of the edge it makes: one derived again
      -- later, with other premises, adds no edge)
      modifyStrings fun s => { s with facts := addFact s.facts lit ii.id expn }
      match atom with
      | .app (.kind .EQUAL) _ => let _ ← assertEquality atom pol expn
      | _ => let _ ← assertPredicate atom pol expn
    processPendingConflict

/-- `doPendingFacts`. -/
def doPendingFacts : m Unit := do
  let mut i := 0
  repeat
    let s ← ops.run st
    if (← ops.run inConflict) || i >= s.pendingFacts.size then break
    assertInternalFact ops s.pendingFacts[i]!
    i := i + 1
  ops.run (modifyStrings fun s => { s with pendingFacts := #[] })

/-- `processLemma` and `trustedLemma`: the premises explained (but those of
`noExplain`), the skolems registered, the phases pending, then the lemma
sent. -/
def processLemma (ii : Inference) : m Unit := do
  if let some (a, b) := ii.nfPair then ops.run (addNormalFormPair a b)
  let exp := ii.exp.foldl (fun a p => flattenAnd p a) #[]
  let noExplain := ii.noExplain.foldl (fun a p => flattenAnd p a) #[]
  let assumps ← ops.run (explainPremises exp noExplain)
  let lem :=
    if assumps.isEmpty then ii.conc
    else if ii.conc == Node.mkFalse then negLit (mkAndN assumps)
    else Node.mkNode .IMPLIES #[mkAndN assumps, ii.conc]
  for (k, s) in ii.skolems do registerTermAtomic ops k s
  for (p, b) in ii.phases do
    let p ← ops.run (rw p)
    ops.run (modifyStrings fun s => { s with pendingPhases := s.pendingPhases.push (p, b) })
  -- `ExtfSolver::processSideEffect`: the term reduced
  if ii.id == "STRINGS_REDUCTION" then
    if let .app (.kind .AND) cs := ii.conc then
      if let some (.app (.kind .EQUAL) #[n, _]) := cs.back? then
        -- (under its polarity)
        let neg ← ops.run (do return (← hasTerm n) && n.typeHint == some .boolean && (← rep n) == Node.mkFalse)
        let key := if neg then Node.notNode n else n
        ops.run (modifyStrings fun s => { s with reduced := s.reduced.insert ⟨key⟩ })
  if !exp.isEmpty then
    ops.run (modifyStrings fun s => { s with lemmaPremises := s.lemmaPremises.insert ⟨lem⟩ exp })
  let _ ← ops.run (trustedLemma lem ii.id)

/-- `doPendingLemmas`. -/
def doPendingLemmas : m Unit := do
  let mut i := 0
  repeat
    let s ← ops.run st
    if i >= s.pendingLemmas.size then break
    processLemma ops s.pendingLemmas[i]!
    i := i + 1
  ops.run (modifyStrings fun s => { s with pendingLemmas := #[] })

/-- `doPendingPhaseRequirements`: in node order (a `std::map`). -/
def doPendingPhases : m Unit := do
  let ps ← ops.run do
    let ps := (← st).pendingPhases
    modifyStrings fun s => { s with pendingPhases := #[] }
    let mut out : Array (Node × Bool) := #[]
    for p in ps do
      out := match out.findIdx? (·.1 == p.1) with
        | some i => out.set! i p
        | none => out.push p
    let keys ← sortNodes (out.map (·.1))
    return keys.filterMap fun k => out.find? (·.1 == k)
  for (p, b) in ps do ops.phase p b

/-- `doPending`. -/
def doPending : m Unit := do
  doPendingFacts ops
  if ← ops.run inConflict then
    ops.run (modifyStrings fun s => { s with pendingLemmas := #[], pendingPhases := #[] })
    return
  doPendingLemmas ops
  doPendingPhases ops

/-- `TheoryStrings::postCheck`: the pending facts, then, at full effort, the
strategy, repeated while it had something pending and sent no lemma.
`relevant` is the relevant term set; `needCheck` the theory engine's
`Valuation::needCheck`. -/
def postCheck (full : Bool) (relevant : Std.HashSet Key) (needCheck : m Bool) : m Unit := do
  doPendingFacts ops
  if !full || (← ops.run inConflict) || (← needCheck) then return
  ops.run (modifyStrings fun s => { s with incomplete := false, negMemUnchecked := false, chk := { relevant } })
  repeat
    ops.run (modifyStrings fun s => { s with sentFacts := 0, sentLemmas := 0 })
    ops.run runStrategy
    let hadPending ← ops.run hasPending
    doPending ops
    let sentLemma := (← ops.run st).sentLemmas > 0
    if (← ops.run inConflict) || sentLemma || !hadPending then break

/-- `postCheck` at last call: the reductions that the model asks for. `holds`
is the value of an atom on the model's values of its arguments. -/
def lastCall (relevant : Std.HashSet Key) (holds : Node → Option Bool) : m Unit := do
  ops.run (modifyStrings fun s => { s with negMemUnchecked := false, chk := { s.chk with relevant } })
  ops.run (modifyStrings fun s => { s with sentFacts := 0, sentLemmas := 0 })
  ops.run (checkNegContains holds)
  if !(← ops.run hasProcessed) then ops.run (checkNegUnfold holds)
  doPending ops

end

end Telos.Solver.Strings
