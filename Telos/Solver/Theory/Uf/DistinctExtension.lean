import Telos.Solver.Theory.Uf.EqualityEngine

/-!
# UF's `distinct` extension

A port of cvc5's `DistinctExtension` (`src/theory/uf/distinct_extension.cpp`),
which handles `distinct` lazily: the rewriter blasts only those of at most 10
children into disequalities, and static rewriting blasts the others only when UF
is not enabled (`Telos/Preprocess/Passes/StaticRewrite.lean`). The others reach
UF as atoms. The equality engine has a `distinct` as a term of its own (no
congruence goes below it), and asserts it as a predicate. Then:

- **asserted:** its members become terms of the engine (so that the model has
  values for them). If two of them are already equal, it is a conflict
  (`UF_DISTINCT_DEQ`). Otherwise the class of each member watches it, with that
  member (`assertDistinct`).
- **merges:** when two classes that watch one `distinct` merge, the conflict
  `UF_DISTINCT_DEQ` is left pending, and reported at the next check, once the
  engine has finished merging (`onMerge`, `checkPending`). Otherwise the kept
  class takes the other's entries. UF gets merges from cvc5's central equality
  engine only with finite model finding (`TheoryUF::needsEqualityEngine`), so
  the engine calls `onNote` only then (`eeCtx`); otherwise such a conflict is
  found by the model at last call.
- **last call** (`Telos/Solver/Theory/TheoryEngine.lean`, `distinctLastCall`):
  a negated `distinct` whose members are in distinct classes is reduced,
  `(=> B (distinct …))` for `B` its blasted form (`UF_NOT_DISTINCT_ELIM`); then
  an asserted `distinct` two of whose members have one value in the model gives
  the lemma `(not (and (= a b) (distinct …)))` (`UF_DISTINCT_DEQ_MODEL`): the
  engine need not know that they are equal, since `distinct` gives no care
  pairs to theory combination.

The conflicts and the model lemmas are certified by congruence below the
`distinct` and the step `distinctDup` (`Uf.EE.conflictOfDistinct`,
`Uf.EE.distinctModelCert`, `Telos/Solver/Theory/EqBuild.lean`), the reduction by
`distinctElim` (`Uf.EE.notDistinctElimProof`).

As in cvc5, a merge does not update the count of valid entries of the kept
class (`d_ndistinct[t1]`): the entries it takes from the other class count only
until a later merge or backtrack truncates them, and a class that had none
gets entries but no count, so that a later merge ignores them. A conflict
missed that way is found at last call, by the model. Both this and the merges
of central mode are written up for cvc5 (`cvc5-distinct-merges.md`); telos
keeps cvc5's behavior, so that the events match.
-/

namespace Telos.Solver.Uf.Distinct

open EE

/-- The representative of a term of the engine (`TheoryState::getRepresentative`). -/
def rep (ee : EqualityEngine) (t : Node) : Node :=
  match ee.nodeIds.get? ⟨t⟩ with
  | some i => ee.nodes[find ee i]!
  | none => t

/-- Report the conflict `UF_DISTINCT_DEQ` of the members `a` and `b`, which are
equal, of the asserted `d` (`TheoryInferenceManager::conflictExp`): the
explanation of `(= a b)`, then that of `d`, without duplicates. -/
def conflict (a b d : Node) : EEM Unit := do
  let e₁ ← explainLit (Node.eqNode a b)
  let e₂ ← explainLit d
  let exp := e₂.foldl (fun acc l => if acc.contains l then acc else acc.push l) e₁
  modifyDistinct fun s => { s with conflict := some ⟨a, b, d⟩ }
  note (.conflict .THEORY_UF "UF_DISTINCT_DEQ" (mkAnd exp))

/-- `DistinctExtension::assertDistinct`, after the engine asserted the atom: its
members are added to the engine; an asserted `distinct` with two members equal
is a conflict, else the class of each member watches it; a negated one is
remembered. -/
def assertDistinct (atom : Node) (pol : Bool) (fact : Node) : EEM Unit := do
  let .app (.kind .DISTINCT) cs := atom | return
  for c in cs do addTerm c
  if !pol then
    modifyDistinct fun s => { s with neg := s.neg.push fact }
    return
  modifyDistinct fun s => { s with pos := s.pos.push fact }
  let ee ← get
  -- the first member of each class, by representative
  let mut reps : Std.HashMap Key Node := {}
  let mut order : Array (Node × Node) := #[]
  for c in cs do
    let r := rep ee c
    match reps.get? ⟨r⟩ with
    | some m =>
      conflict m c fact
      return
    | none =>
      reps := reps.insert ⟨r⟩ c
      order := order.push (r, c)
  for (r, m) in order do
    modifyDistinct fun s =>
      let n := s.count.getD ⟨r⟩ 0
      let (es, s) := s.takeWatch r
      -- (the entries past the count are from another context)
      let s := s.setWatch r ((es.shrink n).push (fact, m))
      s.setCount r (n + 1)

/-- `DistinctExtension::eqNotifyMerge`: the class of `t₂` merged into that of
`t₁`. A `distinct` both watch is a conflict, left pending; otherwise `t₁` takes
the entries of `t₂`. As in cvc5, the count of `t₁` stays as it was. -/
def onMerge (t₁ t₂ : Node) (s : State) : State := Id.run do
  let some n₂ := s.count.get? ⟨t₂⟩ | return s
  let d₂ := (s.watch.getD ⟨t₂⟩ #[]).extract 0 n₂
  let (d₁, s) := s.takeWatch t₁
  match s.count.get? ⟨t₁⟩ with
  | some n₁ =>
    let d₁ := d₁.shrink n₁
    for h : i in [0:d₁.size] do
      let (d, m₁) := d₁[i]
      if let some (_, m₂) := d₂.find? (·.1 == d) then
        return { s.setWatch t₁ d₁ with pending := some ⟨m₁, m₂, d⟩ }
    return s.setWatch t₁ (d₁ ++ d₂)
  | none => return s.setWatch t₁ d₂

/-- The extension's handling of the engine's notifications. -/
def onNote (n : Note) (ee : EqualityEngine) : EqualityEngine :=
  match n with
  | .merge t₁ t₂ =>
    if ee.distinct.count.isEmpty then ee else
    let d := ee.distinct
    let ee := { ee with distinct := {} }
    { ee with distinct := onMerge t₁ t₂ d }
  | _ => ee

/-- `DistinctExtension::check`, at any effort: the pending conflict, if any, is
reported. -/
def checkPending : EEM Unit := do
  if let some cf := (← get).distinct.pending then conflict cf.a cf.b cf.distinct

/-- Two of the members are in one class. -/
def membersEqual (ee : EqualityEngine) (cs : Array Node) : Bool := Id.run do
  let mut reps : Std.HashSet Key := {}
  for c in cs do
    let r := rep ee c
    if reps.contains ⟨r⟩ then return true
    reps := reps.insert ⟨r⟩
  return false

end Telos.Solver.Uf.Distinct
