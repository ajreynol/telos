import Telos.Solver.Theory.Uf.EqualityEngine

/-!
# UF cardinality bounds

The SAT atom for a sort's upper bound denotes a pigeonhole formula. This
lets the SAT proof refer to its quantified meaning even though the atom is
handled by UF's cardinality search.

This is a small part of cvc5's `CardinalityExtension`
(`src/theory/uf/cardinality_extension.cpp`). It has the bound literals, tried
in increasing order (`STRAT_UF_CARD`, `ufCardDecision` in `Prop/PropEngine.lean`).
When a sort has more representatives than its bound, it adds the pigeonhole
lemma for the first `k + 1` of them (`ufCardCheck` in `CombinationEngine.lean`).
Not ported: regions and their cliques of disequal terms, cardinality
conflicts, splits, combined cardinality, symmetry breaking and negative
cardinality. So the search, and its events, differ from cvc5's under
`--finite-model-find`. The meaning of the atoms in proofs is telos's own, and
`sat` is certified independently of the search (`Quantifiers/FiniteModel.lean`).
-/

namespace Telos.Solver.Uf.Cardinality

structure Bound where
  sort : Nat
  size : Nat
  guard : Node
  deriving Inhabited

def equalities (terms : Array Node) : Array Node := Id.run do
  let mut eqs := #[]
  for i in [0:terms.size] do
    for j in [0:i] do
      eqs := eqs.push (Node.eqNode terms[j]! terms[i]!)
  return eqs

def disjunction (eqs : Array Node) : Node :=
  if eqs.size == 1 then eqs[0]! else Node.mkNode .OR eqs

/-- Every tuple of `size + 1` elements has two equal entries. -/
def guard (sort size : Nat) : Node :=
  let vars := (Array.range (size + 1)).map fun i =>
    Node.mkBoundVar s!"@uf_card.{i}" (.sort sort)
  Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST vars, disjunction (equalities vars)]

/-- Gather only the sort representatives needed for the active bounds. -/
def representatives (ee : EE.EqualityEngine) (bounds : Array Bound) :
    Std.HashMap Nat (Array Node) := Id.run do
  let limits := bounds.foldl (fun (m : Std.HashMap Nat Nat) b => m.insert b.sort (b.size + 1)) {}
  let mut reps : Std.HashMap Nat (Array Node) := {}
  for i in [:ee.nodes.size] do
    if ee.isInternal[i]! || EE.find ee i != i then continue
    let t := ee.nodes[i]!
    let some (.sort s) := t.typeHint | continue
    let some limit := limits.get? s | continue
    let ts := reps.getD s #[]
    if ts.size < limit then
      reps := reps.insert s (ts.push t)
  return reps

end Telos.Solver.Uf.Cardinality
