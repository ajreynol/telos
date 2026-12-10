import Telos.Core.Node.NodeEq

/-!
# `distinct` blasted into disequalities

cvc5's `blastDistinct`: `(distinct x₁ … xₙ)` as the conjunction of the
disequalities `(not (= xᵢ xⱼ))` for `i < j`, in cvc5's order, or the disequality
itself for two children. CPC's `distinct_elim` gives the same conjunction.

`SemProc.distinctElim` (`Telos/Core/Step/Semantic.lean`) takes the step without
Logos's checker, whose side condition is quadratic in the children and slow on
the `distinct` of hundreds of symbols that Verus asserts (its fuel constants):
`verification/TelosProofs/Core/Theory/Builtin/DistinctElim.lean` proves the step an
equivalence once, from Logos's translation of `distinct`
(`__eo_to_smt_distinct`), which is the same disequalities nested.
-/

namespace Telos

open Node

/-- The disequalities `(not (= xᵢ xⱼ))` for `i < j`, in cvc5's order. -/
def pairwiseDiseqs : List Node → List Node
  | [] => []
  | x :: xs => xs.map (fun y => notNode (eqNode x y)) ++ pairwiseDiseqs xs

/-- The conjunction of `ds`, or `d` itself for `[d]`. -/
def conjOf : List Node → Node
  | [d] => d
  | ds => mkNode .AND ds.toArray

/-- cvc5's `blastDistinct`: `(distinct x₁ … xₙ)` as a conjunction of
disequalities, or the disequality itself for two children. -/
def blastDistinct (cs : Array Node) : Node :=
  conjOf (pairwiseDiseqs cs.toList)

/-- The side condition of `SemProc.distinctElim`: `n` is a `distinct` of at
least two children, and `m` is it blasted. -/
def DistinctElimOk (n m : Node) : Prop :=
  match n with
  | .app (.kind .DISTINCT) cs => 2 ≤ cs.size ∧ m = blastDistinct cs
  | _ => False

instance (n m : Node) : Decidable (DistinctElimOk n m) := by
  unfold DistinctElimOk; split <;> infer_instance

end Telos
