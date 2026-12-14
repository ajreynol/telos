import Telos.Core.Node.Key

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

`SemProc.distinctDup i j` takes CPC's `distinct-false` likewise: `(distinct x₁ …
xₙ)` is `false` when `xᵢ` and `xⱼ` are the same node. Its side condition is
decided in constant time from the two positions (`findDup` finds them, by a hash
map of the children), where the CPC rule's (`eo::list_setof`) is quadratic in
the children: the UF solver's `distinct` conflicts take this step on a
`distinct` of thousands of terms.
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

/-- The side condition of `SemProc.distinctDup i j`: `n` is a `distinct` whose
`i`-th and `j`-th children, `i < j`, are the same node, and `m` is `false`. -/
def DistinctDupOk (i j : Nat) (n m : Node) : Prop :=
  match n with
  | .app (.kind .DISTINCT) cs => i < j ∧ j < cs.size ∧ cs[i]? = cs[j]? ∧ m = mkFalse
  | _ => False

instance (i j : Nat) (n m : Node) : Decidable (DistinctDupOk i j n m) := by
  unfold DistinctDupOk; split <;> infer_instance

/-- The positions `i < j` of the first child that repeats an earlier one, if
any, by a hash map of the children. -/
def findDup (cs : Array Node) : Option (Nat × Nat) := Id.run do
  let mut seen : Std.HashMap Key Nat := {}
  for h : j in [0:cs.size] do
    match seen.get? ⟨cs[j]⟩ with
    | some i => return some (i, j)
    | none => seen := seen.insert ⟨cs[j]⟩ j
  return none

end Telos
