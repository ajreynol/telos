import Telos.Core.Node.CheckedType

/-! Isolating a summand of a bit-vector equality. -/

namespace Telos.BvAddSolve

open Node

/-- A permutation of the operands of a modular sum or product. -/
def permutationOk (n m : Node) : Bool :=
  match n, m, n.checkedWidth with
  | .app (.kind k) cs, .app (.kind l) ds, some w =>
    (k == .BITVECTOR_ADD || k == .BITVECTOR_MULT) && k == l && 0 < w &&
      2 ≤ cs.size && m.checkedWidth == some w && allCheckedAs (.bitVector w) cs.toList &&
      decide (cs.toList.Perm ds.toList)
  | _, _, _ => false

def sum (w : Nat) : List Node → Node
  | [] => .const (.bitVector w 0)
  | [a] => a
  | as => mkNode .BITVECTOR_ADD as.toArray

def lhs (w : Nat) (before : List Node) (x : Node) (after : List Node) (r : Node) : Node :=
  eqNode (sum w (before ++ x :: after)) r

def difference (w : Nat) (before after : List Node) (r : Node) : Node :=
  mkNode .BITVECTOR_SUB #[r, sum w (before ++ after)]

def rhs (w : Nat) (before : List Node) (x : Node) (after : List Node) (r : Node) : Node :=
  eqNode x (difference w before after r)

def Ok (w : Nat) (before : List Node) (x : Node) (after : List Node) (r n m : Node) : Prop :=
  n = lhs w before x after r ∧ m = rhs w before x after r ∧ 0 < w ∧
    allCheckedAs (.bitVector w) (x :: r :: before ++ after) = true ∧
    n.checkedBool = true ∧ m.checkedBool = true

instance (w : Nat) (before : List Node) (x : Node) (after : List Node) (r n m : Node) :
    Decidable (Ok w before x after r n m) := by
  unfold Ok
  infer_instance

end Telos.BvAddSolve
