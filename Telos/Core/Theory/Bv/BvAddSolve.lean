import Telos.Core.Node.ToEo
import Cpc.Logos
import Telos.Core.Node.CheckedType

/-! Isolating a summand of a bit-vector equality. -/

open Eo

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

/-- CPC compares the two differences after multiplication by odd coefficients. -/
def polyEqCmds (w : Nat) (c : Int) (l r a b : Node) : CCmdList :=
  let scaledDiff (c : Int) (x y : Node) := mkNode .BITVECTOR_MULT
    #[.const (.bitVector w (c % (2 ^ w : Nat))), mkNode .BITVECTOR_SUB #[x, y]]
  .cons (.step .bv_poly_norm (.cons (eqFormula (scaledDiff 1 l r) (scaledDiff c a b)) .nil) .nil)
    (.cons (.step .bv_poly_norm_eq (.cons (eqFormula (eqNode l r) (eqNode a b)) .nil)
      (.cons 0 .nil)) .nil)

def cmds (w : Nat) (before : List Node) (x : Node) (after : List Node) (r : Node) : CCmdList :=
  polyEqCmds w 1 (sum w (before ++ x :: after)) r x (difference w before after r)

end Telos.BvAddSolve
