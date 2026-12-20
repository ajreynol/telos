import Telos.Core.Node.CheckedType

/-! RARE rewrites at one position in a sum or product. The prefix and
suffix remain lists of nodes until the proof is printed. -/

namespace Telos

inductive NumericList where
  | modOverMod (mul : Bool) (d : Node) (xs : List Node) (a : Node) (ys : List Node)
  | ultAddOne (x : Node) (xs ys : List Node) (w : Nat)

namespace NumericList

open Node

def arithKind (mul : Bool) := if mul then Kind.MULT else Kind.ADD

def modTotal (a d : Node) := mkNode .INTS_MODULUS_TOTAL #[a, d]

def one (w : Nat) : Node := .const (.bitVector w 1)

def ofInt (w : Nat) (v : Int) := mkIndexedNode .INT_TO_BITVECTOR #[w] #[.const (.integer v)]

def ult (a b : Node) := mkNode .BITVECTOR_ULT #[a, b]

/-- Removing the one can leave a single summand. -/
def sum : List Node → Node
  | [a] => a
  | xs => mkNode .BITVECTOR_ADD xs.toArray

def lhs : NumericList → Node
  | .modOverMod mul d xs a ys =>
    modTotal (mkNode (arithKind mul) (xs ++ modTotal a d :: ys).toArray) d
  | .ultAddOne x xs ys w => ult x (mkNode .BITVECTOR_ADD (xs ++ one w :: ys).toArray)

def rhs : NumericList → Node
  | .modOverMod mul d xs a ys =>
    modTotal (mkNode (arithKind mul) (xs ++ a :: ys).toArray) d
  | .ultAddOne x xs ys w =>
    let y := sum (xs ++ ys)
    let ones := mkNode .BITVECTOR_NOT #[ofInt w 0]
    andNode (notNode (eqNode y ones)) (notNode (ult y x))

def premises : NumericList → List (Node × Node)
  | .modOverMod _ d .. => [(eqNode d (.const (.integer 0)), mkFalse)]
  | .ultAddOne x _ _ w =>
    [(one w, ofInt w 1), (.const (.integer w), mkNode .BITVECTOR_SIZE #[x])]

def Shape : NumericList → Prop
  | .modOverMod _ d xs a ys =>
    1 ≤ (xs ++ ys).length ∧ allCheckedAs .integer (d :: a :: (xs ++ ys)) = true
  | .ultAddOne x xs ys w =>
    1 ≤ (xs ++ ys).length ∧ allCheckedAs (.bitVector w) (x :: one w :: (xs ++ ys)) = true

instance (c : NumericList) : Decidable c.Shape := by cases c <;> unfold Shape <;> infer_instance

def Ok (c : NumericList) : Prop :=
  c.Shape ∧ (eqNode c.lhs c.rhs).checkedBool = true ∧ allChecked (c.premises.map Prod.fst) = true

instance (c : NumericList) : Decidable c.Ok := by unfold Ok; infer_instance

end NumericList
end Telos
