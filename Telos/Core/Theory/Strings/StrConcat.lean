import Telos.Core.Theory.Strings.LenConcat

/-! Conversion and lexicographic comparison of string concatenations.
The list arguments stay on nodes until the rule is printed. -/

namespace Telos

inductive StrConcat where
  /-- A nonempty component that fails conversion makes the whole conversion fail. -/
  | toInt (before : List Node) (piece : Node) (after : List Node)
  /-- Discard the tail of one operand after comparing equal-length, distinct prefixes. -/
  | base (left : Bool) (a b : Node) (rest : List Node)
  /-- Compare the first differing pieces after a common prefix. -/
  | compare (value : Bool) (pre : List Node) (a b : Node) (xs ys : List Node)

namespace StrConcat

open Node LenConcat

def cat (xs : List Node) := mkNode .STRING_CONCAT xs.toArray

def stoi (s : Node) := mkNode .STRING_STOI #[s]

def leq (x y : Node) := mkNode .STRING_LEQ #[x, y]

def negOne : Node := .const (.integer (-1))

def lhs : StrConcat → Node
  | .toInt xs s ys => stoi (cat (xs ++ s :: ys))
  | .base left a b xs => if left then leq (cat (a :: xs)) b else leq a (cat (b :: xs))
  | .compare _ pre a b xs ys => leq (cat (pre ++ a :: xs)) (cat (pre ++ b :: ys))

def rhs : StrConcat → Node
  | .toInt .. => negOne
  | .base _ a b _ => leq a b
  | .compare v .. => .const (.boolean v)

/-- The true comparison needs disequality too. Equal pieces would leave the tails decisive. -/
def premises : StrConcat → List (Node × Node)
  | .toInt _ s _ => [(stoi s, negOne), (eqNode (lenNode s) (.const (.integer 0)), mkFalse)]
  | .base _ a b _ => [(lenNode a, lenNode b), (eqNode a b, mkFalse)]
  | .compare true _ a b .. => [(lenNode a, lenNode b), (eqNode a b, mkFalse), (leq a b, mkTrue)]
  | .compare false _ a b .. => [(lenNode a, lenNode b), (leq a b, mkFalse)]

def Strings (xs : List Node) : Prop := ∀ x ∈ xs, x.smtTypeF = .Seq .Char

instance (xs : List Node) : Decidable (Strings xs) := by unfold Strings; infer_instance

def Shape : StrConcat → Prop
  | .toInt xs s ys => 2 ≤ (xs ++ s :: ys).length ∧ Strings (xs ++ s :: ys)
  | .base _ a b xs => xs ≠ [] ∧ Strings (a :: b :: xs)
  | .compare _ pre a b xs ys =>
    2 ≤ (pre ++ a :: xs).length ∧ 2 ≤ (pre ++ b :: ys).length ∧ Strings (a :: b :: (pre ++ xs ++ ys))

instance (c : StrConcat) : Decidable c.Shape := by cases c <;> unfold Shape <;> infer_instance

def Ok (c : StrConcat) : Prop :=
  c.Shape ∧ (eqNode c.lhs c.rhs).smtTypeF = .Bool ∧ ∀ p ∈ c.premises, p.1.WellTyped

instance (c : StrConcat) : Decidable c.Ok := by unfold Ok; infer_instance

end StrConcat
end Telos
