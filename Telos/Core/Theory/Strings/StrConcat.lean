import Telos.Core.Theory.Strings.ListRewrite

/-! Conversion, comparison and search on string and sequence concatenations.
The list arguments stay on nodes until the rule is printed. -/

namespace Telos

inductive StrConcat where
  /-- A nonempty component that fails conversion makes the whole conversion fail. -/
  | toInt (before : List Node) (piece : Node) (after : List Node)
  /-- Discard the tail of one operand after comparing equal-length, distinct prefixes. -/
  | base (left : Bool) (a b : Node) (rest : List Node)
  /-- Compare the first differing pieces after a common prefix. -/
  | compare (value : Bool) (pre : List Node) (a b : Node) (xs ys : List Node)
  /-- Split containment or skip one character when searching. -/
  | split (a b : Node) (xs : List Node) (s : Node)
  | strip (a b : Node) (xs : List Node) (s : Node)
  /-- A match in the first component makes the remaining components irrelevant. -/
  | indexFirst (a : Node) (xs : List Node) (s i : Node)
  | replaceFirst (a : Node) (xs : List Node) (s r pre post : Node)
  | replacePrefix (a b : Node) (xs : List Node) (r : Node)

namespace StrConcat

open Node LenConcat

def cat (xs : List Node) := mkNode .STRING_CONCAT xs.toArray

def stoi (s : Node) := mkNode .STRING_STOI #[s]

def leq (x y : Node) := mkNode .STRING_LEQ #[x, y]

def negOne : Node := .const (.integer (-1))

def zero : Node := .const (.integer 0)

def one : Node := .const (.integer 1)

def contains (x y : Node) := mkNode .STRING_CONTAINS #[x, y]

def indexOf (x y i : Node) := mkNode .STRING_INDEXOF #[x, y, i]

def replace (x y r : Node) := mkNode .STRING_REPLACE #[x, y, r]

def substr (x i n : Node) := mkNode .STRING_SUBSTR #[x, i, n]

def add (x y : Node) := mkNode .ADD #[x, y]

def beforeMatch (a s : Node) := substr a zero (indexOf a s zero)

def afterMatch (a s : Node) := substr a (add (indexOf a s zero) (lenNode s)) (lenNode a)

def lhs : StrConcat → Node
  | .toInt xs s ys => stoi (cat (xs ++ s :: ys))
  | .base left a b xs => if left then leq (cat (a :: xs)) b else leq a (cat (b :: xs))
  | .compare _ pre a b xs ys => leq (cat (pre ++ a :: xs)) (cat (pre ++ b :: ys))
  | .split a b xs s => contains (cat (a :: b :: xs)) s
  | .strip a b xs s => indexOf (cat (a :: b :: xs)) s zero
  | .indexFirst a xs s i => indexOf (cat (a :: xs)) s i
  | .replaceFirst a xs s r .. => replace (cat (a :: xs)) s r
  | .replacePrefix a b xs r => replace (cat (a :: b :: xs)) a r

def rhs : StrConcat → Node
  | .toInt .. => negOne
  | .base _ a b _ => leq a b
  | .compare v .. => .const (.boolean v)
  | .split a b xs s => orNode (eqNode a s) (contains (concatOf b xs) s)
  | .strip _ b xs s => add one (indexOf (concatOf b xs) s zero)
  | .indexFirst a _ s i => indexOf a s i
  | .replaceFirst _ xs _ r pre post => cat (pre :: r :: post :: xs)
  | .replacePrefix _ b xs r => cat (r :: b :: xs)

/-- The true comparison needs disequality too. Equal pieces would leave the tails decisive. -/
def premises : StrConcat → List (Node × Node)
  | .toInt _ s _ => [(stoi s, negOne), (eqNode (lenNode s) (.const (.integer 0)), mkFalse)]
  | .base _ a b _ => [(lenNode a, lenNode b), (eqNode a b, mkFalse)]
  | .compare true _ a b .. => [(lenNode a, lenNode b), (eqNode a b, mkFalse), (leq a b, mkTrue)]
  | .compare false _ a b .. => [(lenNode a, lenNode b), (leq a b, mkFalse)]
  | .split a _ _ s => [(lenNode a, one), (mkNode .LEQ #[lenNode s, one], mkTrue)]
  | .strip a b xs s =>
    let x := cat (a :: b :: xs)
    [(lenNode a, one), (mkNode .STRING_PREFIX #[s, x], mkFalse), (contains x s, mkTrue)]
  | .indexFirst a _ s i =>
    [(mkNode .GT #[lenNode s, zero], mkTrue), (contains (substr a i (lenNode a)) s, mkTrue)]
  | .replaceFirst a _ s _ pre post =>
    [(mkNode .GEQ #[indexOf a s zero, zero], mkTrue), (pre, beforeMatch a s), (post, afterMatch a s)]
  | .replacePrefix .. => []

def Strings (xs : List Node) : Prop := ∀ x ∈ xs, x.smtTypeF = .Seq .Char

instance (xs : List Node) : Decidable (Strings xs) := by unfold Strings; infer_instance

def Shape : StrConcat → Prop
  | .toInt xs s ys => 2 ≤ (xs ++ s :: ys).length ∧ Strings (xs ++ s :: ys)
  | .base _ a b xs => xs ≠ [] ∧ Strings (a :: b :: xs)
  | .compare _ pre a b xs ys =>
    2 ≤ (pre ++ a :: xs).length ∧ 2 ≤ (pre ++ b :: ys).length ∧ Strings (a :: b :: (pre ++ xs ++ ys))
  | .split a b xs s | .strip a b xs s | .replacePrefix a b xs s => checkTyped a b (s :: xs)
  | .indexFirst a xs s i => xs ≠ [] ∧ checkTyped a s xs ∧ i.smtTypeF = .Int
  | .replaceFirst a xs s r pre post => xs ≠ [] ∧ checkTyped a s (r :: pre :: post :: xs)

instance (c : StrConcat) : Decidable c.Shape := by cases c <;> unfold Shape <;> infer_instance

def Ok (c : StrConcat) : Prop :=
  c.Shape ∧ (eqNode c.lhs c.rhs).smtTypeF = .Bool ∧ ∀ p ∈ c.premises, p.1.WellTyped

instance (c : StrConcat) : Decidable c.Ok := by unfold Ok; infer_instance

end StrConcat
end Telos
