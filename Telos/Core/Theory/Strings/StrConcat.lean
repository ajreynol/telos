import Telos.Core.Theory.Strings.ListRewrite

/-! Conversion, comparison and search on string and sequence concatenations.
The list arguments stay on nodes until the rule is printed. -/

namespace Telos

inductive StrConcat where
  /-- Cancel a shared component at the front or back of an equality. -/
  | unify (rev : Bool) (s a : Node) (xs : List Node) (b : Node) (ys : List Node)
  | unifyBase (rev : Bool) (s a : Node) (xs : List Node) (empty : Node)
  /-- Different components of equal length at the same end rule out equality. -/
  | clash (rev : Bool) (a : Node) (xs : List Node) (b : Node) (ys : List Node)
  | clash2 (rev : Bool) (a b : Node) (ys : List Node)
  /-- Distribute case conversion over the first piece and the remaining pieces. -/
  | convertCase (lower : Bool) (a b : Node) (xs : List Node)
  /-- Read a unit at the front or just after a prefix of known length. -/
  | nthFirst (x b : Node) (xs : List Node)
  | nthAfter (a : Node) (xs : List Node) (x : Node) (ys : List Node) (i : Node)
  /-- An update at zero covering exactly the first piece. -/
  | updateFirst (a : Node) (xs : List Node) (i r : Node)
  /-- Replace a prefix that spans at least two pieces. -/
  | replacePrefixConcat (a : Node) (xs ys : List Node) (r : Node)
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
  /-- One of the first two pieces of the needle is as long as the
  haystack and the other is nonempty. -/
  | indexTooLong (rev : Bool) (hay equal extra : Node) (xs : List Node) (i : Node)
  | replaceFirst (a : Node) (xs : List Node) (s r pre post : Node)
  | replacePrefix (a b : Node) (xs : List Node) (r : Node)
  /-- A component known to occur bounds the search for the first match. -/
  | indexFind (xs : List Node) (s b : Node) (ys : List Node)
  | replaceFind (xs : List Node) (s : Node) (ys : List Node) (r : Node)
  /-- When the needle has length at most one and `a` contains `u`, the final
  `u` can be left out of the search for the first match. -/
  | replaceOne (xs : List Node) (a : Node) (ys : List Node) (u s r : Node)
  /-- Strip a decimal conversion at a nondigit boundary. -/
  | stripInt (front : Bool) (i b : Node) (xs : List Node) (s : Node)

namespace StrConcat

open Node LenConcat

def cat (xs : List Node) := mkNode .STRING_CONCAT xs.toArray

def withEnd (rev : Bool) (s : Node) (xs : List Node) :=
  cat (if rev then xs ++ [s] else s :: xs)

def changeCase (lower : Bool) (s : Node) :=
  mkNode (if lower then .STRING_TO_LOWER else .STRING_TO_UPPER) #[s]

def unitOf (x : Node) := mkNode .SEQ_UNIT #[x]

def nth (s i : Node) := mkNode .SEQ_NTH #[s, i]

def update (s i r : Node) := mkNode .STRING_UPDATE #[s, i, r]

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

/-- Keep the distinguished piece alone when both surrounding lists are empty. -/
def around (xs : List Node) (a : Node) (ys : List Node) : Node :=
  match xs with
  | [] => concatOf a ys
  | _ :: _ => cat (xs ++ a :: ys)

def itos (i : Node) := mkNode .STRING_ITOS #[i]

def boundary (front : Bool) (s : Node) :=
  let i := if front then zero else mkNode .SUB #[lenNode s, one]
  mkNode .STRING_IS_DIGIT #[substr s i one]

def lhs : StrConcat → Node
  | .unify rev s a xs b ys => eqNode (withEnd rev s (a :: xs)) (withEnd rev s (b :: ys))
  | .unifyBase rev s a xs _ => eqNode s (withEnd rev s (a :: xs))
  | .clash rev a xs b ys => eqNode (withEnd rev a xs) (withEnd rev b ys)
  | .clash2 rev a b ys => eqNode a (withEnd rev b ys)
  | .convertCase lower a b xs => changeCase lower (cat (a :: b :: xs))
  | .nthFirst x b xs => nth (cat (unitOf x :: b :: xs)) zero
  | .nthAfter a xs x ys i => nth (cat (a :: (xs ++ unitOf x :: ys))) i
  | .updateFirst a xs i r => update (cat (a :: xs)) i r
  | .replacePrefixConcat a xs ys r => replace (cat (a :: (xs ++ ys))) (cat (a :: xs)) r
  | .toInt xs s ys => stoi (cat (xs ++ s :: ys))
  | .base left a b xs => if left then leq (cat (a :: xs)) b else leq a (cat (b :: xs))
  | .compare _ pre a b xs ys => leq (cat (pre ++ a :: xs)) (cat (pre ++ b :: ys))
  | .split a b xs s => contains (cat (a :: b :: xs)) s
  | .strip a b xs s => indexOf (cat (a :: b :: xs)) s zero
  | .indexFirst a xs s i => indexOf (cat (a :: xs)) s i
  | .indexTooLong rev hay equal extra xs i =>
    indexOf hay (cat (if rev then extra :: equal :: xs else equal :: extra :: xs)) i
  | .replaceFirst a xs s r .. => replace (cat (a :: xs)) s r
  | .replacePrefix a b xs r => replace (cat (a :: b :: xs)) a r
  | .indexFind xs s b ys => indexOf (cat (xs ++ s :: b :: ys)) s zero
  | .replaceFind xs s ys r => replace (cat (xs ++ s :: ys)) s r
  | .replaceOne xs a ys u s r => replace (cat (xs ++ a :: (ys ++ [u]))) s r
  | .stripInt true i b xs s => contains (cat (itos i :: b :: xs)) s
  | .stripInt false i b xs s => contains (cat (xs ++ [b, itos i])) s

def rhs : StrConcat → Node
  | .unify _ _ a xs b ys => eqNode (concatOf a xs) (concatOf b ys)
  | .unifyBase _ _ a xs empty => eqNode empty (concatOf a xs)
  | .clash .. | .clash2 .. => mkFalse
  | .convertCase lower a b xs => cat [changeCase lower a, changeCase lower (concatOf b xs)]
  | .nthFirst x .. | .nthAfter _ _ x .. => x
  | .updateFirst _ xs _ r | .replacePrefixConcat _ _ xs r => concatOf r xs
  | .toInt .. => negOne
  | .base _ a b _ => leq a b
  | .compare v .. => .const (.boolean v)
  | .split a b xs s => orNode (eqNode a s) (contains (concatOf b xs) s)
  | .strip _ b xs s => add one (indexOf (concatOf b xs) s zero)
  | .indexFirst a _ s i => indexOf a s i
  | .indexTooLong .. => negOne
  | .replaceFirst _ xs _ r pre post => cat (pre :: r :: post :: xs)
  | .replacePrefix _ b xs r => cat (r :: b :: xs)
  | .indexFind xs s .. => indexOf (around xs s []) s zero
  | .replaceFind xs s ys r => concatOf (replace (around xs s []) s r) ys
  | .replaceOne xs a ys u s r => cat [replace (around xs a ys) s r, u]
  | .stripInt true _ b xs s => contains (concatOf b xs) s
  | .stripInt false _ b xs s => contains (around xs b []) s

/-- The true comparison needs disequality too. Equal pieces would leave the tails decisive. -/
def premises : StrConcat → List (Node × Node)
  | .unify .. | .unifyBase .. | .convertCase .. | .nthFirst .. | .replacePrefixConcat .. => []
  -- CPC repeats the first piece on both sides so the prefix list may be empty.
  | .nthAfter a xs _ _ i => [(lenNode (cat (a :: a :: xs)), add (lenNode a) i)]
  | .updateFirst a _ i r => [(i, zero), (lenNode a, lenNode r)]
  | .clash _ a _ b _ | .clash2 _ a b _ => [(eqNode a b, mkFalse), (lenNode a, lenNode b)]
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
  | .indexTooLong _ hay equal extra .. =>
    [(lenNode hay, lenNode equal), (mkNode .GT #[lenNode extra, zero], mkTrue)]
  | .replaceFirst a _ s _ pre post =>
    [(mkNode .GEQ #[indexOf a s zero, zero], mkTrue), (pre, beforeMatch a s), (post, afterMatch a s)]
  | .replacePrefix .. | .indexFind .. | .replaceFind .. => []
  | .replaceOne _ a _ u s _ => [(mkNode .LEQ #[lenNode s, one], mkTrue), (contains a u, mkTrue)]
  | .stripInt front _ _ _ s => [(boundary front s, mkFalse)]

def Strings (xs : List Node) : Prop := Node.allCheckedAs .string xs

instance (xs : List Node) : Decidable (Strings xs) := by unfold Strings; infer_instance

def Shape : StrConcat → Prop
  | .unify _ s a xs b ys => LenConcat.check s a (b :: (xs ++ ys))
  | .unifyBase _ s a xs empty => LenConcat.check s a xs ∧ ConcatEq.nilFor s = some empty
  | .clash _ a xs b ys => xs ≠ [] ∧ ys ≠ [] ∧ LenConcat.check a b (xs ++ ys)
  | .clash2 _ a b ys => ys ≠ [] ∧ LenConcat.check a b ys
  | .convertCase _ a b xs => Strings (a :: b :: xs)
  | .nthFirst x b xs => LenConcat.check (unitOf x) b xs ∧ x.checkedType.isSome
  | .nthAfter a xs x ys i => LenConcat.check a (unitOf x) (xs ++ ys) ∧ x.checkedType.isSome ∧ i.checkedType = some .integer
  | .updateFirst a xs i r => xs ≠ [] ∧ LenConcat.check a r xs ∧ i.checkedType = some .integer
  | .replacePrefixConcat a xs ys r => xs ≠ [] ∧ LenConcat.check a r (xs ++ ys)
  | .toInt xs s ys => 2 ≤ (xs ++ s :: ys).length ∧ Strings (xs ++ s :: ys)
  | .base _ a b xs => xs ≠ [] ∧ Strings (a :: b :: xs)
  | .compare _ pre a b xs ys =>
    2 ≤ (pre ++ a :: xs).length ∧ 2 ≤ (pre ++ b :: ys).length ∧ Strings (a :: b :: (pre ++ xs ++ ys))
  | .split a b xs s | .strip a b xs s | .replacePrefix a b xs s => LenConcat.check a b (s :: xs)
  | .indexFirst a xs s i => xs ≠ [] ∧ LenConcat.check a s xs ∧ i.checkedType = some .integer
  | .indexTooLong _ hay equal extra xs i => LenConcat.check hay equal (extra :: xs) ∧ i.checkedType = some .integer
  | .replaceFirst a xs s r pre post => xs ≠ [] ∧ LenConcat.check a s (r :: pre :: post :: xs)
  | .indexFind xs s b ys => LenConcat.check s b (xs ++ ys)
  | .replaceFind xs s ys r => 2 ≤ (xs ++ s :: ys).length ∧ LenConcat.check s r (xs ++ ys)
  | .replaceOne xs a ys u s r => LenConcat.check a s (r :: u :: (xs ++ ys))
  | .stripInt _ i b xs s => i.checkedType = some .integer ∧ Strings (b :: s :: xs)

instance (c : StrConcat) : Decidable c.Shape := by cases c <;> unfold Shape <;> infer_instance

def Ok (c : StrConcat) : Prop :=
  c.Shape ∧ (eqNode c.lhs c.rhs).checkedBool ∧ Node.allChecked (c.premises.map Prod.fst)

instance (c : StrConcat) : Decidable c.Ok := by unfold Ok; infer_instance

end StrConcat
end Telos
