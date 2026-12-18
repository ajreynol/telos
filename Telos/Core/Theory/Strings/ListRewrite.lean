import Telos.Core.Theory.Strings.ReSigma
import Telos.Core.Theory.Strings.LenConcat
import Telos.Core.Theory.Strings.ConcatEq

/-! List arguments of regex and sequence reversal rules.
The matcher keeps the list as nodes until CPC proof output. -/

namespace Telos

open Node

namespace ReSplit

def kind (inter : Bool) : Kind := if inter then .REGEXP_INTER else .REGEXP_UNION

def lhs (inter : Bool) (s a b : Node) (cs : List Node) : Node :=
  ReSigma.membership s (mkNode (kind inter) ⟨a :: b :: cs⟩)

/-- CPC removes the wrapper when just one operand remains. -/
def combine (inter : Bool) (r : Node) (cs : List Node) : Node :=
  if cs.isEmpty then r else mkNode (kind inter) ⟨r :: cs⟩

/-- Split off the first regex. -/
def rhs (inter : Bool) (s a b : Node) (cs : List Node) : Node :=
  mkNode (if inter then .AND else .OR) #[ReSigma.membership s a, ReSigma.membership s (combine inter b cs)]

def Ok (inter : Bool) (s a b : Node) (cs : List Node) (n m : Node) : Prop :=
  n = lhs inter s a b cs ∧ m = rhs inter s a b cs ∧
    s.smtTypeF = .Seq .Char ∧ ∀ r ∈ a :: b :: cs, r.smtTypeF = .RegLan

instance (inter : Bool) (s a b : Node) (cs : List Node) (n m : Node) :
    Decidable (Ok inter s a b cs n m) := by unfold Ok; infer_instance

end ReSplit

/-- Eliminate one operand using membership in the next regex, or decide
the whole intersection using membership in the intersection itself. -/
inductive ReConstElim.Rule where
  | remove (inter : Bool)
  | whole (member : Bool)

structure ReConstElim where
  rule : ReConstElim.Rule
  str : Node
  regex : Node
  rest : List Node

namespace ReConstElim

def inter (c : ReConstElim) : Bool := match c.rule with
  | .remove i => i
  | .whole _ => true

def literal (c : ReConstElim) := mkNode .STRING_TO_REGEXP #[c.str]

def lhs (c : ReConstElim) := mkNode (ReSplit.kind c.inter) ⟨c.literal :: c.regex :: c.rest⟩

def premise (c : ReConstElim) := ReSigma.membership c.str (match c.rule with
  | .remove _ => c.regex
  | .whole _ => c.lhs)

def value (c : ReConstElim) : Node := match c.rule with
  | .remove _ => mkTrue
  | .whole member => .const (.boolean member)

def rhs (c : ReConstElim) : Node := match c.rule with
  | .remove i => ReSplit.combine i (if i then c.literal else c.regex) c.rest
  | .whole member => if member then c.literal else mkNode .REGEXP_NONE #[]

def check (c : ReConstElim) : Bool :=
  decide (c.str.smtTypeF = .Seq .Char ∧ ∀ r ∈ c.regex :: c.rest, r.smtTypeF = .RegLan)

end ReConstElim

namespace ReStarUnion

def special (dropEmpty : Bool) :=
  if dropEmpty then mkNode .STRING_TO_REGEXP #[.const (.string [])] else ReSigma.allchar

def lhs (dropEmpty : Bool) (xs ys : List Node) : Node :=
  ReSigma.star (mkNode .REGEXP_UNION ⟨xs ++ special dropEmpty :: ys⟩)

def union : List Node → Node
  | [] => mkNode .REGEXP_NONE #[]
  | x :: rest => ReSplit.combine false x rest

def rhs (dropEmpty : Bool) (xs ys : List Node) : Node :=
  ReSigma.star (if dropEmpty then union (xs ++ ys) else ReSigma.allchar)

def Ok (dropEmpty : Bool) (xs ys : List Node) (n m : Node) : Prop :=
  n = lhs dropEmpty xs ys ∧ m = rhs dropEmpty xs ys ∧ xs ++ ys ≠ [] ∧
    (∀ x ∈ xs ++ ys, x.smtTypeF = .RegLan) ∧ (eqNode n m).smtTypeF = .Bool

instance (dropEmpty : Bool) (xs ys : List Node) (n m : Node) :
    Decidable (Ok dropEmpty xs ys n m) := by unfold Ok; infer_instance

end ReStarUnion

/-- An intersection of two different singleton languages is empty, regardless
of the regexes before, between or after them. -/
structure ReInterConflict where
  before : List Node
  s : Node
  middle : List Node
  t : Node
  after : List Node

namespace ReInterConflict

def literal (s : Node) := mkNode .STRING_TO_REGEXP #[s]

def lhs (c : ReInterConflict) :=
  mkNode .REGEXP_INTER ⟨c.before ++ literal c.s :: (c.middle ++ literal c.t :: c.after)⟩

def rhs := mkNode .REGEXP_NONE #[]

def premise (c : ReInterConflict) := eqNode c.s c.t

def check (c : ReInterConflict) : Bool :=
  decide (c.s.smtTypeF = .Seq .Char ∧ c.t.smtTypeF = .Seq .Char ∧
    (∀ x ∈ c.before ++ c.middle ++ c.after, x.smtTypeF = .RegLan) ∧
    (eqNode c.lhs rhs).smtTypeF = .Bool)

end ReInterConflict

/-- Check the actual empty sequence so datatype elements are supported too. -/
def LenConcat.checkTyped (a b : Node) (cs : List Node) : Bool :=
  match a.smtTypeF with
  | .Seq e =>
    (ConcatEq.nilOf (.Seq e)).any (fun t => t.smtTypeF == .Seq e) &&
      (b :: cs).all (fun t => t.smtTypeF == .Seq e)
  | _ => false

namespace RevConcat

def rev (s : Node) : Node := mkNode .STRING_REV #[s]

def lhs (a : Node) (cs : List Node) (z : Node) : Node :=
  rev (mkNode .STRING_CONCAT ⟨a :: (cs ++ [z])⟩)

/-- Move the last component to the front and reverse the remaining prefix. -/
def rhs (a : Node) (cs : List Node) (z : Node) : Node :=
  mkNode .STRING_CONCAT #[rev z, rev (LenConcat.concatOf a cs)]

def check (a : Node) (cs : List Node) (z : Node) : Bool :=
  LenConcat.checkTyped a z cs

def Ok (a : Node) (cs : List Node) (z n m : Node) : Prop :=
  n = lhs a cs z ∧ m = rhs a cs z ∧ check a cs z = true

instance (a : Node) (cs : List Node) (z n m : Node) :
    Decidable (Ok a cs z n m) := by unfold Ok; infer_instance

end RevConcat
end Telos
