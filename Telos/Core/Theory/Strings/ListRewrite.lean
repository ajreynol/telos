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

/-- Given a proof that the string belongs to the regex, a union can drop
the singleton language and an intersection can drop the regex. -/
structure ReConstElim where
  inter : Bool
  str : Node
  regex : Node
  rest : List Node

namespace ReConstElim

def literal (c : ReConstElim) := mkNode .STRING_TO_REGEXP #[c.str]

def premise (c : ReConstElim) := ReSigma.membership c.str c.regex

def lhs (c : ReConstElim) := mkNode (ReSplit.kind c.inter) ⟨c.literal :: c.regex :: c.rest⟩

def rhs (c : ReConstElim) := ReSplit.combine c.inter (if c.inter then c.literal else c.regex) c.rest

def check (c : ReConstElim) : Bool :=
  decide (c.str.smtTypeF = .Seq .Char ∧ ∀ r ∈ c.regex :: c.rest, r.smtTypeF = .RegLan)

end ReConstElim

namespace RevConcat

def rev (s : Node) : Node := mkNode .STRING_REV #[s]

def lhs (a : Node) (cs : List Node) (z : Node) : Node :=
  rev (mkNode .STRING_CONCAT ⟨a :: (cs ++ [z])⟩)

/-- Move the last component to the front and reverse the remaining prefix. -/
def rhs (a : Node) (cs : List Node) (z : Node) : Node :=
  mkNode .STRING_CONCAT #[rev z, rev (LenConcat.concatOf a cs)]

/-- Check the actual empty sequence so datatype elements are supported too. -/
def check (a : Node) (cs : List Node) (z : Node) : Bool :=
  match a.smtTypeF with
  | .Seq e =>
    (ConcatEq.nilOf (.Seq e)).any (fun t => t.smtTypeF == .Seq e) &&
      (z :: cs).all (fun t => t.smtTypeF == .Seq e)
  | _ => false

def Ok (a : Node) (cs : List Node) (z n m : Node) : Prop :=
  n = lhs a cs z ∧ m = rhs a cs z ∧ check a cs z = true

instance (a : Node) (cs : List Node) (z n m : Node) :
    Decidable (Ok a cs z n m) := by unfold Ok; infer_instance

end RevConcat
end Telos
