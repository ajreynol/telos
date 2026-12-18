import Telos.Core.Theory.Strings.ReSigma
import Telos.Core.Theory.Strings.LenConcat
import Telos.Core.Theory.Strings.ConcatEq

/-! List arguments of regex membership and sequence reversal rules.
The matcher keeps the list as nodes until CPC proof output. -/

namespace Telos

open Node

namespace ReSplit

def kind (inter : Bool) : Kind := if inter then .REGEXP_INTER else .REGEXP_UNION

def lhs (inter : Bool) (s a b : Node) (cs : List Node) : Node :=
  ReSigma.membership s (mkNode (kind inter) ⟨a :: b :: cs⟩)

/-- Split off the first regex. A singleton remainder needs no operator. -/
def rhs (inter : Bool) (s a b : Node) (cs : List Node) : Node :=
  let rest := if cs.isEmpty then b else mkNode (kind inter) ⟨b :: cs⟩
  mkNode (if inter then .AND else .OR) #[ReSigma.membership s a, ReSigma.membership s rest]

def Ok (inter : Bool) (s a b : Node) (cs : List Node) (n m : Node) : Prop :=
  n = lhs inter s a b cs ∧ m = rhs inter s a b cs ∧
    s.smtTypeF = .Seq .Char ∧ ∀ r ∈ a :: b :: cs, r.smtTypeF = .RegLan

instance (inter : Bool) (s a b : Node) (cs : List Node) (n m : Node) :
    Decidable (Ok inter s a b cs n m) := by unfold Ok; infer_instance

end ReSplit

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
