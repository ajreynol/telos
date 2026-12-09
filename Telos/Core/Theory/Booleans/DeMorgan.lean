import Cpc.Logos
import Telos.Core.Node.SmtTypeFast

open Eo

namespace Telos.DeMorgan

def kind (conj : Bool) : Kind := if conj then .AND else .OR

def op (conj : Bool) : UserOp := if conj then .and else .or

def rule (conj : Bool) : CRule := if conj then .bool_and_de_morgan else .bool_or_de_morgan

def lhs (conj : Bool) (a b : Node) (cs : List Node) : Node :=
  Node.notNode (Node.mkNode (kind conj) ⟨a :: b :: cs⟩)

/-- The CPC rule splits off the first operand and elides a singleton tail. -/
def rest (conj : Bool) (b : Node) (cs : List Node) : Node :=
  if cs.isEmpty then b else Node.mkNode (kind conj) ⟨b :: cs⟩

def rhs (conj : Bool) (a b : Node) (cs : List Node) : Node :=
  Node.mkNode (kind (!conj)) #[Node.notNode a, Node.notNode (rest conj b cs)]

def BoolArgs (a b : Node) (cs : List Node) : Prop :=
  ∀ x ∈ a :: b :: cs, x.smtTypeF = .Bool

instance (a b : Node) (cs : List Node) : Decidable (BoolArgs a b cs) := by
  unfold BoolArgs
  infer_instance

def Ok (conj : Bool) (a b : Node) (cs : List Node) (n m : Node) : Prop :=
  n = lhs conj a b cs ∧ m = rhs conj a b cs ∧ BoolArgs a b cs

def tail (conj : Bool) (cs : List Node) : Term :=
  eoRightAssocNil (op conj) (.Boolean conj) (cs.map Node.toEo)

def cmds (conj : Bool) (a b : Node) (cs : List Node) : CCmdList :=
  .cons (.step (rule conj) (.cons a.toEo (.cons b.toEo (.cons (tail conj cs) .nil))) .nil) .nil

end Telos.DeMorgan
