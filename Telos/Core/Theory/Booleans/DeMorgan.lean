import Cpc.Logos
import Telos.Core.Node.CheckedType
import Telos.Core.Node.ToEo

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
  Node.allCheckedBool (a :: b :: cs) = true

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

namespace Telos

/-- Boolean RARE rules binding runs of children. Keep the runs as nodes
until the proof exporter requests their right-associated CPC lists. -/
inductive BoolList where
  | complement (conj negFirst : Bool) (pre : List Node) (x : Node) (mid post : List Node)
  | distrib (a b : Node) (cs : List Node) (d : Node) (ds : List Node)

namespace BoolList
open Node DeMorgan

def lhs : BoolList → Node
  | .complement conj negFirst pre x mid post =>
    mkNode (kind conj) ⟨pre ++ (if negFirst then notNode x else x) ::
      (mid ++ (if negFirst then x else notNode x) :: post)⟩
  | .distrib a b cs d ds => mkNode .OR ⟨mkNode .AND ⟨a :: b :: cs⟩ :: d :: ds⟩

def rhs : BoolList → Node
  | .complement conj .. => .const (.boolean (!conj))
  | .distrib a b cs d ds =>
    mkNode .AND #[mkNode .OR ⟨a :: d :: ds⟩, mkNode .OR ⟨rest true b cs :: d :: ds⟩]

def args : BoolList → List Node
  | .complement _ _ pre x mid post => x :: (pre ++ mid ++ post)
  | .distrib a b cs d ds => a :: b :: d :: (cs ++ ds)

def Ok (c : BoolList) (n m : Node) : Prop :=
  n = c.lhs ∧ m = c.rhs ∧ allCheckedBool c.args = true ∧ (eqNode n m).checkedBool = true

instance (c : BoolList) (n m : Node) : Decidable (c.Ok n m) := by unfold Ok; infer_instance

def cmds : BoolList → CCmdList
  | .complement conj negFirst pre x mid post =>
    let r := if conj then (if negFirst then CRule.bool_and_conf2 else .bool_and_conf)
      else (if negFirst then .bool_or_taut2 else .bool_or_taut)
    .cons (.step r (.cons (tail conj pre) (.cons x.toEo
      (.cons (tail conj mid) (.cons (tail conj post) .nil)))) .nil) .nil
  | .distrib a b cs d ds =>
    .cons (.step .bool_or_and_distrib (.cons a.toEo (.cons b.toEo
      (.cons (tail true cs) (.cons d.toEo (.cons (tail false ds) .nil))))) .nil) .nil

end BoolList
end Telos
