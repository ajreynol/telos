import Cpc.Logos
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Quantifiers.FreeVars

/-! Set choice and extensionality, shared by the theory engine and its certificates. -/

namespace Telos.SetsLemma

open Node

def member (x a : Node) : Node := mkNode .SET_MEMBER #[x, a]

def choose (a : Node) : Node := mkNode .SET_CHOOSE #[a]

/-- A nonempty set contains its chosen element. -/
def chooseMember (a : Node) (E : TypeNode) : Node :=
  orNode (eqNode a (.const (.emptySet E))) (member (choose a) a)

/-- The empty set must use the sort that CPC infers for `a`. -/
def chooseMemberOk (a : Node) (E : TypeNode) : Bool :=
  varTy (.set E) == some a.smtTypeF && (choose a).smtTypeF != .None &&
    (chooseMember a E).smtTypeF == .Bool

def extHyp (a b : Node) : Node := notNode (eqNode a b)

/-- The witness belongs to exactly one of the two sets. -/
def extConc (a b : Node) : Node :=
  let x := Node.skolem .SETS_DEQ_DIFF #[a, b]
  notNode (eqNode (member x a) (member x b))

def ext (a b : Node) : Node := mkNode .IMPLIES #[extHyp a b, extConc a b]

def extOk (a b : Node) : Bool :=
  (extHyp a b).smtTypeF == .Bool && (extConc a b).smtTypeF == .Bool &&
    QuantFreeVars.closed (extHyp a b)

end Telos.SetsLemma

namespace Telos

open Eo Node

/-- Rules with a set sort argument and at most one operand other than
the empty set. Each binary identity uses reflexivity on the empty set. -/
inductive EmptySetRule where
  | unionL | unionR | interL | interR | minusL | minusR
  | member | eqSingleton | isEmpty | minusSelf

namespace EmptySetRule

def empty (E : TypeNode) : Node := .const (.emptySet E)

def lhs (r : EmptySetRule) (x : Node) (E : TypeNode) : Node :=
  match r with
  | .unionL => mkNode .SET_UNION #[empty E, x]
  | .unionR => mkNode .SET_UNION #[x, empty E]
  | .interL => mkNode .SET_INTER #[empty E, x]
  | .interR => mkNode .SET_INTER #[x, empty E]
  | .minusL => mkNode .SET_MINUS #[empty E, x]
  | .minusR => mkNode .SET_MINUS #[x, empty E]
  | .member => SetsLemma.member x (empty E)
  | .eqSingleton => eqNode (empty E) (mkNode .SET_SINGLETON #[x])
  | .isEmpty => mkNode .SET_IS_EMPTY #[x]
  | .minusSelf => mkNode .SET_MINUS #[x, x]

def rhs (r : EmptySetRule) (x : Node) (E : TypeNode) : Node :=
  match r with
  | .unionL | .unionR | .minusR => x
  | .interL | .interR | .minusL | .minusSelf => empty E
  | .member | .eqSingleton => mkFalse
  | .isEmpty => eqNode x (empty E)

def Ok (r : EmptySetRule) (x : Node) (E : TypeNode) (n m : Node) : Prop :=
  n = r.lhs x E ∧ m = r.rhs x E ∧ x.smtTypeF ≠ .None ∧ (empty E).smtTypeF ≠ .None ∧
    varTy (.set E) = some (empty E).smtTypeF ∧ (eqNode (empty E) (empty E)).smtTypeF = .Bool ∧
    (eqNode n m).smtTypeF = .Bool

instance (r : EmptySetRule) (x : Node) (E : TypeNode) (n m : Node) : Decidable (r.Ok x E n m) := by
  unfold Ok
  infer_instance

def cmds (r : EmptySetRule) (x : Node) (E : TypeNode) : CCmdList :=
  let e := (empty E).toEo
  let ty := (TypeNode.set E).toEo
  let one (rule : CRule) : CCmdList :=
    .cons (.step rule (.cons x.toEo (.cons ty .nil)) .nil) .nil
  let two (rule : CRule) (a b : Term) : CCmdList :=
    .cons (.step .refl (.cons e .nil) .nil)
      (.cons (.step rule (.cons a (.cons b (.cons ty .nil))) (.cons 0 .nil)) .nil)
  match r with
  | .unionL => two .sets_union_emp1 e x.toEo
  | .unionR => two .sets_union_emp2 x.toEo e
  | .interL => two .sets_inter_emp1 e x.toEo
  | .interR => two .sets_inter_emp2 x.toEo e
  | .minusL => two .sets_minus_emp1 e x.toEo
  | .minusR => two .sets_minus_emp2 x.toEo e
  | .member => two .sets_member_emp x.toEo e
  | .eqSingleton => two .sets_eq_singleton_emp e x.toEo
  | .isEmpty => one .sets_is_empty_elim
  | .minusSelf => one .sets_minus_self

end EmptySetRule
end Telos
