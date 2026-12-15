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
