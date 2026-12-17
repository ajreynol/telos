import Telos.Core.Node.SmtTypeFast

/-! A witness that two sequence values have different lengths or disagree
at an element. Only the proof printer needs CPC's `distinct_values`. -/

namespace Telos.SeqNe

open Node

def element? : Node → Option Node
  | .app (.kind .SEQ_UNIT) ⟨[x]⟩ => if x.isConst then some x else none
  | _ => none

/-- A sequence value is empty, a unit, or a concatenation of units. -/
def elements? : Node → Option (List Node)
  | .const (.emptySeq _) => some []
  | .app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩ => (a :: b :: cs).mapM element?
  | n => (element? n).map fun x => [x]

/-- The equality of the first differing elements. -/
def difference? : List Node → List Node → Option Node
  | x :: xs, y :: ys => if x = y then difference? xs ys else some (eqNode x y)
  | _, _ => none

/-- A predicate to certify false. A length mismatch needs only reflexivity
on false. For equal lengths, prove a particular pair of elements unequal. -/
def premise? (a b : Node) : Option Node := do
  let xs ← elements? a
  let ys ← elements? b
  if xs.length = ys.length then difference? xs ys else some mkFalse

end Telos.SeqNe
