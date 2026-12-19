import Telos.Core.Node.SmtTypeFast

/-!
# Extracting from a concatenation

cvc5's `ExtractConcat`: `((_ extract hi lo) (concat c₁ … cₙ))` is the
concatenation of the extracts of the children that the bits lie in. CPC does it
one child at a time (`bv-extract-concat-1` to `-3`), each a step over the whole
term; here it is one step, whose side condition looks only at the widths of the
children. Its soundness is `ExtractConcat.equiv`
(`verification/TelosProofs/Core/Theory/Bv/ExtractConcat.lean`), and its CPC proof
the steps by those rules (`Telos/Rewriter/Theory/BVExtractProof.lean`).
-/

open Smtm

namespace Telos.ExtractConcat

def width? (n : Node) : Option Nat :=
  match n.smtTypeF with
  | .BitVec w => some w
  | _ => none

def extractNode (hi lo : Nat) (c : Node) : Node :=
  .app (.indexed .BITVECTOR_EXTRACT #[(hi : Int), (lo : Int)]) #[c]

/-- The width of the concatenation of `cs`, and the extracts of its children
that its bits from `hi` down to `lo` lie in. -/
def parts (hi lo : Nat) : List Node → Option (Nat × List Node)
  | [] => some (0, [])
  | c :: cs =>
    match parts hi lo cs, width? c with
    | some (v, ps), some w =>
      -- (`c` has the bits from `v` up to `w + v - 1`)
      some (w + v, if hi < v ∨ w + v ≤ max lo v then ps
        else extractNode (min hi (w + v - 1) - v) (lo - v) c :: ps)
    | _, _ => none

/-- The concatenation of one or more terms. -/
def join : List Node → Option Node
  | [] => none
  | [p] => some p
  | p :: q :: ps =>
    if (width? p).isSome then some (.app (.kind .BITVECTOR_CONCAT) (p :: q :: ps).toArray) else none

/-- `((_ extract hi lo) (concat cs…))`. -/
def lhs (hi lo : Int) (cs : Array Node) : Node :=
  .app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[.app (.kind .BITVECTOR_CONCAT) cs]

def rhs? (hi lo : Int) (cs : Array Node) : Option Node :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ 2 ≤ cs.size then
    match parts hi.toNat lo.toNat cs.toList with
    | some (v, ps) => if hi.toNat < v then join ps else none
    | none => none
  else none

def Ok (hi lo : Int) (cs : Array Node) (n m : Node) : Prop :=
  n = lhs hi lo cs ∧ rhs? hi lo cs = some m ∧ n.smtTypeF = m.smtTypeF

instance (hi lo : Int) (cs : Array Node) (n m : Node) : Decidable (Ok hi lo cs n m) := by
  unfold Ok; infer_instance

end Telos.ExtractConcat
