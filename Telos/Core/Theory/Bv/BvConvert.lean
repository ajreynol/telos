import Cpc.Logos
import Telos.Core.Node.CheckedType

/-!
# Symbolic integer and bit-vector conversions

These are cvc5's `arith::eliminateBv2Nat` and `arith::eliminateInt2Bv`.
Unsigned conversion sums bit weights from low to high. Truncating conversion
concatenates bits from high to low, taking bit `i` from the residue modulo
`2^(i+1)`. The CPC elimination rules use the same expansions.
-/

namespace Telos.BvConvert

open Node

inductive Direction where
  | toInt
  | toBv

def Direction.argType : Direction → Nat → TypeNode
  | .toInt, w => .bitVector w
  | .toBv, _ => .integer

def lhs : Direction → Node → Nat → Node
  | .toInt, b, _ => mkNode .BITVECTOR_UBV_TO_INT #[b]
  | .toBv, n, w => mkIndexedNode .INT_TO_BITVECTOR #[(w : Int)] #[n]

def uintBit (b : Node) (i : Nat) : Node :=
  let bit := mkIndexedNode .BITVECTOR_EXTRACT #[(i : Int), (i : Int)] #[b]
  iteNode (eqNode bit (.const (.bitVector 1 1))) (.const (.integer (2 ^ i))) (.const (.integer 0))

def intBit (n : Node) (i : Nat) : Node :=
  let r := mkNode .INTS_MODULUS_TOTAL #[n, .const (.integer (2 ^ (i + 1)))]
  let set := mkNode .GEQ #[r, .const (.integer (2 ^ i))]
  iteNode set (.const (.bitVector 1 1)) (.const (.bitVector 1 0))

def uintBits (b : Node) (i : Nat) : Nat → List Node
  | 0 => []
  | count + 1 => uintBit b i :: uintBits b (i + 1) count

def intBits (n : Node) : Nat → List Node
  | 0 => []
  | i + 1 => intBit n i :: intBits n i

def rhs : Direction → Node → Nat → Node
  | .toInt, _, 0 => .const (.integer 0)
  | .toInt, b, 1 => uintBit b 0
  | .toInt, b, w + 2 => mkNode .ADD (uintBits b 0 (w + 2)).toArray
  | .toBv, _, 0 => .const (.bitVector 0 0)
  | .toBv, n, 1 => intBit n 0
  | .toBv, n, w + 2 => mkNode .BITVECTOR_CONCAT (intBits n (w + 2)).toArray

def Direction.rule : Direction → Eo.CRule
  | .toInt => .ubv_to_int_elim
  | .toBv => .int_to_bv_elim

end Telos.BvConvert
