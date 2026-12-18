import Telos.Core.Node.SmtTypeFast

/-!
# Bit-vector multiplication overflow

Check the high bits of a product widened by one bit. Partial products
above that bit can overflow even when the widened product wraps around.
The CPC rules test those partial products by sharing successive ORs of
the high bits of the first operand.
-/

namespace Telos.MulOverflow

open Node

def bit (x : Node) (i : Int) := mkIndexedNode .BITVECTOR_EXTRACT #[i, i] #[x]
def extend (x : Node) (i : Int) := mkIndexedNode .BITVECTOR_SIGN_EXTEND #[i] #[x]
def band (x y : Node) := mkNode .BITVECTOR_AND #[x, y]
def bor (x y : Node) := mkNode .BITVECTOR_OR #[x, y]
def bxor (x y : Node) := mkNode .BITVECTOR_XOR #[x, y]
def product (x y : Node) := mkNode .BITVECTOR_MULT #[x, y]
def one : Node := .const (.bitVector 1 1)
def pad (x : Node) := mkNode .BITVECTOR_CONCAT #[.const (.bitVector 1 0), x]

/-- The unsigned rule builds a single n-ary OR, ending with the carry bit. -/
def unsignedBits (a b carry : Node) (hi : Int) (prefixBits : Node) (i : Nat) : Nat → List Node
  | 0 => [carry]
  | k + 1 =>
    band (bit b i) prefixBits ::
      unsignedBits a b carry hi (bor (bit a (hi - i)) prefixBits) (i + 1) k

def unsigned (a b : Node) (w : Nat) : Node :=
  if w == 1 then mkFalse else
  let hi := (w : Int) - 1
  let carry := bit (product (pad a) (pad b)) w
  let bits := unsignedBits a b carry hi (bit a hi) 1 (w - 1)
  eqNode (mkNode .BITVECTOR_OR bits.toArray) one

/-- Complement the word if its sign bit is set. -/
def magnitude (x : Node) (hi : Int) := bxor x (extend (bit x hi) hi)

/-- The signed rule accumulates its partial products in a left-associated OR. -/
def signedBits (a b : Node) (hi : Int) (prefixBits acc : Node) (i : Nat) : Nat → Node
  | 0 => acc
  | k + 1 =>
    let next := bor prefixBits (bit a (hi - i))
    signedBits a b hi next (bor acc (band (bit b (i + 1)) next)) (i + 1) k

def signed (a b : Node) (w : Nat) : Node :=
  if w == 1 then eqNode (band a b) one else
  let hi := (w : Int) - 1
  let p := product (extend a 1) (extend b 1)
  let different := bxor (bit p w) (bit p hi)
  if w == 2 then eqNode different one else
  let x := magnitude a hi
  let y := magnitude b hi
  let j := (w : Int) - 2
  let first := bit x j
  let acc := signedBits x y j first (band (bit y 1) first) 1 (w - 3)
  eqNode (bor acc different) one

def lhs (isSigned : Bool) (a b : Node) :=
  mkNode (if isSigned then .BITVECTOR_SMULO else .BITVECTOR_UMULO) #[a, b]

def rhs (isSigned : Bool) (a b : Node) (w : Nat) :=
  if isSigned then signed a b w else unsigned a b w

end Telos.MulOverflow
