import Telos.Core.Proof.Emit
import Telos.Solver.Theory.Bv.BitBlast

/-!
# CPC export of bit-blasting

CPC's word rules prescribe a particular expansion into low-to-high Boolean
bits. Reconstruct those steps during export. The full proof connects the
result to the solver's AIG using a propositional refutation.

cvc5 proves its bit-blasting as it goes (`BitblastProofGenerator`,
`src/theory/bv/bitblast/bitblast_proof_generator.cpp`); telos bit-blasts to an
AIG without proofs, and builds them at export, from the words of the atoms.
-/

open Eo

namespace Telos.Solver.Bv.BitBlastProof

open Proof Solver

/-- The scalar coefficient and factor multiplicities of a BV product.
Operations outside multiplication and negation are treated as opaque factors. -/
private partial def product (n : Node) (coeff : Int) (factors : Std.HashMap Key Nat) :
    Int × Std.HashMap Key Nat :=
  match n with
  | .const (.bitVector _ v) => (coeff * v, factors)
  | .app (.kind .BITVECTOR_NEG) #[a] => product a (-coeff) factors
  | .app (.kind .BITVECTOR_MULT) cs =>
    cs.foldl (fun (c, fs) a => product a c fs) (coeff, factors)
  | _ => (coeff, factors.insert ⟨n⟩ (factors.getD ⟨n⟩ 0 + 1))

/-- Equality of products modulo the word width, a sufficient condition for a
single CPC `bv_poly_norm` step. -/
def equalProducts (a b : Node) : Bool :=
  match BitBlast.width? a with
  | some w =>
    let (x, xs) := product a 1 {}
    let (y, ys) := product b 1 {}
    let modulus : Int := (2 ^ w : Nat)
    let x := x % modulus
    x == y % modulus && (x == 0 ||
      (xs.size == ys.size && xs.toArray.all fun (t, k) => ys.get? t == some k))
  | none => false

private def eqArg (a b : PArg) : PArg := .app (.UOp .eq) [a, b]

private def wordArg (bits : Array PArg) : PArg :=
  bits.foldr (fun b tail => .app (.UOp ._at_from_bools) [b, tail]) (.term (.Binary 0 0))

private def pack (bits : Array Node) : PArg := wordArg (bits.map PArg.node)

private def constBits (width : Nat) (value : Int) : Array Node :=
  let v := BitVec.ofInt width value
  (Array.range width).map fun i => Node.const (.boolean (v.getLsbD i))

private def blast (a b : PArg) : EmitM Nat :=
  push ⟨.bv_bitblast_step, [eqArg a b], [], .step⟩

private def join (p q : Nat) : EmitM Nat := push ⟨.trans, [], [p, q], .step⟩

structure Word where
  bits : Array Node
  fact : Nat
  deriving Inhabited

abbrev Words := Std.HashMap Key Word
abbrev BlastM := StateT Words EmitM

/-- The CPC leaf expansion uses indexed `@bit`. Relate each such bit to the
one-bit extract equality that the AIG uses. -/
private def leaf (n : Node) (width : Nat) : EmitM Word := do
  let one := Node.const (.bitVector 1 1)
  let packedOne := pack #[Node.mkTrue]
  let rawBits := (Array.range width).map fun (i : Nat) =>
    PArg.app (.UOp1 ._at_bit (.Numeral i)) [.node n]
  let rawWord := wordArg rawBits
  let rawFact ← blast (.node n) rawWord
  let oneFact ← blast (.node one) packedOne
  let mut bits := #[]
  let mut bitFacts := #[]
  for i in [:width] do
    let b := rawBits[i]!
    let rawExtract := PArg.app (.UOp2 .extract (.Numeral i) (.Numeral i)) [rawWord]
    let packedBit := wordArg #[b]
    let ex := Node.mkIndexedNode .BITVECTOR_EXTRACT #[i, i] #[n]
    let exCong ← push ⟨.cong, [.node ex], [rawFact], .step⟩
    let exBlast ← blast rawExtract packedBit
    let exFact ← join exCong exBlast
    let bit := BitBlast.bit n i
    let bitCong ← push ⟨.cong, [.node bit], [exFact, oneFact], .step⟩
    let bitBlast ← blast (eqArg packedBit packedOne) (eqArg b (.node Node.mkTrue))
    let elim ← push ⟨.bool_eq_true, [b], [], .step⟩
    let bitFact ← push ⟨.trans, [], [bitCong, bitBlast, elim], .step⟩
    bitFacts := bitFacts.push (← push ⟨.symm, [], [bitFact], .step⟩)
    bits := bits.push bit
  let cong ← push ⟨.nary_cong, [rawWord], bitFacts.toList, .step⟩
  return ⟨bits, ← join rawFact cong⟩

private def xor (a b : Node) : Node := Node.mkNode .XOR #[a, b]

private def eqBits (as bs : Array Node) : Node :=
  let bits := as.zipWith Node.eqNode bs
  match bits.size with
  | 0 => Node.mkTrue
  | 1 => bits[0]!
  | _ => Node.mkNode .AND bits

private def ult (as bs : Array Node) : Node := Id.run do
  let mut res := Node.andNode (Node.notNode as[0]!) bs[0]!
  for i in [1:as.size] do
    let a := as[i]!
    let b := bs[i]!
    res := Node.orNode (Node.andNode (Node.eqNode a b) res) (Node.andNode (Node.notNode a) b)
  return res

private def slt (as bs : Array Node) : Node :=
  let sign := as.size - 1
  let a := as[sign]!
  let b := bs[sign]!
  let less := Node.andNode a (Node.notNode b)
  if sign == 0 then less
  else Node.orNode (Node.andNode (Node.eqNode a b) (ult (as.extract 0 sign) (bs.extract 0 sign))) less

private def fullAdder (a b carry : Node) : Node × Node :=
  let partialSum := xor a b
  (xor partialSum carry, Node.orNode (Node.andNode a b) (Node.andNode partialSum carry))

private def addWithCarry (as bs : Array Node) (carry : Node) : Array Node × Node := Id.run do
  let mut carry := carry
  let mut result := #[]
  for (a, b) in as.zip bs do
    let (sum, next) := fullAdder a b carry
    result := result.push sum
    carry := next
  return (result, carry)

private def add (as bs : Array Node) (carry : Node) : Array Node :=
  (addWithCarry as bs carry).1

private def mul (as bs : Array Node) : Array Node := Id.run do
  let mut result := as.map (Node.andNode bs[0]!)
  for i in [1:bs.size] do
    let mut carry := Node.mkFalse
    for j in [i:as.size] do
      let (sum, next) := fullAdder result[j]! (Node.andNode bs[i]! as[j-i]!) carry
      result := result.set! j sum
      carry := next
  return result

private def foldWords (args : Array Word)
    (f : Array Node → Array Node → Array Node) : Array Node :=
  (args.extract 1 args.size).foldl (fun bits w => f bits w.bits) args[0]!.bits

private def ite (c t e : Node) : Node := Node.mkNode .ITE #[c, t, e]

private def select (c : Node) (a b : Array Node) : Array Node := a.zipWith (ite c) b

/-- CPC's restoring division circuit, with its early comparison against the
divisor at each prefix of the dividend. -/
private def unsignedDivRem (dividend divisor : Array Node) : Array Node × Array Node := Id.run do
  let width := dividend.size
  let zero := Array.replicate width Node.mkFalse
  let inv := divisor.map Node.notNode
  let mut quotient := zero
  let mut remainder := zero
  for i in [:width] do
    let shift := width - i - 1
    let highBits := dividend.extract shift width ++ Array.replicate shift Node.mkFalse
    -- CPC's recursion returns a zero quotient and remainder for a zero prefix.
    if highBits == zero then continue
    let carry := ite (Node.eqNode highBits[0]! Node.mkTrue) Node.mkTrue Node.mkFalse
    let trial := add (#[Node.mkFalse] ++ remainder.extract 0 (width - 1)) zero carry
    let (diff, enough) := addWithCarry trial inv Node.mkTrue
    let below := Node.notNode (addWithCarry highBits inv Node.mkTrue).2
    let keep := Node.notNode enough
    let low := ite keep Node.mkFalse Node.mkTrue
    quotient := select below zero (#[low] ++ quotient.extract 0 (width - 1))
    remainder := select below highBits (select keep trial diff)
  let divisorZero := eqBits divisor zero
  return (select divisorZero (Array.replicate width Node.mkTrue) quotient,
    select divisorZero dividend remainder)

/-- CPC shifts by each low bit of the amount in turn, then checks the
full amount against the word width. -/
private def shift (k : Kind) (word amount : Array Node) : Array Node := Id.run do
  let width := word.size
  let fill := if k == .BITVECTOR_ASHR then word.back! else Node.mkFalse
  let mut bits := word
  let stages := if width > 1 then (width - 1).log2 + 1 else 0
  for i in [:stages] do
    let step := 2 ^ i
    let cond := amount[i]!
    bits := (Array.range width).map fun j =>
      if k == .BITVECTOR_SHL then
        ite cond (if j < step then fill else bits[j - step]!) bits[j]!
      else if j + step < width then
        ite (Node.notNode cond) bits[j]! bits[j + step]!
      else ite cond fill bits[j]!
  let inRange := ult amount (constBits width width)
  return bits.map fun b => ite inRange b fill

private def wordBits (op : Op) (args : Array Word) : Option (Array Node) := do
  let a := args[0]!.bits
  let b := args[1]?.map (·.bits) |>.getD #[]
  match op with
  | .indexed .BITVECTOR_EXTRACT #[hi, lo] => return a.extract lo.toNat (hi.toNat + 1)
  | .indexed .BITVECTOR_SIGN_EXTEND #[count] =>
    return a ++ Array.replicate count.toNat a.back!
  | .kind .BITVECTOR_CONCAT => return args.foldr (fun word bits => bits ++ word.bits) #[]
  | .kind .BITVECTOR_NOT => return a.map Node.notNode
  | .kind .BITVECTOR_AND => return foldWords args (Array.zipWith Node.andNode)
  | .kind .BITVECTOR_OR => return foldWords args (Array.zipWith Node.orNode)
  | .kind .BITVECTOR_XOR => return foldWords args (Array.zipWith xor)
  | .kind .BITVECTOR_ADD => return foldWords args (fun xs ys => add xs ys Node.mkFalse)
  | .kind .BITVECTOR_MULT => return foldWords args mul
  | .kind .BITVECTOR_SUB => return add a (b.map Node.notNode) Node.mkTrue
  | .kind .BITVECTOR_NEG => return add (a.map Node.notNode) (Array.replicate a.size Node.mkFalse) Node.mkTrue
  | .kind .BITVECTOR_SHL => return shift .BITVECTOR_SHL a b
  | .kind .BITVECTOR_LSHR => return shift .BITVECTOR_LSHR a b
  | .kind .BITVECTOR_ASHR => return shift .BITVECTOR_ASHR a b
  | .kind .BITVECTOR_UDIV => return (unsignedDivRem a b).1
  | .kind .BITVECTOR_UREM => return (unsignedDivRem a b).2
  | .kind .BITVECTOR_COMP => return #[eqBits a b]
  | .kind .BITVECTOR_ITE =>
    let c := a[0]!
    return b.zipWith (fun t f => Node.andNode (Node.orNode (Node.notNode c) t) (Node.orNode c f))
      args[2]!.bits
  | _ => none

private def appArg (op : Op) (args : Array Word) : EmitM PArg := do
  let packed := args.toList.map (fun w => pack w.bits)
  match op.eoShape with
  | .spine head _ => return .app head packed
  | .rightAssocNil head _ =>
    let nil := typedNilOfType head (.BitVec args[0]!.bits.size)
    return packed.foldr (fun a rest => .app (.UOp head) [a, rest]) (.term nil)
  | _ => throw "unexpected CPC bit-blast application"

private def hasWordStep : Op → Bool
  | .indexed .BITVECTOR_EXTRACT _ | .indexed .BITVECTOR_SIGN_EXTEND _ => true
  | .kind k => (BitBlast.chainOp k).isSome || (BitBlast.wordBinOp k).isSome ||
    [.BITVECTOR_CONCAT, .BITVECTOR_NEG, .BITVECTOR_NOT, .BITVECTOR_SUB,
      .BITVECTOR_COMP, .BITVECTOR_ITE].contains k
  | _ => false

private partial def word (n : Node) : BlastM Word := do
  if let some w := (← get).get? ⟨n⟩ then return w
  let some width := BitBlast.width? n | throw "CPC bit-blast expected a bit-vector word"
  let w ← match n with
    | .const (.bitVector _ value) => do
      let bits := constBits width value
      return ⟨bits, ← liftM (blast (.node n) (pack bits))⟩
    | .app op cs => do
      if hasWordStep op then
        let args ← cs.mapM word
        let some bits := wordBits op args | throw "unsupported CPC bit-blast word"
        liftM do
          let lhs ← appArg op args
          let cong ← congStep n op (args.toList.map Word.fact)
          let step ← blast lhs (pack bits)
          return ⟨bits, ← join cong step⟩
      else if [.BITVECTOR_XNOR, .BITVECTOR_ULTBV, .BITVECTOR_SLTBV].contains n.getKind then
        -- CPC has a dedicated expansion for these, so its leaf step would fail.
        throw s!"unsupported CPC bit-blast word {repr n.getKind}"
      else liftM (leaf n width)
    | _ => liftM (leaf n width)
  modify fun ws => ws.insert ⟨n⟩ w
  return w

/-- Expand a BV atom to the Boolean formula prescribed by CPC. -/
def atom (n : Node) : BlastM (Node × Nat) := do
  let .app (.kind k) #[a, b] := n | throw "expected a binary BV atom"
  let wa ← word a
  let wb ← word b
  let some result := (match k with
    | .EQUAL => some (eqBits wa.bits wb.bits)
    | .BITVECTOR_ULT => some (ult wa.bits wb.bits)
    | .BITVECTOR_SLT => some (slt wa.bits wb.bits)
    | _ => none) | throw "unsupported CPC bit-blast atom"
  liftM do
    let lhs ← appArg (.kind k) #[wa, wb]
    let cong ← congStep n (.kind k) [wa.fact, wb.fact]
    let step ← blast lhs (.node result)
    return (result, ← join cong step)

end Telos.Solver.Bv.BitBlastProof
