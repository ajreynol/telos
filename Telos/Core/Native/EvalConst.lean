import Cpc.Logos
import Telos.Core.Native.StringEval
import Telos.Core.Node.CheckedType
import Telos.Core.RatFast

/-!
# Evaluation of an operator over constants

The `evaluate` rule takes a term to its value, computed by Logos's program
`__run_evaluate`. Most of telos's uses of it are one operator applied to
constants, such as `(str.len "abc")` or `(+ 1 2)`. `value` computes those
natively, and `StaticProc.evalConst` (`Telos/Core/Step/Static.lean`) takes the step
without running Logos's checker: `verification/TelosProofs/Core/Native/EvalConst.lean`
proves that `__run_evaluate` returns the translation of `value n`. For nested
terms, `byEvaluate` uses `RuleSpec.evalStatic` to compose certificates for the
children and their parent. If it cannot certify a result, it returns `none`.

The operators: `not` of a Boolean; `=` of two constants of the same kind
(Booleans, integers, rationals, bit-vectors or strings); `>=`, `>`, `<` and `<=` of two
integers or two rationals; negation, casts, integrality and absolute value;
integer subtraction, products, division and modulus, powers of two and their logarithms,
`=>`, `xor`, `and` and `or` of Booleans; `+` of integers or of rationals; `str.++`,
`str.len`, `str.to_code`, `str.substr`, `str.replace`, `str.indexof`, `str.contains`,
the operations in `StringEval`, and conversions between integers
and bit-vectors. Bit-vector operations include concatenation, extraction,
extensions, repetition, shifts, bitwise operations, arithmetic, unsigned division and remainder,
signed and unsigned comparisons and Boolean selection. Bit-vector width uses
the operand's type even when the operand is symbolic.
-/

namespace Telos.EvalConst

/-- The integers of `cs`, if they are all integer constants. -/
def ints : List Node → Option (List Int)
  | [] => some []
  | .const (.integer i) :: cs => (ints cs).map (i :: ·)
  | _ => none

/-- The rationals of `cs`, if they are all rational constants. -/
def rats : List Node → Option (List Rat)
  | [] => some []
  | .const (.rational q) :: cs => (rats cs).map (q :: ·)
  | _ => none

/-- The strings of `cs`, if they are all string constants. -/
def strs : List Node → Option (List (List Nat))
  | [] => some []
  | .const (.string s) :: cs => (strs cs).map (s :: ·)
  | _ => none

/-- Whether two constants are of the same kind that `=` is evaluated on. -/
def sameKind : Const → Const → Bool
  | .boolean _, .boolean _ | .integer _, .integer _ | .rational _, .rational _
  | .string _, .string _ | .bitVector .., .bitVector .. => true
  | _, _ => false

/-- A Boolean constant. -/
def bool (b : Bool) : Node := .const (.boolean b)

/-- For signed comparison and sign extension, CPC reads the low bits and
subtracts the weight of the sign bit when it is set. -/
def signedBits (w v : Int) : Int :=
  let top := (2 : Int) ^ (w - 1).toNat
  let low := v % top
  if (v / top) % 2 = 1 then -top + low else low

def foldBools (f : Bool → Bool → Bool) (nil : Bool) : List Node → Option Bool
  | [] => some nil
  | .const (.boolean b) :: cs => (foldBools f nil cs).map (f b)
  | _ => none

/-- Fold a right-associated bit-vector operator. The operands have the
width of the first operand and each intermediate result is masked. -/
def foldBits (f : Int → Int → Int → Int) (w : Nat) (nil : Int) : List Node → Option Int
  | [] => some nil
  | .const (.bitVector u a) :: cs =>
    if u = w then (foldBits f w nil cs).map fun b => f w a b % 2 ^ w else none
  | _ => none

def bitChain (f : Int → Int → Int → Int) (nil : Nat → Int) : List Node → Option Node
  | cs@(x :: _ :: _) =>
    match x.checkedWidth with
    | some w =>
      if w < 4294967296 then
        (foldBits f w (nil w) cs).map fun v => .const (.bitVector w v)
      else none
    | _ => none
  | _ => none

/-- Fold the right-associated concatenation, starting at the zero-width
terminator. Each application masks its result to the combined width. -/
def concatBits : List Node → Option (Int × Int)
  | [] => some (0, 0)
  | .const (.bitVector w v) :: cs =>
    match concatBits cs with
    | some (u, z) =>
      if 0 ≤ w + u && w + u < 4294967296 then
        some (w + u, SmtEval.native_binary_concat w v u z % SmtEval.native_int_pow2 (w + u))
      else none
    | none => none
  | _ => none

/-- Bit-vector operations over literals. The width query only needs the operand's type. -/
def bvValue : Kind → List Node → Option Node
  | .BITVECTOR_SIZE, [x] =>
    match x.checkedWidth with
    | some w => some (.const (.integer w))
    | _ => none
  | .BITVECTOR_CONCAT, cs@(x :: _ :: _) =>
    match x.checkedWidth with
    | some _ => (concatBits cs).map fun (w, v) => .const (.bitVector w v)
    | _ => none
  | .BITVECTOR_NOT, [.const (.bitVector w v)] =>
    if 0 ≤ w && w < 4294967296 then
      some (.const (.bitVector w (SmtEval.native_binary_not w v % SmtEval.native_int_pow2 w)))
    else none
  | .BITVECTOR_NEG, [.const (.bitVector w v)] =>
    if 0 ≤ w && w < 4294967296 then some (.const (.bitVector w (-v % SmtEval.native_int_pow2 w)))
    else none
  | .BITVECTOR_AND, cs => bitChain SmtEval.native_binary_and (fun w => 2 ^ w - 1) cs
  | .BITVECTOR_OR, cs => bitChain SmtEval.native_binary_or (fun _ => 0) cs
  | .BITVECTOR_XOR, cs => bitChain SmtEval.native_binary_xor (fun _ => 0) cs
  | .BITVECTOR_ADD, cs => bitChain (fun _ a b => a + b) (fun _ => 0) cs
  | .BITVECTOR_MULT, cs => bitChain (fun _ a b => a * b) (fun w => 1 % 2 ^ w) cs
  | .BITVECTOR_SUB, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 ≤ w ∧ w < 4294967296 then
      some (.const (.bitVector w ((a - b) % 2 ^ w.toNat)))
    else none
  | .BITVECTOR_SHL, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 ≤ w ∧ w < 4294967296 ∧ 0 ≤ b then
      some (.const (.bitVector w (if w < b then 0 else (a * 2 ^ b.toNat) % 2 ^ w.toNat)))
    else none
  | .BITVECTOR_LSHR, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 ≤ w ∧ w < 4294967296 ∧ 0 ≤ b then
      some (.const (.bitVector w (if w < b then 0 else (a >>> b.toNat) % 2 ^ w.toNat)))
    else none
  | .BITVECTOR_ASHR, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 < w ∧ w < 4294967296 ∧ 0 ≤ b ∧ b < 4294967296 then
      some (.const (.bitVector w ((signedBits w a >>> b.toNat) % 2 ^ w.toNat)))
    else none
  | .BITVECTOR_UDIV, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 ≤ w ∧ w < 4294967296 then
      let modulus := (2 : Int) ^ w.toNat
      some (.const (.bitVector w (if b = 0 then modulus - 1 else (a / b) % modulus)))
    else none
  | .BITVECTOR_UREM, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 ≤ w ∧ w < 4294967296 then
      some (.const (.bitVector w (if b = 0 then a else (a % b) % 2 ^ w.toNat)))
    else none
  | .BITVECTOR_ULT, [.const (.bitVector _ a), .const (.bitVector _ b)] => some (bool (decide (a < b)))
  | .BITVECTOR_SLT, [.const (.bitVector w a), .const (.bitVector u b)] =>
    if w = u ∧ 0 < w ∧ w < 4294967296 then some (bool (decide (signedBits w a < signedBits w b)))
    else none
  | .ITE, [.const (.boolean c), .const (.bitVector w a), .const (.bitVector u b)] =>
    some (.const (if c then .bitVector w a else .bitVector u b))
  | .BITVECTOR_UBV_TO_INT, [.const (.bitVector _ v)] => some (.const (.integer v))
  | .BITVECTOR_SBV_TO_INT, [.const (.bitVector w v)] =>
    if 0 ≤ w && w < 4294967296 then
      let i := if w = 0 then 0 else
        if (v / 2 ^ (w - 1).toNat) % 2 = 0 then v else v - 2 ^ w.toNat
      some (.const (.integer i))
    else none
  | _, _ => none

/-- The value of an operator `k` over the constants `cs`. -/
def valueOf : Kind → List Node → Option Node
  | .NOT, [.const (.boolean b)] => some (bool !b)
  | .EQUAL, [.const a, .const b] => if sameKind a b then some (bool (decide (a = b))) else none
  | .GEQ, [.const (.integer a), .const (.integer b)] => some (bool (decide (b ≤ a)))
  | .GEQ, [.const (.rational a), .const (.rational b)] => some (bool (decide (b ≤ a)))
  | .GT, [.const (.integer a), .const (.integer b)] => some (bool (decide (b < a)))
  | .GT, [.const (.rational a), .const (.rational b)] => some (bool (decide (b < a)))
  | .LT, [.const (.integer a), .const (.integer b)] => some (bool (decide (a < b)))
  | .LT, [.const (.rational a), .const (.rational b)] => some (bool (decide (a < b)))
  | .LEQ, [.const (.integer a), .const (.integer b)] => some (bool (decide (a ≤ b)))
  | .LEQ, [.const (.rational a), .const (.rational b)] => some (bool (decide (a ≤ b)))
  | .TO_REAL, [.const (.integer i)] => some (.const (.rational (i : Rat)))
  | .TO_REAL, [.const (.rational q)] => some (.const (.rational q))
  | .TO_INTEGER, [.const (.rational q)] => some (.const (.integer q.floor))
  | .IS_INTEGER, [.const (.rational q)] => some (bool (decide ((q.floor : Rat) = q)))
  | .NEG, [.const (.integer i)] => some (.const (.integer (-i)))
  | .NEG, [.const (.rational q)] => some (.const (.rational (-q)))
  | .INTS_DIVISION_TOTAL, [.const (.integer a), .const (.integer b)] => some (.const (.integer (a / b)))
  | .INTS_DIVISION, [.const (.integer a), .const (.integer b)] =>
    if b = 0 then none else some (.const (.integer (a / b)))
  | .INTS_MODULUS_TOTAL, [.const (.integer a), .const (.integer b)] => some (.const (.integer (a % b)))
  | .INTS_MODULUS, [.const (.integer a), .const (.integer b)] =>
    if b = 0 then none else some (.const (.integer (a % b)))
  | .SUB, [.const (.integer a), .const (.integer b)] => some (.const (.integer (a - b)))
  | .ABS, [.const (.integer i)] => some (.const (.integer (if i < 0 then -i else i)))
  | .ABS, [.const (.rational q)] => some (.const (.rational (if q < 0 then -q else q)))
  | .STRING_LENGTH, [.const (.string s)] => some (.const (.integer s.length))
  | .STRING_CONTAINS, [.const (.string s), .const (.string t)] =>
    some (bool (decide (0 ≤ Eo.native_str_indexof s t 0)))
  | .IMPLIES, [.const (.boolean a), .const (.boolean b)] => some (bool (!a || b))
  | .XOR, [.const (.boolean a), .const (.boolean b)] => some (bool (a != b))
  | .AND, cs@(_ :: _ :: _) => (foldBools (· && ·) true cs).map bool
  | .OR, cs@(_ :: _ :: _) => (foldBools (· || ·) false cs).map bool
  | .STRING_TO_CODE, [.const (.string s)] =>
    some (.const (.integer (if Eo.native_str_len s = 1 then SmtEval.native_str_to_code s else -1)))
  | .STRING_SUBSTR, [.const (.string s), .const (.integer i), .const (.integer k)] =>
    some (.const (.string (Eo.native_str_substr s i (i + k + -1 + -i + 1))))
  | .STRING_REPLACE, [.const (.string s), .const (.string t), .const (.string u)] =>
    let j := Eo.native_str_indexof s t 0
    let e := j + Eo.native_str_len t
    some (.const (.string (if j < 0 then s else
      Eo.native_str_concat (Eo.native_str_concat (Eo.native_str_substr s 0 (j + -1 + -0 + 1)) u)
        (Eo.native_str_substr s e (Eo.native_str_len s + -e + 1)))))
  | .STRING_INDEXOF, [.const (.string s), .const (.string t), .const (.integer i)] =>
    let l := Eo.native_str_len s
    let j := Eo.native_str_indexof (Eo.native_str_substr s i (l + -i + 1)) t 0
    some (.const (.integer (if i < 0 then -1 else if l < i then -1 else if j < 0 then j else i + j)))
  | .ADD, cs@(_ :: _ :: _) =>
    match ints cs with
    | some is => some (.const (.integer is.sum))
    | none => (rats cs).map fun qs => .const (.rational qs.sum)
  | .MULT, cs@(_ :: _ :: _) => (ints cs).map fun is => .const (.integer is.prod)
  | .STRING_CONCAT, cs@(_ :: _ :: _) => (strs cs).map fun ss => .const (.string ss.flatten)
  | .POW2, [.const (.integer i)] =>
    if i < 4294967296 then some (.const (.integer (if i < 0 then 0 else 2 ^ i.toNat))) else none
  | .INTS_LOG2, [.const (.integer i)] => some (.const (.integer i.toNat.log2))
  | .INTS_ISPOW2, [.const (.integer i)] =>
    if i.toNat.log2 < 4294967296 then some (bool (decide (i = 2 ^ i.toNat.log2))) else none
  | k, cs => (bvValue k cs).orElse fun _ => StringEval.valueOf k cs

/-- The value of `n`, an operator over constants. -/
def value : Node → Option Node
  | .app (.kind k) cs => valueOf k cs.toList
  | .app (.indexed k is) cs =>
    match k, is.toList, cs.toList with
    | .INT_TO_BITVECTOR, [w], [.const (.integer i)] =>
      if 0 ≤ w && w < 4294967296 then some (.const (.bitVector w (i % 2 ^ w.toNat))) else none
    | .BITVECTOR_EXTRACT, [hi, lo], [.const (.bitVector w v)] =>
      if 0 ≤ lo && lo ≤ hi && hi < w && w < 4294967296 then
        let width := hi - lo + 1
        some (.const (.bitVector width ((v / 2 ^ lo.toNat) % 2 ^ width.toNat)))
      else none
    | .BITVECTOR_ZERO_EXTEND, [i], [.const (.bitVector w v)] =>
      if 0 ≤ w ∧ 0 ≤ i ∧ w + i < 4294967296 then
        some (.const (.bitVector (w + i) (v % 2 ^ (w + i).toNat)))
      else none
    | .BITVECTOR_SIGN_EXTEND, [i], [.const (.bitVector w v)] =>
      if 0 < w ∧ 0 ≤ i ∧ w + i < 4294967296 then
        some (.const (.bitVector (w + i) (signedBits w v % 2 ^ (w + i).toNat)))
      else none
    | .BITVECTOR_REPEAT, [i], [x@(.const (.bitVector w _))] =>
      if 0 < w ∧ 0 ≤ i ∧ w * i < 4294967296 then
        (concatBits (List.replicate i.toNat x)).map fun (u, z) => .const (.bitVector u z)
      else none
    | _, _, _ => none
  | _ => none

/-- The side condition of a step from `n` to its value `m`: `m` is the value,
and `(= n m)` is well typed. -/
def Ok (n m : Node) : Prop := value n = some m ∧ (Node.eqNode n m).checkedBool = true

instance (n m : Node) : Decidable (Ok n m) := by unfold Ok; infer_instance

end Telos.EvalConst
