/-!
# Literal operations shared by the node evaluator and the checker

The evaluator uses these functions directly. The compiler equalities in
`LogosNative` and `Native.LogosStrings` identify them with the corresponding
SMT and CPC primitives when building the checker.
-/

namespace Telos.LogosNative

/-! ## Bit-vectors -/

def native_zeq (x y : Int) : Bool := decide (x = y)

def native_zexp_total (x y : Int) : Int := if y < 0 then 0 else x ^ y.toNat

def native_int_pow2 (n : Int) : Int := native_zexp_total 2 n

def native_piand (w x y : Int) : Int :=
  ((BitVec.ofInt (Int.toNat w) x) &&& (BitVec.ofInt (Int.toNat w) y)).toInt

def impl_native_pior (w x y : Int) : Int :=
  ((BitVec.ofInt (Int.toNat w) x) ||| (BitVec.ofInt (Int.toNat w) y)).toInt

def impl_native_pixor (w x y : Int) : Int :=
  ((BitVec.ofInt (Int.toNat w) x) ^^^ (BitVec.ofInt (Int.toNat w) y)).toInt

def native_binary_and (w n1 n2 : Int) : Int := if native_zeq w 0 then 0 else native_piand w n1 n2

def native_binary_or (w n1 n2 : Int) : Int := if native_zeq w 0 then 0 else impl_native_pior w n1 n2

def native_binary_xor (w n1 n2 : Int) : Int := if native_zeq w 0 then 0 else impl_native_pixor w n1 n2

def native_binary_not (w n : Int) : Int := native_int_pow2 w + -(n + 1)

def native_binary_concat (_w1 n1 w2 n2 : Int) : Int := n1 * native_int_pow2 w2 + n2

/-! ## Strings -/

def native_string_lit (s : String) : List Nat := s.toList.map Char.toNat

def native_char_valid (c : Nat) : Bool := decide ((c : Int) ≤ 196607)

def native_string_valid (s : List Nat) : Bool := s.all native_char_valid

def native_str_to_code (s : List Nat) : Int :=
  match s with
  | [c] => if native_char_valid c then Int.ofNat c else -1
  | _ => -1

def native_str_from_code (i : Int) : List Nat :=
  if (0 <= i && (native_char_valid (Int.toNat i))) then [Int.toNat i] else native_string_lit ""

def native_string_prefix_eq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c :: cs, d :: ds => decide (c = d) && native_string_prefix_eq cs ds

def native_str_len (x : List Nat) : Int := Int.ofNat x.length

def native_str_concat (x y : List Nat) : List Nat := x ++ y

def native_str_substr (s : List Nat) (i n : Int) : List Nat :=
  let len : Int := native_str_len s
  if i < 0 || n <= 0 || i >= len then
    []
  else
    let start : Nat := Int.toNat i
    let take : Nat := Int.toNat (min n (len - i))
    (s.drop start).take take

def impl_native_str_indexof_rec (s t : List Nat) (i fuel : Nat) : Int :=
  match fuel with
  | 0 => -1
  | fuel + 1 =>
      if native_string_prefix_eq t (s.drop i) then
        Int.ofNat i
      else
        impl_native_str_indexof_rec s t (i + 1) fuel

def native_str_indexof (s t : List Nat) (i : Int) : Int :=
  if i < 0 then
    -1
  else
    let sLen := Int.toNat (native_str_len s)
    let start := Int.toNat i
    let tLen := Int.toNat (native_str_len t)
    if _h : start + tLen <= sLen then
      impl_native_str_indexof_rec s t start (sLen - (start + tLen) + 1)
    else
      -1

end Telos.LogosNative
