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

/-- `impl_native_str_indexof_rec` from the rest `u` of the string at `i`, which
it need not walk to again for each position. -/
def indexofFrom (t : List Nat) : (u : List Nat) → (i fuel : Nat) → Int
  | _, _, 0 => -1
  | u, i, fuel + 1 =>
    if native_string_prefix_eq t u then Int.ofNat i else indexofFrom t u.tail (i + 1) fuel

/-- `indexofFrom` with the sum `h` of the first `t.length` characters of `u`,
and the rest `v` after them. A match has the sum `T` of `t`, so other positions
are passed over at once: a search for `x…xy` in `x…x` is linear. -/
def indexofSum (t : List Nat) (T : Nat) : (u v : List Nat) → (h i fuel : Nat) → Int
  | _, _, _, _, 0 => -1
  | c :: u, d :: v, h, i, fuel + 1 =>
    if h == T && native_string_prefix_eq t (c :: u) then Int.ofNat i
    else indexofSum t T u v (h + d - c) (i + 1) fuel
  | u, _, _, i, fuel + 1 => indexofFrom t u i (fuel + 1)

theorem sum_of_prefix : (t u : List Nat) → native_string_prefix_eq t u = true →
    (u.take t.length).sum = t.sum
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [native_string_prefix_eq] at h
  | c :: t, d :: u, h => by
    simp only [native_string_prefix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1, sum_of_prefix t u h.2]

theorem sum_shift (c d : Nat) : (m : Nat) → (u v : List Nat) → (c :: u).drop m = d :: v →
    u.drop m = v ∧ ((c :: u).take m).sum + d = c + (u.take m).sum
  | 0, u, v, h => by simp at h; simp [h]
  | m + 1, u, v, h => by
    simp only [List.drop_succ_cons] at h
    have hm : m < u.length := by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at this
      omega
    rw [List.drop_eq_getElem_cons hm] at h
    simp only [List.cons.injEq] at h
    refine ⟨h.2, ?_⟩
    rw [List.take_succ_cons, List.take_succ_eq_append_getElem hm, h.1]
    simp [List.sum_append, Nat.add_assoc]

theorem indexofSum_eq (t : List Nat) (u : List Nat) (i fuel : Nat) :
    indexofSum t t.sum u (u.drop t.length) (u.take t.length).sum i fuel = indexofFrom t u i fuel := by
  induction fuel generalizing u i with
  | zero => cases u <;> simp [indexofSum, indexofFrom]
  | succ fuel ih =>
    cases u with
    | nil => simp [indexofSum]
    | cons c u =>
      cases hv : (c :: u).drop t.length with
      | nil => simp [indexofSum]
      | cons d v =>
        obtain ⟨h₁, h₂⟩ := sum_shift c d _ _ _ hv
        have h₃ : ((c :: u).take t.length).sum + d - c = (u.take t.length).sum := by omega
        rw [indexofSum, indexofFrom, h₃, ← h₁, ih]
        by_cases hp : native_string_prefix_eq t (c :: u) = true
        · simp [hp, sum_of_prefix _ _ hp]
        · simp [hp]

def indexofRecFast (s t : List Nat) (i fuel : Nat) : Int :=
  let u := s.drop i
  indexofSum t t.sum u (u.drop t.length) (u.take t.length).sum i fuel

@[csimp] theorem impl_native_str_indexof_rec_csimp :
    @impl_native_str_indexof_rec = @indexofRecFast := by
  funext s t i fuel
  unfold indexofRecFast
  rw [indexofSum_eq]
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih => rw [impl_native_str_indexof_rec, indexofFrom, List.tail_drop, ih]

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
