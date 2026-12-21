import Telos.Core.Native.StringEval
import Telos.Core.Native.LogosStrings
import TelosProofs.Core.Theory.Strings.WordChain

/-! The character lists used by CPC give the same values as the node evaluator. -/

open Eo SmtEval

namespace Telos.StringEval

open Node Template AciProof QuantBinderProof WordChain

private theorem charEq (a b : Nat) :
    __eo_eq (.String [a]) (.String [b]) = .Boolean (decide (a = b)) := by
  simp [__eo_eq, native_teq, eq_comm]

private theorem collect (a : Nat) (s : List Nat) :
    __str_collect (ofWord (a :: s)) = eoApp2 .str_concat (.String (a :: s)) (.String []) := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih =>
    change __str_collect (.Apply (.Apply (.UOp .str_concat) (.String [a])) (ofWord (b :: s))) = _
    rw [__str_collect, ih b]
    rfl

private theorem collectWord (s : List Nat) :
    __eo_list_singleton_elim (.UOp .str_concat) (__str_collect (ofWord s)) = .String s := by
  cases s with
  | nil => rfl
  | cons a s => rw [collect]; rfl

private theorem evalLeq (s t : List Nat) :
    __str_leq_eval_rec (ofWord s) (ofWord t) = .Boolean (leq s t) := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons a s ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      change __str_leq_eval_rec (.Apply (.Apply (.UOp .str_concat) (.String [a])) (ofWord s))
        (.Apply (.Apply (.UOp .str_concat) (.String [b])) (ofWord t)) = _
      rw [__str_leq_eval_rec, charEq, ih, leq]
      split <;> simp_all only [decide_true, decide_false,
        eo_ite_true, eo_ite_false]
      rfl

private theorem evalDigits (s : List Nat) (p n : Int) :
    __str_to_int_eval_rec (ofWord s) (.Numeral p) (.Numeral n) = .Numeral (readDigits s p n) := by
  induction s generalizing p n with
  | nil => rfl
  | cons a s ih =>
    let d := native_str_to_code [a] - 48
    change __eo_ite (.Boolean (decide (d < 10) && !decide (d < 0)))
      (__str_to_int_eval_rec (ofWord s) (.Numeral (p * 10)) (.Numeral (d * p + n))) (.Numeral (-1)) = _
    have hd : (decide (d < 10) && !decide (d < 0)) = decide (0 ≤ d ∧ d < 10) := by
      by_cases h : d < 0 <;> simp [h, le_of_not_gt, not_le_of_gt]
    rw [hd, ih, readDigits, ← LogosNative.native_str_to_code_csimp]
    by_cases h : 0 ≤ d ∧ d < 10
    · rw [decide_eq_true h, eo_ite_true, ite_eq_left h]
    · rw [decide_eq_false h, eo_ite_false, ite_eq_right h]

private theorem flatPrefix (s t : List Nat) :
    __str_is_prefix_flat (ofWord s) (ofWord t) = .Boolean (t.isPrefixOf s) := by
  induction s generalizing t with
  | nil => cases t <;> rfl
  | cons a s ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      change __str_is_prefix_flat (.Apply (.Apply (.UOp .str_concat) (.String [a])) (ofWord s))
        (.Apply (.Apply (.UOp .str_concat) (.String [b])) (ofWord t)) = _
      rw [__str_is_prefix_flat, charEq, ih]
      by_cases h : a = b
      · subst b; simp [List.isPrefixOf, eo_ite_true]
      · rw [decide_eq_false h, eo_ite_false]
        simp [List.isPrefixOf, Ne.symm h, __eo_l_1___str_is_prefix_flat]

private theorem evalReplace (s t u : List Nat) (skip : Int) :
    __str_eval_replace_all_rec (ofWord s) (ofWord t) (.String u) (.Numeral skip) (.Numeral t.length) =
      .String (replace t u s skip) := by
  induction s generalizing skip with
  | nil =>
    rw [show ofWord [] = Term.String [] from rfl,
      __str_eval_replace_all_rec.eq_5 _ _ _ _ (word_ne t) (by simp) (by simp) (by simp)]
    rfl
  | cons a s ih =>
    change __str_eval_replace_all_rec (.Apply (.Apply (.UOp .str_concat) (.String [a])) (ofWord s))
      (ofWord t) (.String u) (.Numeral skip) (.Numeral t.length) = _
    by_cases h : skip = 0
    · subst skip
      rw [__str_eval_replace_all_rec.eq_6 _ _ _ _ _ (word_ne t) (by simp) (by simp)]
      change __eo_ite (__str_is_prefix_flat (ofWord (a :: s)) (ofWord t)) _ _ = _
      rw [flatPrefix, show __eo_add (.Numeral t.length) (.Numeral (-1)) =
        Term.Numeral (t.length - 1 : Int) from rfl, ih, ih, replace, ite_eq_left rfl]
      cases t.isPrefixOf (a :: s) <;> rfl
    · rw [__str_eval_replace_all_rec.eq_7 _ _ _ _ _ _ (word_ne t) (by simp) (by simp) (by simp [h]) (by simp)]
      rw [show __eo_add (.Numeral skip) (.Numeral (-1)) = Term.Numeral (skip - 1) from rfl,
        ih, replace, ite_eq_right h]

/-- CPC uses the decimal logarithm as the last index of the digit list. -/
private theorem decimalLength (fuel n : Nat) (acc : List Nat) (h : n ≤ fuel) :
    (decimal n acc).length = impl_native_int_log_rec 10 fuel n + 1 + acc.length := by
  induction fuel generalizing n acc with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [decimal, impl_native_int_log_rec]
    simp [Nat.add_comm]
  | succ fuel ih =>
    rw [decimal, impl_native_int_log_rec]
    split
    · simp [Nat.add_comm]
    · rw [ih (n / 10) _ (by omega), List.length_cons]; omega

private theorem writeDigit (n : Nat) :
    __eo_to_str (__eo_add (.Numeral 48) (__eo_zmod (.Numeral n) (.Numeral 10))) =
      .String [48 + n % 10] := by
  change __eo_to_str (.Numeral (48 + (n : Int) % 10)) = _
  have hc : 48 + (n : Int) % 10 = ((48 + n % 10 : Nat) : Int) := by simp
  rw [hc]
  generalize he : 48 + n % 10 = k
  have h : (k : Int) ≤ native_z_max_code_point := by unfold native_z_max_code_point; omega
  simp [__eo_to_str, native_ite, native_and, native_zleq, native_str_from_code, native_char_valid, h]

private theorem decimalStep (n i k : Nat) (acc : List Nat) (hn : n ≠ 0) :
    __str_from_int_eval_rec (indices i (k + 1)) (.Numeral n) (.String acc) =
      __str_from_int_eval_rec (indices (i + 1) k) (.Numeral (n / 10 : Nat))
        (.String ((48 + n % 10) :: acc)) := by
  simp only [indices, List.range'_succ, List.map_cons, chain_cons]
  rw [__str_from_int_eval_rec.eq_5 _ _ _ _ (by simp) (by simp [hn]) (by simp), writeDigit]
  rw [Int.natCast_ediv]
  rfl

private theorem evalDecimal (fuel n i : Nat) (acc : List Nat) (h : n ≤ fuel) (hz : n = 0 → acc = []) :
    __str_from_int_eval_rec (indices i (impl_native_int_log_rec 10 fuel n + 1)) (.Numeral n) (.String acc) =
      .String (decimal n acc) := by
  induction fuel generalizing n i acc with
  | zero =>
    obtain rfl : n = 0 := by omega
    rw [hz rfl, decimal]; rfl
  | succ fuel ih =>
    rw [impl_native_int_log_rec, decimal]
    split
    next hlt =>
      by_cases hn : n = 0
      · subst n; rw [hz rfl]; rfl
      · rw [decimalStep _ _ _ _ hn, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
        rfl
    next hge =>
      have hn : 10 ≤ n := Nat.le_of_not_gt hge
      rw [decimalStep n i _ acc (by omega), Nat.add_comm 1,
        ih (n / 10) (i + 1) _ (by omega) (by omega)]

private theorem evalFromInt (n : Nat) (hl : (decimal n []).length < 4294967296) :
    __run_evaluate (.Apply (.UOp .str_from_int) (.Numeral n)) = .String (decimal n []) := by
  let k := impl_native_int_log_rec 10 n n + 1
  have hk : (k : Int) < 4294967296 := by
    rw [decimalLength n n [] (by omega), List.length_nil] at hl
    unfold k; omega
  have he : native_int_log 10 n + 1 = (k : Int) := by
    cases n with
    | zero => rfl
    | succ n => simp [native_int_log, k]
  change __eo_ite (.Boolean (decide ((n : Int) < 0))) (.String []) _ = _
  rw [decide_eq_false (by omega), eo_ite_false]
  change __str_from_int_eval_rec (__eo_requires (__eo_is_neg (.Numeral (native_int_log 10 n + 1)))
    (.Boolean false) (__iota_rec (__eo_list_repeat _ _ (.Numeral (native_int_log 10 n + 1))) _)) _ _ = _
  rw [he, show __eo_is_neg (.Numeral k) = .Boolean false from
    congrArg Term.Boolean (decide_eq_false (by omega : ¬ (k : Int) < 0)), requires_self (by simp)]
  rw [ReLoop.listRepeat (x := .Numeral 0) (e := .Apply (.UOp ._at__at_TypedList_nil) (.UOp .Int))
    (by simp) rfl ReLoop.intsList (by omega) hk, Int.toNat_natCast]
  exact (congrArg (fun is => __str_from_int_eval_rec is (.Numeral n) (.String [])) (WordChain.iota 0 k)).trans
    (evalDecimal n n 0 [] (by omega) (fun _ => rfl))

private theorem spine3 {k : Kind} {op : UserOp} (h : k.eoShape = .spine (Term.UOp op) (.exactly 3))
    (a b c : Node) :
    (Node.app (.kind k) #[a, b, c]).toEo =
      .Apply (.Apply (.Apply (.UOp op) a.toEo) b.toEo) c.toEo := by
  rw [Node.toEo_app]; simp [Op.eoShape, h, AppShape.toEo, Arity.accepts]

private theorem literal (s : List Nat) : (Node.const (.string s)).toEo = .String s := by
  rw [Node.toEo]; rfl

private theorem evalStr (s : List Nat) : __run_evaluate (.String s) = .String s := by
  simp [__run_evaluate]

private theorem isStr (s : List Nat) : __eo_is_str (.String s) = .Boolean true := rfl

private theorem andTrue : __eo_and (.Boolean true) (.Boolean true) = .Boolean true := rfl

private theorem toStr (n : Nat) (h : (n : Int) ≤ native_z_max_code_point) :
    __eo_to_str (.Numeral n) = .String [n] := by
  simp [__eo_to_str, native_ite, native_and, native_zleq, native_str_from_code, native_char_valid, h]

private theorem evalConvert (lower : Bool) (s : List Nat) (h : native_string_valid s) :
    __str_case_conv_rec (ofWord s) (.Boolean lower) = .String (s.map (convert lower)) := by
  induction s with
  | nil => cases lower <;> rfl
  | cons a s ih =>
    simp only [native_string_valid, List.all_cons, Bool.and_eq_true] at h
    have hc : __eo_to_z (.String [a]) = .Numeral a := by
      simp [__eo_to_z, native_str_to_code, h.1]; rfl
    have ha := of_decide_eq_true (show decide ((a : Int) ≤ native_z_max_code_point) from h.1)
    have hb : ((convert lower a : Nat) : Int) ≤ native_z_max_code_point := by
      unfold native_z_max_code_point at *
      unfold convert
      split_ifs <;> omega
    have he := toStr _ hb
    change __str_case_conv_rec (.Apply (.Apply (.UOp .str_concat) (.String [a])) (ofWord s)) _ = _
    cases lower <;> rw [__str_case_conv_rec, hc, ih h.2, List.map_cons]
    · have e : __eo_add (.Numeral a) (__eo_ite (__eo_and (__eo_gt (.Numeral 123) (.Numeral a))
          (__eo_gt (.Numeral a) (.Numeral 96))) (.Numeral (-32)) (.Numeral 0)) =
          .Numeral (convert false a) := by
        simp [__eo_gt, __eo_and, native_and, native_zlt, __eo_ite, native_ite, native_teq, convert]
        split_ifs <;> simp [__eo_add, native_zplus] <;> try omega
        change (a : Int) + -32 = ((a - 32 : Nat) : Int)
        omega
      rw [e, he]; rfl
    · have e : __eo_add (.Numeral a) (__eo_ite (__eo_and (__eo_gt (.Numeral 91) (.Numeral a))
          (__eo_gt (.Numeral a) (.Numeral 64))) (.Numeral 32) (.Numeral 0)) =
          .Numeral (convert true a) := by
        simp [__eo_gt, __eo_and, native_and, native_zlt, __eo_ite, native_ite, native_teq, convert]
        split_ifs <;> simp [__eo_add, native_zplus] <;> omega
      rw [e, he]; rfl

private theorem evalFromCode (i : Int) :
    __run_evaluate (.Apply (.UOp .str_from_code) (.Numeral i)) = .String (native_str_from_code i) := by
  rw [__run_evaluate, show __run_evaluate (.Numeral i) = .Numeral i by simp [__run_evaluate],
    show __eo_is_z (.Numeral i) = .Boolean true from rfl, eo_ite_true, eo_ite_true]
  simp [__eo_eq, native_teq, __eo_gt, native_zlt, __eo_ite, __eo_not, __eo_is_neg, __eo_to_str,
    native_ite, native_not, native_and, native_zleq, native_str_from_code, native_char_valid, native_string_lit]
  by_cases hlo : i < 0
  · have hhi : i < native_z_max_code_point := lt_trans hlo (by decide)
    simp [hlo, not_le_of_gt hlo, hhi, ne_of_lt hhi]
  by_cases heq : i = native_z_max_code_point
  · subst i; decide
  by_cases hhi : i < native_z_max_code_point
  · simp [heq, hhi, hlo, le_of_not_gt hlo, le_of_lt hhi]
  · have hgt : native_z_max_code_point < i := lt_of_le_of_ne (le_of_not_gt hhi) (Ne.symm heq)
    simp [heq, hhi, not_le_of_gt hgt]

private theorem evalUpdate (s t : List Nat) (i : Int) :
    __run_evaluate (.Apply (.Apply (.Apply (.UOp .str_update) (.String s)) (.Numeral i)) (.String t)) =
      .String (update s i t) := by
  rw [__run_evaluate, evalStr, evalStr,
    show __run_evaluate (.Numeral i) = .Numeral i by simp [__run_evaluate]]
  have e (l : Int) : -i + l + -1 + -0 + 1 = l - i := by omega
  have f : i + -1 + -0 + 1 = i := by omega
  simp only [__eo_len, __eo_gt, native_zlt, __eo_or, native_or, __eo_neg, native_zneg, __eo_add,
    native_zplus, __eo_extract, __eo_concat, native_str_concat, e, f, update,
    ← LogosNative.native_str_len_csimp, ← LogosNative.native_str_substr_csimp]
  by_cases h : i < 0 <;> by_cases hl : native_str_len s < i <;>
    simp [h, hl, eo_ite_true, eo_ite_false, sub_eq_add_neg]

theorem value_eval {k : Kind} {cs : List Node} {m : Node} (hv : valueOf k cs = some m) :
    __run_evaluate (Node.app (.kind k) ⟨cs⟩).toEo = m.toEo := by
  unfold valueOf at hv
  split at hv
  · simp only [← LogosNative.native_str_len_csimp, ← LogosNative.native_str_substr_csimp] at hv
    obtain rfl := Option.some.inj hv
    rw [toEo_spine2 rfl]
    simp [__run_evaluate, __eo_extract, __eo_len, __eo_add, __eo_eq, native_teq, native_zplus,
      native_zneg, eq_comm, Node.toEo, Const.toEo]
    rfl
  · rename_i s t
    simp only [← LogosNative.native_str_len_csimp, ← LogosNative.native_str_substr_csimp] at hv
    obtain rfl := Option.some.inj hv
    rw [toEo_spine2 rfl]
    have he (a b : Int) : a + -1 + -(a + -b) + 1 = b := by omega
    simp only [__run_evaluate, __eo_extract, __eo_len, __eo_add, __eo_neg, __eo_eq, native_teq,
      native_zplus, native_zneg, Node.toEo, Const.toEo, he]
    simp [eq_comm, sub_eq_add_neg]
  · rename_i s
    split at hv
    next h =>
      obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl, literal, literal, __run_evaluate]
      rw [evalStr, isStr, eo_ite_true]
      rw [flatten s (by omega), rev, collectWord]
    next => cases hv
  · rename_i s t
    split at hv
    next h =>
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl, literal, literal, __run_evaluate]
      rw [evalStr, evalStr, isStr, isStr, andTrue, eo_ite_true]
      rw [flatten s (by omega), flatten t (by omega), evalLeq, Node.toEo]; rfl
    next => cases hv
  · rename_i s
    split at hv
    next h =>
      obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl, literal, __run_evaluate]
      rw [evalStr, isStr, eo_ite_true]
      rw [flatten s (by omega), rev, evalDigits, Node.toEo]
      cases s <;> rfl
    next => cases hv
  · rename_i i
    dsimp only at hv
    split at hv
    next hn =>
      obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl, literal, Node.toEo, Const.toEo, __run_evaluate,
        show __run_evaluate (.Numeral i) = .Numeral i by simp [__run_evaluate],
        show __eo_is_z (.Numeral i) = .Boolean true from rfl, eo_ite_true,
        show __eo_is_neg (.Numeral i) = .Boolean (decide (i < 0)) from rfl,
        decide_eq_true hn, eo_ite_true]
    next hn =>
      split at hv
      next h =>
        obtain rfl := Option.some.inj hv
        rw [toEo_spine1 rfl, literal, Node.toEo, Const.toEo]
        have e := evalFromInt i.toNat h
        rw [Int.toNat_of_nonneg (le_of_not_gt hn)] at e
        exact e
      next => cases hv
  · rename_i s t u
    split at hv
    next h =>
      obtain rfl := Option.some.inj hv
      rw [spine3 rfl, literal, literal, literal, literal, __run_evaluate]
      rw [evalStr, evalStr, evalStr, isStr, isStr, isStr, andTrue, andTrue, eo_ite_true,
        show __eo_len (.String t) = .Numeral t.length from rfl]
      rw [flatten s (by omega), flatten t (by omega), evalReplace]
      cases t <;> rfl
    next => cases hv
  · rename_i s
    split at hv
    next h =>
      obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl, literal, literal, __run_evaluate, evalStr, isStr, eo_ite_true,
        flatten s (by omega), evalConvert true s h.2]
    next => cases hv
  · rename_i s
    split at hv
    next h =>
      obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl, literal, literal, __run_evaluate, evalStr, isStr, eo_ite_true,
        flatten s (by omega), evalConvert false s h.2]
    next => cases hv
  · obtain rfl := Option.some.inj hv
    rw [toEo_spine1 rfl, literal, Node.toEo, Const.toEo]
    exact evalFromCode _
  · obtain rfl := Option.some.inj hv
    rw [spine3 rfl, literal, literal, literal, Node.toEo, Const.toEo]
    exact evalUpdate _ _ _
  · cases hv

end Telos.StringEval
