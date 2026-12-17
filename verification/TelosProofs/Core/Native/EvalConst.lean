import TelosProofs.Core.Template
import TelosProofs.Core.AciConcat
import TelosProofs.Core.Theory.Bv.Eval
import TelosProofs.Core.Native.StringEval
import Telos.Core.Native.EvalConst

/-!
# Evaluation of an operator over constants is a CPC step

`evalConst_provesEq`: under `EvalConst.Ok n m` (`Telos/Core/Native/EvalConst.lean`),
the step `(evaluate n)` is accepted by Logos's checker and proves `(= n m)`.
The core is `value_eval`: Logos's evaluator `__run_evaluate` takes the
translation of `n` to that of its value `m`, one case per operator.
-/

open Eo Smtm SmtEval

namespace Telos

namespace EvalConstProof

open Template
open EvalConst

/-! ## Logos's evaluator on constants and sums -/

theorem run_numeral (i : Int) : __run_evaluate (Term.Numeral i) = Term.Numeral i := by
  simp [__run_evaluate]
theorem run_rational (q : Rat) : __run_evaluate (Term.Rational q) = Term.Rational q := by
  simp [__run_evaluate]
theorem run_string (s : List Nat) : __run_evaluate (Term.String s) = Term.String s := by
  simp [__run_evaluate]
theorem run_boolean (b : Bool) : __run_evaluate (Term.Boolean b) = Term.Boolean b := by
  simp [__run_evaluate]

open Node in
theorem bitwidth [LogosFacts] {b : Node} {w : Nat} (hb : b.smtType = .BitVec w) :
    __bv_bitwidth (__eo_typeof b.toEo) = .Numeral (w : Int) := by
  have hbT : termTy b.toEo = .BitVec w := hb
  let width : Term := .Apply (.UOp .BitVec) (.Numeral (w : Int))
  have hwidth : __eo_to_smt_type width = .BitVec w := by
    simp [width, __eo_to_smt_type, native_zleq, SmtEval.native_zleq, native_ite, native_int_to_nat]
  have hEoTy : __eo_typeof b.toEo = width :=
    LogosFacts.eo_typeof_of_smt _ _ (by rw [← termTy, hbT]; simp)
      (by rw [hwidth]; simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        SmtEval.native_and]) (by rw [hwidth]; exact hbT)
  rw [hEoTy]; rfl

private theorem run_binary (w v : Int) : __run_evaluate (.Binary w v) = .Binary w v := by
  simp [__run_evaluate]

set_option linter.unusedSimpArgs false in
private theorem run_signed_binary (w v : Int) (hw : 0 ≤ w) (hbound : w < 4294967296) :
    __run_evaluate (.Apply (.UOp .sbv_to_int) (.Binary w v)) =
      .Numeral (if w = 0 then 0 else
        if (v / 2 ^ (w - 1).toNat) % 2 = 0 then v else v - 2 ^ w.toNat) := by
  have hwidth : __bv_bitwidth (__eo_typeof (.Binary w v)) = .Numeral w := by
    rw [__eo_typeof]; rfl
  rw [__run_evaluate, run_binary, hwidth]
  by_cases hzero : w = 0
  · simp [hzero, __eo_eq, __eo_ite, native_ite, native_teq]
  have hn : ¬ w < 0 := by omega
  have hsmall : ¬ w < 1 := by omega
  have hzero' : 0 ≠ w := Ne.symm hzero
  have hextract :
      __eo_extract (.Binary w v) (.Numeral (w + -1)) (.Numeral (w + -1)) =
        .Binary 1 ((v / 2 ^ (w - 1).toNat) % 2) := by
    simp [__eo_extract, __eo_mk_binary, native_ite, native_or, native_zlt, native_zleq,
      native_zplus, native_zneg, native_binary_extract, native_div_total, native_int_pow2,
      native_zexp_total, native_mod_total, sub_eq_add_neg, hsmall]
  have hpow : __eo_pow (.Numeral 2) (.Numeral w) = .Numeral ((2 : Int) ^ w.toNat) := by
    simp [__eo_pow, native_and, native_zlt, native_zleq, hw, hbound, native_ite, native_zexp_total]
  have hb : __eo_eq (__eo_extract (.Binary w v) (.Numeral (w + -1)) (.Numeral (w + -1)))
      (.Binary 1 0) = .Boolean (decide ((v / 2 ^ (w - 1).toNat) % 2 = 0)) := by
    rw [hextract]
    simp [__eo_eq, native_teq, eq_comm (a := (0 : Int))]
  simp only [__eo_add.eq_1, native_zplus, hb]
  by_cases hsign : (v / 2 ^ (w - 1).toNat) % 2 = 0 <;>
    simp only [sub_eq_add_neg] at hsign <;>
    simp [__eo_eq, __eo_ite, native_ite, native_teq, hzero, __eo_to_z, __eo_add, native_zplus,
      __eo_neg, native_zneg, hpow, __eo_is_z, __eo_is_z_internal, __eo_is_neg, native_not,
      native_and, native_zlt, hn, hzero', sub_eq_add_neg, hsign]

theorem run_sum : ∀ is : List Int,
    __run_evaluate (eoRightAssocNil .plus (Term.Numeral 0) (is.map Term.Numeral)) = Term.Numeral is.sum
  | [] => by simp [eoRightAssocNil, run_numeral]
  | i :: is => by
    simp only [List.map_cons, eoRightAssocNil, eoApp2]
    rw [__run_evaluate, run_numeral, run_sum is]
    simp [__eo_add, native_zplus]

private theorem run_prod : ∀ is : List Int,
    __run_evaluate (eoRightAssocNil .mult (Term.Numeral 1) (is.map Term.Numeral)) = Term.Numeral is.prod
  | [] => by simp [eoRightAssocNil, run_numeral]
  | i :: is => by
    simp only [List.map_cons, eoRightAssocNil, eoApp2]
    rw [__run_evaluate, run_numeral, run_prod is]
    simp [__eo_mul, native_zmult]

theorem run_qsum : ∀ qs : List Rat,
    __run_evaluate (eoRightAssocNil .plus (Term.Rational (native_mk_rational 0 1)) (qs.map Term.Rational)) =
      Term.Rational qs.sum
  | [] => by simp [eoRightAssocNil, run_rational, native_mk_rational]
  | q :: qs => by
    simp only [List.map_cons, eoRightAssocNil, eoApp2]
    rw [__run_evaluate, run_rational, run_qsum qs]
    simp [__eo_add, native_qplus]

theorem run_cat : ∀ ss : List (List Nat),
    __run_evaluate (eoRightAssocNil .str_concat (Term.String []) (ss.map Term.String)) = Term.String ss.flatten
  | [] => by simp [eoRightAssocNil, run_string]
  | s :: ss => by
    simp only [List.map_cons, eoRightAssocNil, eoApp2]
    rw [__run_evaluate, run_string, run_cat ss]
    simp [__eo_concat, native_str_concat]

private theorem run_foldBools {cs : List Node} {v nil : Bool} {f : Bool → Bool → Bool} (op : UserOp)
    (hstep : ∀ a b t, __run_evaluate t = .Boolean b →
      __run_evaluate (eoApp2 op (.Boolean a) t) = .Boolean (f a b))
    (h : foldBools f nil cs = some v) :
    __run_evaluate (eoRightAssocNil op (.Boolean nil) (cs.map Node.toEo)) = .Boolean v := by
  induction cs generalizing v with
  | nil => simp [foldBools] at h; subst v; exact run_boolean _
  | cons c cs ih =>
    unfold foldBools at h
    split at h
    · rename_i he; cases he
    · rename_i he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.map_cons, eoRightAssocNil, Node.toEo, Const.toEo]
      exact hstep _ _ _ (ih hb)
    · cases h

private theorem run_foldBits {cs : List Node} {v nil : Int} {w : Nat} {f : Int → Int → Int → Int}
    (op : UserOp) (hstep : ∀ a b t, __run_evaluate t = .Binary w b →
      __run_evaluate (eoApp2 op (.Binary w a) t) = .Binary w (f w a b % 2 ^ w))
    (h : foldBits f w nil cs = some v) :
    __run_evaluate (eoRightAssocNil op (.Binary w nil) (cs.map Node.toEo)) = .Binary w v := by
  induction cs generalizing v with
  | nil => simp [foldBits] at h; subst v; exact run_binary _ _
  | cons c cs ih =>
    unfold foldBits at h
    split at h
    · rename_i he; cases he
    · rename_i he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      split at h
      · rename_i hw
        subst hw
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [List.map_cons, eoRightAssocNil, Node.toEo, Const.toEo]
        exact hstep _ _ _ (ih hb)
      · cases h
    · cases h

private theorem run_bitChain {k : Kind} {cs : List Node} {m : Node} {nil : Nat → Int}
    {f : Int → Int → Int → Int} (op : UserOp) (hk : k.eoShape = .rightAssocNil op .typed)
    (hnil : ∀ w : Nat, typedNilOfType op (.BitVec w) = .Binary w (nil w))
    (hstep : ∀ (w : Nat) a b t, __run_evaluate t = .Binary w b →
      __run_evaluate (eoApp2 op (.Binary w a) t) = .Binary w (f w a b % 2 ^ w))
    (h : bitChain f nil cs = some m) :
    __run_evaluate (Node.app (.kind k) cs.toArray).toEo = m.toEo := by
  match cs with
  | x :: y :: rest =>
    simp only [bitChain] at h
    split at h
    · rename_i w hw
      split at h
      · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [BvEval.toEo_chain _ (by simp) hk, Node.typedNil_eq, Node.termTy_toEo]
        rw [Node.smtTypeF_eq] at hw
        change __run_evaluate (eoRightAssocNil op (typedNilOfType op x.smtType)
          ((x :: y :: rest).map Node.toEo)) = _
        rw [hw, hnil]
        simpa only [Node.toEo, Const.toEo] using run_foldBits op (hstep w) hv
      · cases h
    · cases h
  | [] | [_] => simp [bitChain] at h

private theorem binary_width (w v : Int) : __bv_bitwidth (__eo_typeof (.Binary w v)) = .Numeral w := by
  rw [__eo_typeof]; rfl

private theorem to_bin (w v : Int) (hw : 0 ≤ w) (hb : w < 4294967296) :
    __eo_to_bin (.Numeral w) (.Numeral v) = .Binary w (v % 2 ^ w.toNat) := by
  simp [__eo_to_bin, __eo_mk_binary, native_ite, native_and, native_zleq, native_zlt,
    hw, hb, not_lt.mpr hw, native_int_pow2, native_zexp_total, native_mod_total]

private theorem log2_eq (i : Int) : native_int_log 2 i = (i.toNat.log2 : Int) := by
  have aux (fuel n : Nat) (h : n ≤ fuel) : impl_native_int_log_rec 2 fuel n = n.log2 := by
    induction fuel generalizing n with
    | zero => simp only [show n = 0 by omega]; rfl
    | succ fuel ih =>
      rw [impl_native_int_log_rec, Nat.log2_def]
      by_cases hn : 2 ≤ n
      · simp only [hn, not_lt.mpr hn, ↓reduceIte]
        rw [ih _ (by omega), Nat.add_comm]
      · simp [hn, lt_of_not_ge hn]
  simp only [native_int_log, show (2 : Int).toNat = 2 by rfl]
  by_cases h : i.toNat = 0
  · simp [h, Nat.log2_zero]
  · simp [h, aux _ _ (Nat.le_refl _)]

private theorem pow_numeral (i : Int) (hi : 0 ≤ i) (hb : i < 4294967296) :
    __eo_pow (.Numeral 2) (.Numeral i) = .Numeral (2 ^ i.toNat) := by
  simp [__eo_pow, native_zleq, native_zlt, native_ite, native_and, native_zexp_total,
    hi, hb, not_lt.mpr hi]

private theorem run_ispow2 (i : Int) (k : Nat) (hk : native_int_log 2 i = k) (hb : k < 4294967296) :
    __run_evaluate (.Apply (.UOp .int_ispow2) (.Numeral i)) = .Boolean (decide (i = 2 ^ k)) := by
  rw [__run_evaluate, run_numeral]
  have hz : __eo_is_z (.Numeral i) = .Boolean true := by
    simp [__eo_is_z, __eo_is_z_internal, native_teq, native_and, native_not]
  rw [hz]
  by_cases h : i < 0
  · have hn : i ≠ 2 ^ k := ne_of_lt (lt_trans h (by positivity))
    simp [__eo_is_neg, __eo_ite, native_teq, native_zlt, native_ite, h, hn]
  · have hp : __eo_pow (.Numeral 2) (.Numeral k) = .Numeral (2 ^ k) := by
      rw [pow_numeral _ (by omega) (by omega), Int.toNat_natCast]
    rw [__eo_log, hk]
    simp [__eo_is_neg, __eo_ite, native_teq, native_zlt, native_ite, h, hp, __eo_eq, eq_comm]

private def pow2Term (i : Term) :=
  __eo_ite (__eo_is_z i) (__eo_ite (__eo_is_neg i) (.Numeral 0) (__eo_pow (.Numeral 2) i))
    (__eo_mk_apply (.UOp .int_pow2) i)

private theorem pow2_numeral (i : Int) (hi : 0 ≤ i) (hb : i < 4294967296) :
    pow2Term (.Numeral i) = .Numeral (2 ^ i.toNat) := by
  simp [pow2Term, pow_numeral i hi hb, __eo_ite, __eo_is_neg, __eo_is_z, __eo_is_z_internal,
    native_teq, native_not, native_ite, native_zlt, native_and, not_lt.mpr hi]

/-- The signed expression common to CPC's sign extension and comparison. -/
private def signedTerm (w v : Int) : Term :=
  let x := Term.Binary w v
  let low := __eo_to_z (__eo_extract x (.Numeral 0) (__eo_add (.Numeral w) (.Numeral (-2))))
  let i := __eo_add (.Numeral w) (.Numeral (-1))
  __eo_ite (__eo_eq (__eo_extract x i i) (.Binary 1 1)) (__eo_add (__eo_neg (pow2Term i)) low) low

set_option linter.unusedSimpArgs false in
private theorem signedTerm_eq (w v : Int) (hw : 0 < w) (hb : w < 4294967296) :
    signedTerm w v = .Numeral (signedBits w v) := by
  have top : __eo_extract (.Binary w v) (.Numeral (w + -1)) (.Numeral (w + -1)) =
      .Binary 1 ((v / 2 ^ (w - 1).toNat) % 2) := by
    simp [__eo_extract, __eo_mk_binary, native_ite, native_or, native_zlt, native_zleq,
      native_zplus, native_zneg, native_binary_extract, native_div_total, native_int_pow2,
      native_zexp_total, native_mod_total, sub_eq_add_neg, show ¬w < 1 by omega]
  have low : __eo_extract (.Binary w v) (.Numeral 0) (.Numeral (w + -2)) =
      .Binary (w - 1) (v % 2 ^ (w - 1).toNat) := by
    by_cases h : w = 1
    · subst w
      simp [__eo_extract, native_ite, native_or, native_zlt, native_zplus, native_zneg]
    have h1 : ¬ w + -2 < 0 := by omega
    have h2 : 0 ≤ w + -1 := by omega
    simp [__eo_extract, __eo_mk_binary, native_ite, native_or, native_zlt, native_zleq,
      native_zplus, native_zneg, native_binary_extract, native_div_total, native_int_pow2,
      native_zexp_total, native_mod_total, sub_eq_add_neg, h1, h2, not_lt.mpr h2,
      show w + -2 + 1 = w + -1 by omega]
  unfold signedTerm
  simp only [__eo_add.eq_1, native_zplus, top, low, __eo_to_z,
    pow2_numeral (w + -1) (by omega) (by omega)]
  have hs : (v / 2 ^ (w + -1).toNat) % 2 = 0 ∨ (v / 2 ^ (w + -1).toNat) % 2 = 1 := by omega
  rcases hs with hs | hs <;>
    simp [signedBits, __eo_eq, native_teq, __eo_ite, native_ite, __eo_add, native_zplus,
      __eo_neg, native_zneg, sub_eq_add_neg, hs]

private theorem run_concatBits {cs : List Node} {w v : Int} (h : concatBits cs = some (w, v)) :
    __run_evaluate (eoRightAssocNil .concat (.Binary 0 0) (cs.map Node.toEo)) = .Binary w v := by
  induction cs generalizing w v with
  | nil =>
    simp [concatBits] at h
    obtain ⟨rfl, rfl⟩ := h
    exact run_binary _ _
  | cons c cs ih =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, c = .const (.bitVector a b) := by
      cases c with
      | const d => cases d <;> first | exact ⟨_, _, rfl⟩ | simp [concatBits] at h
      | _ => simp [concatBits] at h
    rw [concatBits] at h
    split at h
    · rename_i u z hz
      split at h
      · rename_i hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [List.map_cons, eoRightAssocNil, eoApp2, Node.toEo, Const.toEo]
        rw [__run_evaluate, run_binary, ih hz]
        simp [__eo_concat, __eo_mk_binary, native_zplus, native_ite, native_zleq,
          hw.1, native_mod_total]
      · cases h
    · cases h

private theorem eval_repeat (w v : Int) (i : Nat) :
    __bv_eval_concat (AciProof.chain .concat (.Binary 0 0) (List.replicate i (.Binary w v))) =
    __run_evaluate (eoRightAssocNil .concat (.Binary 0 0) (List.replicate i (.Binary w v))) := by
  induction i with
  | zero => exact (run_binary 0 0).symm
  | succ i ih =>
    simp only [AciProof.chain, List.replicate_succ, eoRightAssocNil, eoApp2]
    rw [__bv_eval_concat, __run_evaluate, run_binary]
    exact congrArg (__eo_concat (.Binary w v)) ih

/-! ## The constants of a list -/

theorem rats_eq : ∀ {cs : List Node} {qs : List Rat}, rats cs = some qs →
    cs = qs.map fun q => Node.const (.rational q)
  | [], qs, h => by simp [rats] at h; subst h; rfl
  | c :: cs, qs, h => by
    unfold rats at h
    split at h
    next heq => simp at heq
    next heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨qs', h', rfl⟩ := h
      rw [rats_eq h']; rfl
    next => simp at h

theorem strs_eq : ∀ {cs : List Node} {ss : List (List Nat)}, strs cs = some ss →
    cs = ss.map fun s => Node.const (.string s)
  | [], ss, h => by simp [strs] at h; subst h; rfl
  | c :: cs, ss, h => by
    unfold strs at h
    split at h
    next heq => simp at heq
    next heq =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ss', h', rfl⟩ := h
      rw [strs_eq h']; rfl
    next => simp at h

/-! ## Translations -/

theorem typeof_numeral (i : Int) : __smtx_typeof (__eo_to_smt (Term.Numeral i)) = SmtType.Int := by
  show __smtx_typeof (SmtTerm.Numeral i) = _
  rw [__smtx_typeof.eq_def]
theorem typeof_rational (q : Rat) : __smtx_typeof (__eo_to_smt (Term.Rational q)) = SmtType.Real := by
  show __smtx_typeof (SmtTerm.Rational q) = _
  rw [__smtx_typeof.eq_def]

theorem toEo_add_ints {is : List Int} (h : 2 ≤ is.length) :
    (Node.app (.kind .ADD) ⟨is.map fun i => Node.const (.integer i)⟩).toEo =
      eoRightAssocNil .plus (Term.Numeral 0) (is.map Term.Numeral) := by
  match is, h with
  | i :: j :: is, _ =>
    rw [Node.toEo_app]
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, List.map_map]
    simp [Function.comp_def, Node.toEo, Const.toEo, typeof_numeral, typedNilOfType]

private theorem toEo_mult_ints {is : List Int} (h : 2 ≤ is.length) :
    (Node.app (.kind .MULT) ⟨is.map fun i => Node.const (.integer i)⟩).toEo =
      eoRightAssocNil .mult (Term.Numeral 1) (is.map Term.Numeral) := by
  match is, h with
  | i :: j :: is, _ =>
    rw [Node.toEo_app]
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, List.map_map]
    simp [Function.comp_def, Node.toEo, Const.toEo, typeof_numeral, typedNilOfType]

theorem toEo_add_rats {qs : List Rat} (h : 2 ≤ qs.length) :
    (Node.app (.kind .ADD) ⟨qs.map fun q => Node.const (.rational q)⟩).toEo =
      eoRightAssocNil .plus (Term.Rational (native_mk_rational 0 1)) (qs.map Term.Rational) := by
  match qs, h with
  | p :: q :: qs, _ =>
    rw [Node.toEo_app]
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, List.map_map]
    simp [Function.comp_def, Node.toEo, Const.toEo, typeof_rational, typedNilOfType]

/-- A well-typed concatenation's first component is well typed. -/
theorem concat_head_typed {c : Node} {cs : List Node}
    (h : (Node.app (.kind .STRING_CONCAT) ⟨c :: cs⟩).smtTypeF ≠ SmtType.None) (h2 : cs ≠ []) :
    c.smtTypeF ≠ SmtType.None := by
  rw [Node.smtTypeF_eq] at h ⊢
  intro hc
  apply h
  match cs, h2 with
  | d :: ds, _ =>
    show __smtx_typeof (__eo_to_smt (Node.app (.kind .STRING_CONCAT) ⟨c :: d :: ds⟩).toEo) = _
    rw [Node.toEo_app]
    show __smtx_typeof (SmtTerm.str_concat (__eo_to_smt c.toEo) _) = _
    rw [__smtx_typeof.eq_def]
    show __smtx_typeof_seq_op_2 (__smtx_typeof (__eo_to_smt c.toEo)) _ = _
    rw [show __smtx_typeof (__eo_to_smt c.toEo) = SmtType.None from hc]
    rfl

theorem string_type {s : List Nat} (h : (Node.const (.string s)).smtTypeF ≠ SmtType.None) :
    (Node.const (.string s)).smtTypeF = SmtType.Seq SmtType.Char := by
  rw [Node.smtTypeF_eq] at h ⊢
  revert h
  unfold Node.smtType Node.toSmt
  rw [show __eo_to_smt (Node.const (.string s)).toEo = SmtTerm.String s by simp [Node.toEo, Const.toEo]; rfl]
  rw [__smtx_typeof.eq_def]
  simp only [native_ite]
  split <;> simp

/-! ## The value -/

theorem neg_iff_not (x : Int) : decide (x < 0) = !decide (0 ≤ x) := by
  by_cases h : 0 ≤ x
  · simp [h]
  · simp [h]; omega

theorem geq_int (a b : Int) : (decide (b < a) || decide ((0 : Rat) = ↑b + -↑a)) = decide (b ≤ a) := by
  have h : ((0 : Rat) = ↑b + -↑a) ↔ a = b := by
    constructor
    · intro h
      have : (a : Rat) = b := by linarith
      exact_mod_cast this
    · rintro rfl; simp
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, h]
  exact ⟨fun h => h.elim le_of_lt (fun e => e ▸ le_refl _), fun h => (lt_or_eq_of_le h).imp id Eq.symm⟩

theorem geq_rat (a b : Rat) : (decide (b < a) || decide ((0 : Rat) = b + -a)) = decide (b ≤ a) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · left; linarith
    · right; rw [h]; ring

theorem rat_neg_iff (a b : Rat) : (a + -b < 0) ↔ a < b := by
  constructor <;> intro h <;> linarith

/-- **Logos's evaluator computes the value.** -/
theorem toEo_spine3 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 3))
    (a b c : Node) :
    (Node.app (.kind k) #[a, b, c]).toEo =
      Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a.toEo) b.toEo) c.toEo := by
  rw [Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

set_option linter.unusedSimpArgs false in
private theorem bvValue_eval [LogosFacts] {k : Kind} {cs : List Node} {m : Node}
    (hv : bvValue k cs = some m) :
    __run_evaluate (Node.app (.kind k) ⟨cs⟩).toEo = m.toEo := by
  unfold bvValue at hv
  split at hv <;> try simp only [Option.some.injEq, reduceCtorEq] at hv
  · -- @bvsize also works for symbolic operands
    split at hv
    · rename_i w hw
      obtain rfl := Option.some.inj hv
      rw [Node.smtTypeF_eq] at hw
      rw [toEo_spine1 (op := ._at_bvsize) rfl, __run_evaluate]
      simpa only [Node.toEo, Const.toEo] using bitwidth hw
    · cases hv
  · -- bit-vector concat
    rename_i x y rest
    split at hv
    · rename_i w hw
      simp only [Option.map_eq_some_iff] at hv
      obtain ⟨⟨u, v⟩, h, rfl⟩ := hv
      rw [BvEval.toEo_chain _ (by simp) (op := .concat) rfl, Node.typedNil_eq, Node.termTy_toEo]
      rw [Node.smtTypeF_eq] at hw
      change __run_evaluate (eoRightAssocNil .concat (typedNilOfType .concat x.smtType)
        ((x :: y :: rest).map Node.toEo)) = _
      rw [hw]
      simpa only [typedNilOfType, Node.toEo, Const.toEo] using run_concatBits h
    · cases hv
  · -- bvnot
    split at hv
    · obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl]
      simp [Node.toEo, Const.toEo, __run_evaluate, run_binary, __eo_not, native_mod_total]
    · cases hv
  · -- bvneg
    split at hv
    · obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl]
      simp [Node.toEo, Const.toEo, __run_evaluate, run_binary, __eo_neg, native_mod_total, native_zneg]
    · cases hv
  · -- bvand
    refine run_bitChain .bvand rfl (fun _ => rfl) ?_ hv
    intro w a b t ht
    rw [eoApp2, __run_evaluate, run_binary, ht]
    simp [__eo_and, __eo_requires, native_ite, native_teq, native_not, native_mod_total,
      BvEval.native_pow2]
  · -- bvor
    refine run_bitChain .bvor rfl (fun _ => rfl) ?_ hv
    intro w a b t ht
    rw [eoApp2, __run_evaluate, run_binary, ht]
    simp [__eo_or, __eo_requires, native_ite, native_teq, native_not, native_mod_total,
      BvEval.native_pow2]
  · -- bvxor
    refine run_bitChain .bvxor rfl (fun _ => rfl) ?_ hv
    intro w a b t ht
    rw [eoApp2, __run_evaluate, run_binary, ht]
    simp [__eo_xor, __eo_requires, native_ite, native_teq, native_not, native_mod_total,
      BvEval.native_pow2]
  · -- bvadd
    refine run_bitChain .bvadd rfl (fun _ => rfl) ?_ hv
    intro w a b t ht
    rw [eoApp2, __run_evaluate, run_binary, ht]
    simp [__eo_add, __eo_requires, native_ite, native_teq, native_not, native_mod_total,
      native_zplus, BvEval.native_pow2]
  · -- bvmul
    refine run_bitChain .bvmul rfl (fun _ => rfl) ?_ hv
    intro w a b t ht
    rw [eoApp2, __run_evaluate, run_binary, ht]
    simp [__eo_mul, __eo_requires, native_ite, native_teq, native_not, native_mod_total,
      native_zmult, BvEval.native_pow2]
  · -- bvsub
    rename_i w a u b
    split at hv
    · rename_i hw
      obtain ⟨rfl, hw, hb⟩ := hw
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      simp [Node.toEo, Const.toEo, __run_evaluate, run_binary, __eo_neg, __eo_add,
        __eo_requires, native_teq, native_ite, native_not, native_mod_total, native_zneg, native_zplus,
        native_int_pow2, native_zexp_total, not_lt.mpr hw, sub_eq_add_neg, Int.add_emod_emod]
    · cases hv
  · -- bvshl
    rename_i w a u b
    split at hv
    · rename_i h
      obtain ⟨hu, hw, hb, hy⟩ := h
      subst u
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      simp only [Node.toEo, Const.toEo, __run_evaluate, run_binary, binary_width, __eo_to_z, __eo_gt]
      by_cases h : w < b
      · simp [__eo_ite, native_ite, native_teq, native_zlt, h, to_bin w 0 hw hb]
      · have hp := pow2_numeral b hy (by omega)
        unfold pow2Term at hp
        rw [hp, __eo_mul, native_zmult, to_bin w _ hw hb, to_bin w _ hw hb]
        simp [__eo_ite, native_ite, native_teq, native_zlt, h]
    · cases hv
  · -- bvlshr
    rename_i w a u b
    split at hv
    · rename_i h
      obtain ⟨hu, hw, hb, hy⟩ := h
      subst u
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      simp only [Node.toEo, Const.toEo, __run_evaluate, run_binary, binary_width, __eo_to_z, __eo_gt]
      by_cases h : w < b
      · simp [__eo_ite, native_ite, native_teq, native_zlt, h, to_bin w 0 hw hb]
      · have hp := pow2_numeral b hy (by omega)
        unfold pow2Term at hp
        have hn : (0 : Int) ≠ 2 ^ b.toNat := by exact Ne.symm (by positivity)
        rw [hp]
        simp [__eo_ite, __eo_zdiv, native_zeq, native_div_total, native_ite,
          native_teq, native_zlt, h, hn, Int.shiftRight_eq_div_pow, to_bin w _ hw hb]
    · cases hv
  · -- bvashr
    rename_i w a u b
    split at hv
    · rename_i h
      obtain ⟨hu, hw, hb, hy, hlim⟩ := h
      subst u
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      simp only [Node.toEo, Const.toEo, __run_evaluate, run_binary, binary_width, __eo_to_z]
      change __eo_to_bin (.Numeral w) (__eo_zdiv (signedTerm w a) (pow2Term (.Numeral b))) = _
      rw [signedTerm_eq w a hw hb, pow2_numeral b hy hlim]
      have hn : (0 : Int) ≠ 2 ^ b.toNat := by exact Ne.symm (by positivity)
      simp [__eo_zdiv, native_zeq, native_div_total, native_ite, hn, Int.shiftRight_eq_div_pow,
        to_bin w _ (le_of_lt hw) hb]
    · cases hv
  · -- bvudiv
    rename_i w a u b
    split at hv
    · rename_i hw
      obtain ⟨hu, hw, hb⟩ := hw
      subst u
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      simp only [Node.toEo, Const.toEo, __run_evaluate, run_binary, binary_width]
      have hp := pow2_numeral w hw hb
      unfold pow2Term at hp
      rw [hp, __eo_add, native_zplus, to_bin w _ hw hb]
      have hn : (0 : Int) < 2 ^ w.toNat := by positivity
      have hmod : ((2 : Int) ^ w.toNat + -1) % 2 ^ w.toNat = 2 ^ w.toNat - 1 := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      by_cases hz : b = 0 <;>
        simp [__eo_zdiv, __eo_requires, __eo_to_z, __eo_eq, __eo_ite, native_ite,
          native_teq, native_not, native_zeq, native_mod_total, native_div_total,
          native_int_pow2, native_zexp_total, not_lt.mpr hw, hz, hmod, eq_comm (a := (0 : Int))]
    · cases hv
  · -- bvurem
    rename_i w a u b
    split at hv
    · rename_i hw
      obtain ⟨hu, hw, _⟩ := hw
      subst u
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      by_cases hz : b = 0 <;>
        simp [__run_evaluate, run_binary, Node.toEo, Const.toEo, __eo_zmod, __eo_requires,
          __eo_to_z, __eo_eq, __eo_ite, native_ite, native_teq, native_not, native_zeq,
          native_mod_total, native_int_pow2, native_zexp_total, not_lt.mpr hw, hz, eq_comm (a := (0 : Int))]
    · cases hv
  · -- bvult
    subst hv
    rw [toEo_spine2 rfl]
    simp [Node.toEo, Const.toEo, __run_evaluate, run_binary, __eo_gt, __eo_to_z, native_zlt, EvalConst.bool]
  · -- bvslt
    rename_i w a u b
    split at hv
    · rename_i hw
      obtain ⟨hu, hw, hb⟩ := hw
      subst u
      obtain rfl := Option.some.inj hv
      rw [toEo_spine2 rfl]
      simp only [Node.toEo, Const.toEo, __run_evaluate, run_binary, binary_width]
      change __eo_gt (signedTerm w b) (signedTerm w a) = _
      rw [signedTerm_eq _ _ hw hb, signedTerm_eq _ _ hw hb]
      simp [__eo_gt, native_zlt, EvalConst.bool, Node.toEo, Const.toEo]
    · cases hv
  · -- ite with bit-vector branches
    rename_i c w a u b
    subst hv
    rw [toEo_spine3 rfl]
    cases c <;> simp [Node.toEo, Const.toEo, __run_evaluate, run_binary, run_boolean, __eo_ite,
      native_ite, native_teq]
  · subst hv
    rw [toEo_spine1 rfl]
    simp [Node.toEo, Const.toEo, __run_evaluate, run_binary, __eo_to_z]
  · split at hv
    · rename_i hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain rfl := Option.some.inj hv
      rw [toEo_spine1 rfl]
      simpa only [Node.toEo, Const.toEo] using run_signed_binary _ _ hw.1 hw.2
    · cases hv

-- (the comparisons share one simp set, whose lemmas each case uses some of)
set_option linter.unusedSimpArgs false in
theorem value_eval [LogosFacts] {n m : Node} (hv : value n = some m) (hn : n.smtTypeF ≠ SmtType.None) :
    __run_evaluate n.toEo = m.toEo := by
  match n, hv with
  | .app (.kind k) ⟨cs⟩, hv =>
    simp only [value] at hv
    unfold valueOf at hv
    split at hv <;> try simp only [Option.some.injEq, reduceCtorEq] at hv
    · -- not
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, run_boolean, __eo_not, native_not, EvalConst.bool, Node.toEo, Const.toEo]
    · -- =
      rename_i a b
      split at hv
      · rename_i hk
        simp only [Option.some.injEq] at hv
        subst hv
        rw [toEo_spine2 rfl]
        cases a <;> cases b <;> simp_all [sameKind, __run_evaluate, __eo_eq, native_teq, __eo_ite, __eo_and,
          __eo_is_q, __eo_is_z, __eo_is_bin, __eo_is_str, __eo_is_bool, __eo_is_q_internal,
          __eo_is_z_internal, __eo_is_bin_internal, __eo_is_str_internal, __eo_is_bool_internal,
          native_and, native_not, native_ite, EvalConst.bool, Node.toEo, Const.toEo, eq_comm]
      · simp at hv
    · -- >= of integers
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_zlt, native_zplus, native_zneg, native_or, native_to_real, native_mk_rational, EvalConst.bool,
        Node.toEo, Const.toEo, geq_int]
    · -- >= of rationals
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_qlt, native_qplus, native_qneg, native_or, native_mk_rational, EvalConst.bool, Node.toEo, Const.toEo,
        geq_rat]
    · -- > of integers
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_zlt, native_zplus, native_zneg, native_or, native_to_real, native_mk_rational, EvalConst.bool,
        Node.toEo, Const.toEo, geq_int]
    · -- > of rationals
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_qlt, native_qplus, native_qneg, native_or, native_mk_rational, EvalConst.bool, Node.toEo, Const.toEo,
        geq_rat, rat_neg_iff]
    · -- < of integers
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_zlt, native_zplus, native_zneg, native_or, native_to_real, native_mk_rational, EvalConst.bool,
        Node.toEo, Const.toEo, geq_int]
    · -- < of rationals
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_qlt, native_qplus, native_qneg, native_or, native_mk_rational, EvalConst.bool, Node.toEo, Const.toEo,
        geq_rat, rat_neg_iff]
    · -- <= of integers
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_zlt, native_zplus, native_zneg, native_or, native_to_real, native_mk_rational, EvalConst.bool,
        Node.toEo, Const.toEo, geq_int]
    · -- <= of rationals
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, __eo_is_neg, __eo_or, __eo_eq, __eo_to_q, native_teq,
        native_qlt, native_qplus, native_qneg, native_or, native_mk_rational, EvalConst.bool, Node.toEo, Const.toEo,
        geq_rat, rat_neg_iff]
    · -- to_real of an integer
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, run_numeral, __eo_to_q, native_to_real, native_mk_rational, Node.toEo, Const.toEo]
    · -- to_real of a rational
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, run_rational, __eo_to_q, Node.toEo, Const.toEo]
    · -- to_int of a rational
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, __eo_to_z, native_to_int, Node.toEo, Const.toEo]
    · -- is_int of a rational
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, __eo_eq, __eo_to_q, __eo_to_z, native_teq, native_to_real, native_to_int,
        native_mk_rational, EvalConst.bool, Node.toEo, Const.toEo, eq_comm]
    · -- negation
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, __eo_neg, native_zneg, Node.toEo, Const.toEo]
    · subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, __eo_neg, native_qneg, Node.toEo, Const.toEo]
    · -- div_total
      rename_i a b
      subst hv
      rw [toEo_spine2 rfl]
      by_cases h : b = 0 <;>
        simp [h, __run_evaluate, __eo_ite, __eo_eq, __eo_zdiv, native_ite, native_teq,
          native_zeq, native_div_total, Node.toEo, Const.toEo, eq_comm]
    · -- div with a nonzero divisor
      rename_i a b
      split at hv
      · cases hv
      · rename_i h
        obtain rfl := Option.some.inj hv
        rw [toEo_spine2 rfl]
        simp [__run_evaluate, __eo_zdiv, native_ite, native_zeq, native_div_total,
          Node.toEo, Const.toEo, Ne.symm h]
    · -- mod_total
      rename_i a b
      subst hv
      rw [toEo_spine2 rfl]
      by_cases h : b = 0 <;>
        simp [h, __run_evaluate, __eo_ite, __eo_eq, __eo_zmod, native_ite, native_teq,
          native_zeq, native_mod_total, Node.toEo, Const.toEo, eq_comm]
    · -- mod with a nonzero divisor
      rename_i a b
      split at hv
      · cases hv
      · rename_i h
        obtain rfl := Option.some.inj hv
        rw [toEo_spine2 rfl]
        simp [__run_evaluate, __eo_zmod, native_ite, native_zeq, native_mod_total,
          Node.toEo, Const.toEo, Ne.symm h]
    · -- integer subtraction
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_add, __eo_neg, native_zplus, native_zneg, sub_eq_add_neg,
        Node.toEo, Const.toEo]
    · -- abs of an integer
      rename_i i
      subst hv
      rw [toEo_spine1 rfl]
      by_cases h : i < 0 <;>
        simp [h, __run_evaluate, run_numeral, __eo_is_neg, __eo_neg, __eo_ite, native_zlt, native_zneg,
          native_ite, native_teq, Node.toEo, Const.toEo]
    · -- abs of a rational
      rename_i q
      subst hv
      rw [toEo_spine1 rfl]
      by_cases h : q < 0 <;>
        simp [h, __run_evaluate, run_rational, __eo_is_neg, __eo_neg, __eo_ite, native_qlt, native_qneg,
          native_ite, native_teq, native_mk_rational, Node.toEo, Const.toEo]
    · -- str.len
      subst hv
      rw [toEo_spine1 rfl]
      simp [__run_evaluate, __eo_len, native_str_len, Node.toEo, Const.toEo]
    · -- str.contains
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, __eo_find, __eo_is_neg, __eo_not, native_zlt, native_not, EvalConst.bool,
        Node.toEo, Const.toEo, neg_iff_not]
    · -- =>
      subst hv
      rw [toEo_spine2 rfl]
      simp [__run_evaluate, run_boolean, __eo_or, __eo_not, native_or, native_not, EvalConst.bool,
        Node.toEo, Const.toEo]
    · -- xor
      rename_i a b
      subst hv
      rw [toEo_spine2 rfl]
      cases a <;> cases b <;> simp [__run_evaluate, run_boolean, __eo_xor, native_not,
        native_iff, EvalConst.bool, Node.toEo, Const.toEo]
    · -- and
      obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [Node.toEo_app]
      simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, List.length_map, List.length_cons,
        Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nil.eval, EvalConst.bool, Node.toEo, Const.toEo]
      refine run_foldBools .and ?_ h
      intro a b t ht
      rw [eoApp2, __run_evaluate, run_boolean, ht]; rfl
    · -- or
      obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [Node.toEo_app]
      simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, List.length_map, List.length_cons,
        Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nil.eval, EvalConst.bool, Node.toEo, Const.toEo]
      refine run_foldBools .or ?_ h
      intro a b t ht
      rw [eoApp2, __run_evaluate, run_boolean, ht]; rfl
    · -- str.to_code
      subst hv
      rw [toEo_spine1 rfl]
      simp only [__run_evaluate, run_string, __eo_len, __eo_eq, __eo_ite, __eo_to_z, __eo_is_z,
        __eo_is_z_internal, Node.toEo, Const.toEo]
      split <;> simp_all [native_teq, native_ite, native_zeq, native_and, native_not, eq_comm]
    · -- str.substr
      subst hv
      rw [toEo_spine3 rfl]
      simp [__run_evaluate, run_string, run_numeral, __eo_extract, __eo_add, native_zplus, native_zneg,
        Node.toEo, Const.toEo]
    · -- str.replace
      subst hv
      rw [toEo_spine3 rfl]
      simp only [__run_evaluate, run_string, __eo_find, __eo_to_str, __eo_is_neg, __eo_extract, __eo_add,
        __eo_len, __eo_concat, native_zplus, native_zneg, native_zlt, Node.toEo, Const.toEo]
      split <;> simp_all [__eo_ite, native_ite, native_teq]
    · -- str.indexof
      rename_i s t i
      subst hv
      rw [toEo_spine3 rfl]
      simp only [__run_evaluate, run_string, run_numeral, __eo_find, __eo_to_str, __eo_is_neg, __eo_extract,
        __eo_add, __eo_len, __eo_gt, native_zplus, native_zneg, native_zlt, Node.toEo, Const.toEo]
      by_cases h1 : i < 0 <;> by_cases h2 : native_str_len s < i <;>
        by_cases h3 : native_str_indexof (native_str_substr s i (native_str_len s + -i + 1)) t 0 < 0 <;>
        simp [h1, h2, h3, __eo_ite, native_ite, native_teq]
    · -- +
      rename_i x y rest
      split at hv
      · rename_i is his
        simp only [Option.some.injEq] at hv
        subst hv
        have e := ints_eq his
        have hl : 2 ≤ is.length := by
          have := congrArg List.length e; simp at this; omega
        simp only [e]
        rw [toEo_add_ints hl, run_sum]; simp [Node.toEo, Const.toEo]
      · rename_i hnone
        simp only [Option.map_eq_some_iff] at hv
        obtain ⟨qs, hqs, rfl⟩ := hv
        have e := rats_eq hqs
        have hl : 2 ≤ qs.length := by
          have := congrArg List.length e; simp at this; omega
        simp only [e]
        rw [toEo_add_rats hl, run_qsum]; simp [Node.toEo, Const.toEo]
    · -- integer multiplication
      simp only [Option.map_eq_some_iff] at hv
      obtain ⟨is, his, rfl⟩ := hv
      have e := ints_eq his
      have hl : 2 ≤ is.length := by
        have := congrArg List.length e; simp at this; omega
      simp only [e]
      rw [toEo_mult_ints hl, run_prod]; simp [Node.toEo, Const.toEo]
    · -- str.++
      rename_i x y rest
      simp only [Option.map_eq_some_iff] at hv
      obtain ⟨ss, hss, rfl⟩ := hv
      have e := strs_eq hss
      match ss, e with
      | s :: t :: ss, e =>
        have hs : (Node.const (.string s)).smtTypeF = SmtType.Seq SmtType.Char := by
          apply string_type
          simp only [List.map_cons] at e
          rw [e] at hn
          exact concat_head_typed hn (by simp)
        have hc : AciConcat.isConcat ⟨x :: y :: rest⟩ = true := by
          simp only [List.map_cons] at e
          rw [e]
          simp only [AciConcat.isConcat, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by simp, ?_⟩
          simpa using hs
        rw [AciConcatProof.toEo_concat hc, e]
        simp only [List.map_map]
        have : ((fun c : Node => c.toEo) ∘ fun s : List Nat => Node.const (.string s)) = Term.String := by
          funext s; simp [Node.toEo, Const.toEo]
        rw [this]
        exact (run_cat _).trans (by simp [Node.toEo, Const.toEo])
    · rename_i i
      split at hv
      · rename_i hw
        obtain rfl := Option.some.inj hv
        rw [toEo_spine1 rfl]
        simp only [Node.toEo, Const.toEo]
        rw [__run_evaluate, run_numeral]
        by_cases hn : i < 0 <;>
          simp [__eo_pow, __eo_ite, __eo_is_neg, __eo_is_z, __eo_is_z_internal, native_teq, native_not,
            native_ite, native_zlt, native_zleq, native_and, native_zexp_total, hn, hw, le_of_not_gt]
      · cases hv
    · -- int.log2
      rename_i i
      subst hv
      rw [toEo_spine1 rfl]
      by_cases h : i < 0
      · simp [Node.toEo, Const.toEo, __run_evaluate, __eo_is_z, __eo_is_z_internal,
          __eo_is_neg, __eo_ite, native_teq, native_zlt, native_ite, native_not, native_and, h,
          Int.toNat_of_nonpos (le_of_lt h), Nat.log2_zero]
      · simp [Node.toEo, Const.toEo, __run_evaluate, __eo_is_z, __eo_is_z_internal, __eo_log,
          __eo_is_neg, __eo_ite, native_teq, native_zlt, native_ite, native_not, native_and, h, log2_eq]
    · -- int.ispow2
      rename_i i
      split at hv
      · rename_i hi
        obtain rfl := Option.some.inj hv
        rw [toEo_spine1 rfl]
        simpa only [EvalConst.bool, Node.toEo, Const.toEo] using run_ispow2 i _ (log2_eq i) hi
      · cases hv
    · unfold Option.orElse at hv
      split at hv
      · rename_i h
        obtain rfl := Option.some.inj hv
        exact bvValue_eval h
      · exact StringEval.value_eval hv
  | .app (.indexed k ⟨is⟩) ⟨cs⟩, hv =>
    simp only [value] at hv
    split at hv
    · rename_i w i
      split at hv
      · rename_i hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain rfl := Option.some.inj hv
        have ht : (Node.app (.indexed .INT_TO_BITVECTOR #[w]) #[.const (.integer i)]).toEo =
            .Apply (.UOp1 .int_to_bv (.Numeral w)) (.Numeral i) := by
          rw [Node.toEo_app]
          simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]
        rw [ht, __run_evaluate, run_numeral, run_numeral]
        have hn' : ¬ w < 0 := by omega
        simp [__eo_to_bin, __eo_mk_binary, native_ite, native_and, native_zleq, native_zlt,
          hw.1, hw.2, hn', native_int_pow2, native_zexp_total, native_mod_total, Node.toEo, Const.toEo]
      · cases hv
    · rename_i hi lo w v
      split at hv
      · rename_i hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        obtain rfl := Option.some.inj hv
        have ht : (Node.app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[.const (.bitVector w v)]).toEo =
            .Apply (.UOp2 .extract (.Numeral hi) (.Numeral lo)) (.Binary w v) := by
          rw [Node.toEo_app]
          simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]
        rw [ht, __run_evaluate, run_binary]
        have hh : hi < w := by omega
        have hl : ¬ lo < 0 := by omega
        have hd : ¬ hi + -lo < 0 := by omega
        have hp : 0 ≤ hi + -lo + 1 := by omega
        simp [__eo_extract, __eo_mk_binary, native_ite, native_or, native_zlt, native_zleq,
          native_zplus, native_zneg, native_binary_extract, native_div_total, native_int_pow2,
          native_zexp_total, native_mod_total, sub_eq_add_neg, hh, hl, hd, hp, not_lt_of_ge hp,
          Node.toEo, Const.toEo]
      · cases hv
    · -- zero_extend
      rename_i i w v
      split at hv
      · rename_i h
        obtain rfl := Option.some.inj hv
        rw [Node.toEo_app]
        simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]
        rw [__run_evaluate, run_numeral, run_binary, binary_width, __eo_add, native_zplus, __eo_to_z]
        exact to_bin _ _ (by omega) h.2.2
      · cases hv
    · -- sign_extend
      rename_i i w v
      split at hv
      · rename_i h
        obtain rfl := Option.some.inj hv
        rw [Node.toEo_app]
        simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]
        rw [__run_evaluate, run_numeral, run_binary, binary_width]
        change __eo_to_bin (__eo_add (.Numeral w) (.Numeral i)) (signedTerm w v) = _
        rw [__eo_add, native_zplus, signedTerm_eq w v h.1 (by omega)]
        exact to_bin _ _ (by omega) h.2.2
      · cases hv
    · -- repeat
      rename_i i w v
      split at hv
      · rename_i h
        obtain ⟨hw, hi, hb⟩ := h
        have hlim : i < 4294967296 := by nlinarith
        obtain ⟨⟨u, z⟩, hz, rfl⟩ := Option.map_eq_some_iff.mp hv
        rw [Node.toEo_app]
        simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]
        rw [__run_evaluate, run_numeral, run_binary]
        have hop : AciProof.ListOp .concat (.Binary 0 0) :=
          ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩
        have he : __eo_nil (.UOp .concat) (__eo_typeof (.Binary w v)) = .Binary 0 0 := by
          rw [__eo_typeof]; rfl
        rw [ReLoop.listRepeat (by simp) he hop hi hlim, eval_repeat]
        have hr := run_concatBits hz
        simp only [List.map_replicate, Node.toEo, Const.toEo] at hr
        simp [hr, __eo_ite, __eo_is_z, __eo_is_z_internal, __eo_and, __eo_not, __eo_is_neg,
          native_teq, native_zlt, native_ite, native_not, native_and, not_lt.mpr hi]
      · cases hv
    · cases hv

/-! ## The step -/

theorem typeof_eq_sides {T U : SmtType} (h : __smtx_typeof_eq T U = SmtType.Bool) :
    T ≠ SmtType.None ∧ U ≠ SmtType.None := by
  unfold __smtx_typeof_eq __smtx_typeof_guard at h
  cases T <;> cases U <;> simp_all [native_ite, native_Teq]

private theorem evalConst_step [LogosFacts] {n m : Node} (h : EvalConst.Ok n m) :
    cmdTranslationOk (.step .evaluate (.cons n.toEo .nil) .nil) ∧
    __eo_cmd_step_proven CState.nil .evaluate (.cons n.toEo .nil) .nil = eqFormula n m ∧
    __smtx_typeof (__eo_to_smt (eqFormula n m)) = SmtType.Bool := by
  obtain ⟨hv, hty⟩ := h
  have hty' : __smtx_typeof (__eo_to_smt (eqFormula n m)) = SmtType.Bool := by
    rw [Node.smtTypeF_eq] at hty; rw [← toEo_eq]; exact hty
  have hsides := typeof_eq_sides (by rw [← Node.typeof_eqFormula]; exact hty')
  have hn : n.smtTypeF ≠ SmtType.None := by rw [Node.smtTypeF_eq]; exact hsides.1
  have hm : m.smtTypeF ≠ SmtType.None := by rw [Node.smtTypeF_eq]; exact hsides.2
  have hT : cmdTranslationOk (.step .evaluate (.cons n.toEo .nil) .nil) := by
    refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    have := hn; rw [Node.smtTypeF_eq] at this; exact this
  refine ⟨hT, ?_, hty'⟩
  show __eo_prog_evaluate n.toEo = _
  have hn' := toEo_ne_stuck hn
  have hm' := toEo_ne_stuck hm
  unfold __eo_prog_evaluate
  split
  next h => exact absurd h hn'
  next =>
    rw [value_eval hv hn]
    simp [__eo_mk_apply, eqFormula, eoApp2]

/-- **An evaluation step over constants is a CPC step.** -/
theorem evalConst_provesEq [LogosFacts] {n m : Node} (h : EvalConst.Ok n m) :
    ProvesEq (.cons (.step .evaluate (.cons n.toEo .nil) .nil) .nil) n m := by
  obtain ⟨ht, hp, he⟩ := evalConst_step h
  exact provesEq_one ht hp he

/-- A literal can be expanded to its expression by reversing the evaluation step. -/
theorem evalConstRev_provesEq [LogosFacts] {n m : Node} (h : EvalConst.Ok m n) :
    ProvesEq (.cons (.step .evaluate (.cons m.toEo .nil) .nil)
      (.cons (.step .symm .nil (.cons 0 .nil)) .nil)) n m := by
  obtain ⟨ht, hp, he⟩ := evalConst_step h
  exact provesEq_one_symm ht hp he

end EvalConstProof

end Telos
