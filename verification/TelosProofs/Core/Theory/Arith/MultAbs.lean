import Telos.Core.Theory.Arith.MultAbs
import TelosProofs.Core.Theory.Arith.MultSign

/-! Multiplying magnitude comparisons preserves equality. A strict comparison
stays strict when every other left factor has positive magnitude. -/

namespace Telos.MultAbs

open Eo Smtm SmtEval Node ArithRed ArithRedProof ArithMult

/-- Track the arithmetic sort while computing magnitudes in the reals. -/
private inductive Numeric : SmtType → SmtValue → Prop
  | int (i : Int) : Numeric .Int (.Numeral i)
  | real (r : ℝ) : Numeric .Real (.Real r)

private noncomputable def mag : SmtValue → ℝ
  | .Numeral i => |(i : ℝ)|
  | .Real r => |r|
  | _ => 0

private theorem mag_nonneg (v : SmtValue) : 0 ≤ mag v := by
  unfold mag
  split <;> simp

private theorem mag_pos {T v} (h : Numeric T v) (hz : v ≠ zero T) : 0 < mag v := by
  cases h <;> simp [zero] at hz <;> simp [mag, abs_pos, hz]

private theorem mag_mul {T v w} (hv : Numeric T v) (hw : Numeric T w) :
    Numeric T (__smtx_model_eval_mult v w) ∧
      mag (__smtx_model_eval_mult v w) = mag v * mag w := by
  cases hv <;> cases hw <;> refine ⟨by constructor, ?_⟩ <;>
    simp [__smtx_model_eval_mult, native_zmult, native_rmult, mag, abs_mul]

private theorem mag_nil (M : SmtModel) {T : SmtType} (ht : isArith T = true) :
    Numeric T (chain M T []) ∧ mag (chain M T []) = 1 := by
  have h : T = .Int ∨ T = .Real := by unfold isArith at ht; split at ht <;> simp_all
  rcases h with rfl | rfl <;>
    simp only [chain, List.map_nil, typedNilOfType, eoRightAssocNil, __eo_to_smt] <;>
    rw [__smtx_model_eval.eq_def] <;> refine ⟨by constructor, ?_⟩ <;>
    simp [mag, native_rat_to_real, native_mk_rational]

private theorem abs_eval (M : SmtModel) (s : Bool) (a b : Node) :
    TrueIn M (absLit s a b).toEo ↔
    (if s then __smtx_model_eval_gt else __smtx_model_eval_eq)
      (__smtx_model_eval_abs (val M a)) (__smtx_model_eval_abs (val M b)) = .Boolean true := by
  cases s
  · simp only [absLit, mkAbs, Bool.false_eq_true, ite_false, toEo_k2 (k := .EQUAL) (op := .eq) rfl,
      toEo_k1 (k := .ABS) (op := .abs) rfl]
    change __smtx_model_eval M (.eq (.abs a.toSmt) (.abs b.toSmt)) = _ ↔ _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [__smtx_model_eval.eq_def, __smtx_model_eval.eq_def M (.abs b.toSmt)]
  · simp only [absLit, mkAbs, ite_true, toEo_k2 (k := .GT) (op := .gt) rfl,
      toEo_k1 (k := .ABS) (op := .abs) rfl]
    change __smtx_model_eval M (.gt (.abs a.toSmt) (.abs b.toSmt)) = _ ↔ _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [__smtx_model_eval.eq_def, __smtx_model_eval.eq_def M (.abs b.toSmt)]

private theorem abs_true {M : SmtModel} (s : Bool) {a b : Node} {T : SmtType}
    (ha : Numeric T (val M a)) (hb : Numeric T (val M b)) :
    TrueIn M (absLit s a b).toEo ↔
      if s then mag (val M b) < mag (val M a) else mag (val M a) = mag (val M b) := by
  rw [abs_eval]
  generalize val M a = v at ha ⊢
  generalize val M b = w at hb ⊢
  have hi (i : Int) : native_zabs i = |i| := by
    change (if i < 0 then -i else i) = _
    split
    · exact (abs_of_neg ‹_›).symm
    · exact (abs_of_nonneg (le_of_not_gt ‹_›)).symm
  cases ha <;> cases hb <;> cases s <;>
    simp [__smtx_model_eval_gt, __smtx_model_eval_lt, __smtx_model_eval_abs, __smtx_model_eval_eq,
      native_veq, native_zlt, native_rlt, hi, native_rabs, mag, ← Int.cast_abs]

variable [LogosFacts] {M : SmtModel}

private theorem numeric (hM : model_wf M) {T : SmtType} (ht : isArith T = true)
    {a : Node} (ha : a.smtTypeF = T) : Numeric T (val M a) := by
  subst T
  rcases arith_cases ht with h | h
  · obtain ⟨i, hi⟩ := LogosFacts.eval_int M a.toSmt hM (smtType_of h)
    rw [h, val, hi]
    exact .int i
  · obtain ⟨r, hr⟩ := LogosFacts.eval_real M a.toSmt hM (smtType_of h)
    rw [h, val, hr]
    exact .real r

private theorem mag_chain (hM : model_wf M) {T : SmtType} (ht : isArith T = true)
    {xs : List Node} (hx : ∀ x ∈ xs, x.smtTypeF = T) :
    Numeric T (chain M T xs) ∧ mag (chain M T xs) = (xs.map fun x => mag (val M x)).prod := by
  induction xs with
  | nil => exact mag_nil M ht
  | cons x xs ih =>
    obtain ⟨hy, he⟩ := ih (fun y h => hx y (List.mem_cons_of_mem _ h))
    rw [chain_cons]
    obtain ⟨hnum, hmag⟩ := mag_mul (numeric hM ht (hx x (by simp))) hy
    exact ⟨hnum, by rw [hmag, he, List.map_cons, List.prod_cons]⟩

open Plan

private noncomputable def productMag (M : SmtModel) (fs : List Factor) (side : Factor → Node) :=
  (fs.map fun f => mag (val M (side f))).prod

private theorem mag_product (hM : model_wf M) {T : SmtType} (ht : isArith T = true)
    {fs : List Factor} (hlen : 2 ≤ fs.length) (side : Factor → Node)
    (hx : ∀ f ∈ fs, (side f).smtTypeF = T) :
    Numeric T (val M (product fs side)) ∧
    mag (val M (product fs side)) = productMag M fs side := by
  have hs : ∀ x ∈ (fs.map side).toArray.toList, x.smtTypeF = T := by
    simpa using hx
  unfold product mkNode
  rw [val_product M (by simpa using hlen) hs]
  simpa [productMag, Function.comp_def] using mag_chain hM ht hs

/-- Besides the comparison, a factor used in a strict product must have
positive left magnitude, either by strictness or by its nonzero premise. -/
private def ValidFactor (M : SmtModel) (s : Bool) (f : Factor) : Prop :=
  let a := mag (val M f.x)
  let b := mag (val M f.y)
  (if f.strict then b < a else a = b) ∧ (s = true → 0 < a) ∧ (s = false → f.strict = false)

private theorem factor_valid (hM : model_wf M) {T : SmtType} (ht : isArith T = true)
    {s : Bool} {f : Factor} (hk : (s || !f.strict) = true)
    (hx : f.x.smtTypeF = T) (hy : f.y.smtTypeF = T) (hnum : checkedArith f.x = true)
    (hp : ∀ l ∈ f.premises s, TrueIn M l.toEo) : ValidFactor M s f := by
  have ha := numeric hM ht hx
  have hc := (abs_true f.strict ha (numeric hM ht hy)).mp (hp f.lit (by
    unfold Factor.premises
    split <;> simp))
  refine ⟨hc, ?_, by intro h; simpa [h] using hk⟩
  intro hs
  cases hf : f.strict
  · have hz := nonzero_eval M f.x hnum (hp f.nonzero (by simp [Factor.premises, Factor.needsGuard, hs, hf]))
    rw [hx] at hz
    exact mag_pos ha hz
  · simp only [hf, ite_true] at hc
    exact lt_of_le_of_lt (mag_nonneg _) hc

omit [LogosFacts] in
private theorem productMag_cons (f : Factor) (fs : List Factor) (side : Factor → Node) :
    productMag M (f :: fs) side = mag (val M (side f)) * productMag M fs side := by
  simp [productMag]

omit [LogosFacts] in
/-- Every suffix preserves equality, or gives a weak inequality with a positive
left side. The first strict comparison will make the whole inequality strict. -/
private theorem suffix {s : Bool} {fs : List Factor} (hv : ∀ f ∈ fs, ValidFactor M s f) :
    if s then productMag M fs Factor.y ≤ productMag M fs Factor.x ∧ 0 < productMag M fs Factor.x
    else productMag M fs Factor.x = productMag M fs Factor.y := by
  induction fs with
  | nil => cases s <;> simp [productMag]
  | cons f fs ih =>
    obtain ⟨hc, hp, hk⟩ := hv f (by simp)
    have hs := ih (fun g h => hv g (List.mem_cons_of_mem _ h))
    rw [productMag_cons, productMag_cons]
    cases s
    · simp only [hk rfl, Bool.false_eq_true, ite_false] at hc hs ⊢
      rw [hc, hs]
    · simp only [ite_true] at hs ⊢
      have hle : mag (val M f.y) ≤ mag (val M f.x) := by
        split at hc
        · exact hc.le
        · exact hc.ge
      refine ⟨?_, mul_pos (hp rfl) hs.2⟩
      exact (mul_le_mul_of_nonneg_left hs.1 (mag_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hle hs.2.le)

omit [LogosFacts] in
private theorem compare_products {s : Bool} {fs : List Factor}
    (hfirst : fs.head?.map Factor.strict = some s) (hv : ∀ f ∈ fs, ValidFactor M s f) :
    if s then productMag M fs Factor.y < productMag M fs Factor.x
    else productMag M fs Factor.x = productMag M fs Factor.y := by
  cases s
  · exact suffix hv
  cases fs with
  | nil => cases hfirst
  | cons f fs =>
    have hc := (hv f (by simp)).1
    have hs := suffix (s := true) (fs := fs) (M := M)
      (fun g h => hv g (List.mem_cons_of_mem _ h))
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hfirst
    simp only [hfirst, ite_true, productMag_cons] at hc hs ⊢
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs.1 (mag_nonneg _))
      (mul_lt_mul_of_pos_right hc hs.2)

/-- Soundness of the magnitude comparison step under its premises. Reusing a
premise for several copies needs just one proof of its truth. -/
theorem sound (hM : model_wf M) {p : Plan} (hok : p.ok = true)
    (hp : ∀ l ∈ p.premises, TrueIn M l.toEo) : TrueIn M p.conclusion.toEo := by
  simp only [Plan.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Option.any_eq_true] at hok
  obtain ⟨⟨⟨⟨_, hlen⟩, hfirst⟩, hsort⟩, _⟩ := hok
  obtain ⟨t, _, ⟨hn, _⟩, hfs⟩ := hsort
  have ht := numeric_sound hn
  obtain ⟨hx, he⟩ := mag_product hM ht hlen Factor.x (fun f hf => checked_smtTypeF (hfs f hf).1.2)
  obtain ⟨hy, he'⟩ := mag_product hM ht hlen Factor.y (fun f hf => checked_smtTypeF (hfs f hf).2)
  unfold conclusion
  rw [abs_true _ hx hy, he, he']
  apply compare_products hfirst
  intro f hf
  obtain ⟨⟨hk, ha⟩, hb⟩ := hfs f hf
  refine factor_valid hM ht hk (checked_smtTypeF ha) (checked_smtTypeF hb) ?_ ?_
  · rw [checkedArith, ha]; exact hn
  intro l hl
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp hf
  obtain rfl := List.eq_of_mem_replicate hm
  exact hp l (List.mem_flatMap.mpr ⟨_, hg, hl⟩)

omit [LogosFacts] in
theorem bool_type {p : Plan} (hok : p.ok = true) : HasBoolType p.conclusion.toEo := by
  exact checkedBool_sound (n := p.conclusion) (Bool.and_eq_true_iff.mp hok).2

end Telos.MultAbs
