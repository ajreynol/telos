import Telos.Core.Theory.Strings.ArithBounds
import TelosProofs.Core.Theory.Arith.PolyNorm
import TelosProofs.Core.Template

/-!
# Checking polynomials of lengths

Read each monomial of the native polynomial as a multivariate monomial
whose variables are length terms. The two normalizers have the same
polynomial value. In the well-formed CPC normal form, every entry has
a nonzero coefficient and therefore inherits the variable and sign checks.
-/

open Eo Smtm SmtEval MvPolynomial

namespace Telos.ArithBounds
open PolyNorm Node Template

private def Lengths (d : Term →₀ ℕ) : Prop :=
  ∀ x, d x ≠ 0 → ∃ s, x = .Apply (.UOp .str_len) s

private def Good (signs : Bool) (p : P) : Prop :=
  ∀ d, (signs = true → 0 ≤ p.coeff d) ∧ (p.coeff d ≠ 0 → Lengths d)

private theorem lengthValue (s : Node) :
    V (len s).toEo = X (len s).toEo := by
  rw [show (len s).toEo = .Apply (.UOp .str_len) s.toEo from toEo_spine1 rfl _]
  unfold V
  rw [__get_arith_poly_norm]
  rw [show __eo_is_q (__eo_to_q (.Apply (.UOp .str_len) s.toEo)) = .Boolean false from rfl,
    PolyNorm.ite_false]
  simp [coeffOf, native_mk_rational]
  all_goals simp

private theorem monoLengths {xs : List Node} (h : xs.all isLength = true) :
    ∃ d, Lengths d ∧ monoV xs = monomial d 1 := by
  induction xs with
  | nil => exact ⟨0, by simp [Lengths], by simp [monoV]⟩
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨d, hd, he⟩ := ih h.2
    have hx := h.1
    unfold isLength at hx
    split at hx
    · rename_i s
      refine ⟨Finsupp.single (len s).toEo 1 + d, ?_, ?_⟩
      · intro t ht
        by_cases e : (len s).toEo = t
        · exact ⟨s.toEo, e.symm.trans (toEo_spine1 rfl _)⟩
        · exact hd t (by simpa [Finsupp.single_apply, e] using ht)
      · change V (len s).toEo * monoV xs = _
        rw [lengthValue, he, X, monomial_mul_monomial, one_mul]
    · contradiction

private theorem goodEmbed {signs : Bool} {p : Arith.Poly}
    (h : p.all (fun (xs, c) => (!signs || decide (0 ≤ c)) && xs.all isLength) = true) :
    Good signs (embedT p) := by
  induction p with
  | nil => simp [Good]
  | cons e p ih =>
    obtain ⟨xs, c⟩ := e
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨d, hd, he⟩ := monoLengths h.1.2
    intro t
    have hp := ih h.2 t
    rw [embedT_cons, he, C_mul_monomial, mul_one, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_monomial]
    by_cases ht : d = t
    · subst t
      simp only [↓reduceIte]
      exact ⟨fun hs => add_nonneg (by simpa [hs] using h.1.1) (hp.1 hs), fun _ => hd⟩
    · simpa [ht] using hp

private theorem goodTail {signs : Bool} {v c : Term} {es : List (Term × Term)}
    (hw : WfEntries ((v, c) :: es)) (h : Good signs (sumE ((v, c) :: es))) :
    Good signs (sumE es) := by
  intro t
  by_cases ht : expOf v = t
  · subst t
    have hz : (sumE es).coeff (expOf v) = 0 := by
      apply coeff_sumE_of_not_mem hw.head_vars es hw.tail.vars
      intro f hf e
      exact (ne_of_lt (List.rel_of_pairwise_cons hw.2 hf)) e
    simp [hz]
  · simpa only [sumE_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      ite_eq_right ht, zero_add] using h t

private theorem stripLengths (v c p : Term) (hv : IsVars v) (hl : Lengths (expOf v)) :
    __str_arith_entail_simple_rec (eoApp2 ._at__at_poly (eoApp2 ._at__at_mon v c) p) =
      __eo_ite (__eo_is_neg c) (.Boolean false) (__str_arith_entail_simple_rec p) := by
  fun_induction toL v with
  | case1 a l ih =>
    rw [expOf_cons] at hl
    obtain ⟨s, rfl⟩ := hl a (by simp)
    rw [eoApp2, eoApp2, __str_arith_entail_simple_rec]
    exact ih hv.2 (fun t ht => hl t (by simp only [Finsupp.add_apply]; omega))
  | case2 v hn =>
    unfold IsVars at hv
    split at hv
    · exact absurd rfl (hn _ _)
    · rw [eoApp2, eoApp2, __str_arith_entail_simple_rec]
    · contradiction

private theorem goodResult {signs : Bool} (p : Term) (hw : WfPoly p)
    (h : Good signs (sumE (entries p))) :
    ∃ b, __str_arith_entail_simple_rec p = .Boolean b ∧ (signs = true → b = true) := by
  fun_induction entries p with
  | case1 v c p ih =>
    have he : WfEntries ((v, c) :: entries p) := hw.2
    have hg := h (expOf v)
    rw [coeff_sumE_head he] at hg
    have hl := hg.2 he.head_coeff
    obtain ⟨b, hb, hsign⟩ := ih ⟨hw.1, he.tail⟩ (goodTail he h)
    obtain ⟨q, hq, _⟩ := (he.1 (v,c) List.mem_cons_self).2
    change c = .Rational q at hq
    have hs := stripLengths v c p he.head_vars.1 hl
    unfold eoApp2 at hs
    rw [hs, hb, hq]
    by_cases hn : q < 0
    · refine ⟨false, ?_, fun hs => False.elim (not_lt_of_ge ?_ hn)⟩
      · simp [__eo_is_neg, native_qlt, native_mk_rational, hn, PolyNorm.ite_true]
      · simpa [hq, coeffOf] using hg.1 hs
    · exact ⟨b, by simp [__eo_is_neg, native_qlt, native_mk_rational, hn, PolyNorm.ite_false], hsign⟩
  | case2 p hn =>
    have hp := hw.1
    unfold IsPoly at hp
    split at hp
    · exact absurd rfl (hn _ _ _)
    · exact ⟨true, by rw [__str_arith_entail_simple_rec], fun _ => rfl⟩
    · contradiction

theorem polynomialResult {a : Node} {signs : Bool} (h : polynomial signs a = true) :
    ∃ b, __str_arith_entail_simple_rec (__get_arith_poly_norm a.toEo) = .Boolean b ∧
      (signs = true → b = true) := by
  simp only [polynomial, Bool.and_eq_true, beq_iff_eq] at h
  have hn := get_norm_ne_stuck a.toEo (.inl (Node.checkedType_sound h.1))
  have hw := get_norm_wf a.toEo hn
  apply goodResult _ hw
  rw [← polyVal_eq_sumE _ hw.1, ← V, (polyOf_val a hn).2]
  exact goodEmbed h.2

theorem polynomialTrue {a : Node} (h : polynomial true a = true) :
    __str_arith_entail_simple_rec (__get_arith_poly_norm a.toEo) = .Boolean true := by
  obtain ⟨_, he, hb⟩ := polynomialResult h
  rw [he, hb rfl]

end Telos.ArithBounds
