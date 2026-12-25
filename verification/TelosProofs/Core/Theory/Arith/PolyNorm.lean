import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Cpc.Logos
import Cpc.SmtTranslate
import Telos.Core.Step.StaticCommands
import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Arith.PolyNorm
import Telos.Core.Step.Certified
import TelosProofs.Core.LogosFacts
import TelosProofs.Core.TermOrder

/-!
# Logos's arithmetic normal form is canonical

`arith_poly_norm` accepts `(= a b)` when `__get_arith_poly_norm a` and
`__get_arith_poly_norm b` are the same term. To show statically that it accepts
an equation, it is enough to show that the two normal forms have the same
*value*, read as a polynomial over the atoms (`get_norm_eq_of_polyVal_eq`):

* `polyVal` reads a polynomial term (`@@poly`, `@@mon`, `eo` lists of variables)
  as an element of `MvPolynomial Term ℚ`. Logos's operations `__poly_add`,
  `__poly_neg`, `__mon_mul_mon` and `__mvar_mul_mvar` are addition, negation
  and multiplication on values (`polyVal_add`, …). These need no property of
  the term order.
* Logos sums the normal forms of a `+` chain's summands pairwise, from an `eo`
  list (`__poly_sum`), and multiplies through lists of runs
  (`__poly_mul_mon_runs`, `__poly_mul_list`): from well-formed polynomials these
  compute the well-formed sum or product (`poly_sum_spec`, `poly_mul_spec`).
* `WfPoly`: monomials in strictly decreasing order (`native_tcmp`), each a list
  of variables in decreasing order, with nonzero rational coefficients.
  `__get_arith_poly_norm` only produces well-formed polynomials (`get_norm_wf`,
  with its summands, by their mutual induction: `norm_ok`).
* Well-formed polynomials with the same value are equal
  (`WfPoly.eq_of_polyVal_eq`). This is where the order laws of
  `TelosProofs.Core.TermOrder` are used.

So any normalizer whose output has the same polynomial value as its input, by
whatever algorithm, produces equations `arith_poly_norm` accepts. The rest of the
file shows this of telos's normalizer `arithNorm` (`Telos/Core/Theory/Arith/PolyNorm.lean`):

* The normal form of a term of type `Int` or `Real` is not stuck
  (`get_norm_ne_stuck`).
* `V t` is the value of `t`'s normal form. For the operators telos decomposes,
  it is computed from the values of the arguments (`V_plus`, …), and for `+` and
  `*` through their typed nils (`V_chain_plus`, `V_typedNil_plus`, …).
* `embedT` is the value of a telos polynomial, its leaves read by `V`. telos's
  polynomial operations are ring operations on it (`add_val`, `mul_val`, …),
  `polyOf` has the value of its node (`polyOf_val`), and rendering keeps the
  value (`V_toNode`).
* Hence `n` and `arithNorm n` have the same normal form (`arithNorm_get_norm`),
  and the one-step command list `arith_poly_norm` proves `(= n (arithNorm n))`
  (`arithNorm_provesEq_of_typeof`, completed in `ArithNorm.lean`).
-/
set_option linter.internalConstructors false
-- Proof-script lints: these proofs are checked, not style-reviewed.
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Eo SmtEval MvPolynomial

namespace Telos.PolyNorm

abbrev P := MvPolynomial Term ℚ

/-! ## Values of Logos's polynomial terms -/

/-- The coefficient a monomial carries. Only rationals occur in normal forms; the
other cases are chosen so that the homomorphism lemmas hold on any input. -/
def coeffOf : Term → ℚ
  | .Rational q => q
  | _ => 0

/-- The product of the variables of a monomial (an `eo` list). -/
noncomputable def varsVal : Term → P
  | .Apply (.Apply .__eo_List_cons a) l => X a * varsVal l
  | _ => 1

noncomputable def monVal : Term → P
  | .Apply (.Apply (.UOp UserOp._at__at_mon) vs) c => C (coeffOf c) * varsVal vs
  | _ => 0

noncomputable def polyVal : Term → P
  | .Apply (.Apply (.UOp UserOp._at__at_poly) m) p => monVal m + polyVal p
  | _ => 0

@[simp] theorem polyVal_cons (m p : Term) :
    polyVal (.Apply (.Apply (.UOp UserOp._at__at_poly) m) p) = monVal m + polyVal p := rfl
@[simp] theorem polyVal_zero : polyVal (.UOp UserOp._at__at_poly_zero) = 0 := rfl
@[simp] theorem monVal_mon (vs c : Term) :
    monVal (.Apply (.Apply (.UOp UserOp._at__at_mon) vs) c) = C (coeffOf c) * varsVal vs := rfl
@[simp] theorem varsVal_cons (a l : Term) :
    varsVal (.Apply (.Apply .__eo_List_cons a) l) = X a * varsVal l := rfl
@[simp] theorem varsVal_nil : varsVal .__eo_List_nil = 1 := rfl

/-! ## Helpers about Eunoia's primitive operations -/

theorem mk_apply_of_ne {f x : Term} (h : __eo_mk_apply f x ≠ .Stuck) :
    f ≠ .Stuck ∧ x ≠ .Stuck ∧ __eo_mk_apply f x = .Apply f x := by
  cases f <;> cases x <;> simp_all [__eo_mk_apply]

theorem ite_cases {c x y : Term} (h : __eo_ite c x y ≠ .Stuck) :
    (c = .Boolean true ∧ __eo_ite c x y = x) ∨ (c = .Boolean false ∧ __eo_ite c x y = y) := by
  simp only [__eo_ite, native_ite, native_teq] at h ⊢
  by_cases h1 : c = .Boolean true
  · simp [h1]
  · by_cases h2 : c = .Boolean false
    · simp [h2]
    · simp [h1, h2] at h

theorem coeffOf_add {c₁ c₂ : Term} (h : __eo_add c₁ c₂ ≠ .Stuck) :
    coeffOf (__eo_add c₁ c₂) = coeffOf c₁ + coeffOf c₂ := by
  cases c₁ <;> cases c₂ <;> simp_all [__eo_add, coeffOf, native_qplus, __eo_requires, native_ite,
    native_teq]

theorem coeffOf_mul {c₁ c₂ : Term} (h : __eo_mul c₁ c₂ ≠ .Stuck) :
    coeffOf (__eo_mul c₁ c₂) = coeffOf c₁ * coeffOf c₂ := by
  cases c₁ <;> cases c₂ <;> simp_all [__eo_mul, coeffOf, native_qmult, __eo_requires, native_ite,
    native_teq]

theorem coeffOf_neg {c : Term} (h : __eo_neg c ≠ .Stuck) : coeffOf (__eo_neg c) = - coeffOf c := by
  cases c <;> simp_all [__eo_neg, coeffOf, native_qneg]

/-! ## The polynomial operations are ring operations on values -/

theorem polyVal_neg : ∀ p : Term, __poly_neg p ≠ .Stuck → polyVal (__poly_neg p) = - polyVal p := by
  intro p h
  fun_induction __poly_neg p with
  | case1 => simp [polyVal]
  | case2 a c p ih =>
    obtain ⟨h1, h2, e1⟩ := mk_apply_of_ne h
    obtain ⟨-, h3, e2⟩ := mk_apply_of_ne h1
    obtain ⟨-, h4, e3⟩ := mk_apply_of_ne h3
    rw [e1, e2, e3, polyVal, ih h2, polyVal, monVal, monVal, coeffOf_neg h4]
    simp only [map_neg]; ring
  | case3 p hp => exact absurd rfl h

theorem eo_eq_of_ne {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) :
    __eo_eq a b = .Boolean (decide (b = a)) := by
  cases a <;> cases b <;> simp_all [__eo_eq, native_teq]

theorem add_eq_zero_coeff {c₁ c₂ : Term} (h : __eo_add c₁ c₂ = .Rational (native_mk_rational 0 1)) :
    coeffOf c₁ + coeffOf c₂ = 0 := by
  have hne : __eo_add c₁ c₂ ≠ .Stuck := by rw [h]; simp
  rw [← coeffOf_add hne, h]; simp [coeffOf, native_mk_rational]

theorem polyVal_add : ∀ p q : Term, __poly_add p q ≠ .Stuck →
    polyVal (__poly_add p q) = polyVal p + polyVal q := by
  intro p q h
  fun_induction __poly_add p q with
  | case1 => exact absurd rfl h
  | case2 => exact absurd rfl h
  | case3 a1 c1 p1 a2 c2 p2 v0 v1 v2 v3 v4 ih1 ih2 ih3 =>
    rcases ite_cases h with ⟨hc, e⟩ | ⟨hc, e⟩ <;> rw [e] at h ⊢
    · -- Same monomial: add the coefficients.
      have ha1 : a1 ≠ .Stuck := by rintro rfl; simp [__eo_eq] at hc
      have ha2 : a2 ≠ .Stuck := by rintro rfl; cases a1 <;> simp [__eo_eq] at hc
      rw [eo_eq_of_ne ha1 ha2] at hc
      have ha : a2 = a1 := by simpa using hc
      subst ha
      rcases ite_cases h with ⟨hz, e2⟩ | ⟨hz, e2⟩ <;> rw [e2] at h ⊢
      · have hv4 : v4 ≠ .Stuck := by rintro hv; simp [hv, __eo_eq] at hz
        rw [eo_eq_of_ne hv4 (by simp)] at hz
        have hz' : v4 = .Rational (native_mk_rational 0 1) := by simpa [eq_comm] using hz
        have hsum := add_eq_zero_coeff hz'
        rw [ih1 h]
        simp only [polyVal, monVal]
        have hz0 : C (coeffOf c1) * varsVal a2 + C (coeffOf c2) * varsVal a2 = (0 : P) := by
          rw [← add_mul, ← map_add, hsum]; simp
        linear_combination -hz0
      · obtain ⟨h1, h2, e3⟩ := mk_apply_of_ne h
        obtain ⟨-, h3, e4⟩ := mk_apply_of_ne h1
        obtain ⟨-, h4, e5⟩ := mk_apply_of_ne h3
        rw [e3, e4, e5, polyVal, ih1 h2]
        simp only [v0, polyVal, monVal]
        rw [show coeffOf v4 = coeffOf c1 + coeffOf c2 from coeffOf_add h4, map_add]
        ring
    · rcases ite_cases h with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h ⊢
      · obtain ⟨-, h2, e3⟩ := mk_apply_of_ne h
        rw [e3, polyVal, ih2 h2]
        simp only [v0, v1, v2, polyVal]
        ring
      · obtain ⟨-, h2, e3⟩ := mk_apply_of_ne h
        rw [e3, polyVal, ih3 h2]
        simp only [v0, v1, v2, polyVal]
        ring
  | case4 p => simp [polyVal]
  | case5 p _ => simp [polyVal]
  | case6 => exact absurd rfl h

theorem varsVal_mul : ∀ a b : Term, __mvar_mul_mvar a b ≠ .Stuck →
    varsVal (__mvar_mul_mvar a b) = varsVal a * varsVal b := by
  intro a b h
  fun_induction __mvar_mul_mvar a b with
  | case1 => exact absurd rfl h
  | case2 => exact absurd rfl h
  | case3 a1 a2 c1 c2 v0 v1 ih1 ih2 =>
    rcases ite_cases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h ⊢
    · obtain ⟨-, h2, e2⟩ := mk_apply_of_ne h
      rw [e2, varsVal, ih1 h2]; simp only [v0, v1, varsVal]; ring
    · obtain ⟨-, h2, e2⟩ := mk_apply_of_ne h
      rw [e2, varsVal, ih2 h2]; simp only [v0, v1, varsVal]; ring
  | case4 a2 _ => simp [varsVal]
  | case5 c2 _ _ => simp [varsVal]
  | case6 => exact absurd rfl h

theorem monVal_mul {m₁ m₂ : Term} (h : __mon_mul_mon m₁ m₂ ≠ .Stuck) :
    monVal (__mon_mul_mon m₁ m₂) = monVal m₁ * monVal m₂ := by
  unfold __mon_mul_mon at h ⊢
  split at h
  · obtain ⟨h1, h2, e1⟩ := mk_apply_of_ne h
    obtain ⟨-, h3, e2⟩ := mk_apply_of_ne h1
    rw [e1, e2, monVal, monVal, monVal, varsVal_mul _ _ h3, coeffOf_mul h2, map_mul]
    ring
  · exact absurd rfl h

theorem poly_add_args {p q : Term} (h : __poly_add p q ≠ .Stuck) : p ≠ .Stuck ∧ q ≠ .Stuck := by
  constructor <;> rintro rfl
  · simp [__poly_add] at h
  · cases p <;> simp [__poly_add] at h

end Telos.PolyNorm
namespace Telos.PolyNorm
open Telos.TermOrder

/-! ## Terms are linearly ordered by `termCmp` -/

theorem termCmp_gt_iff (a b : Term) : termCmp a b = .gt ↔ termCmp b a = .lt := by
  rw [termCmp_swap a b]; cases termCmp a b <;> simp [Ordering.swap]

theorem termCmp_lt_or_eq {a b : Term} (h : termCmp a b ≠ .gt) : termCmp a b = .lt ∨ a = b := by
  cases e : termCmp a b
  · exact Or.inl rfl
  · exact Or.inr ((termCmp_eq_iff a b).1 e)
  · exact absurd e h

instance termLinearOrder : LinearOrder Term where
  le a b := termCmp a b ≠ .gt
  lt a b := termCmp a b = .lt
  le_refl a := by simp [(termCmp_eq_iff a a).2 rfl]
  le_trans a b c h1 h2 := by
    rcases termCmp_lt_or_eq h1 with h1 | rfl
    · rcases termCmp_lt_or_eq h2 with h2 | rfl
      · rw [termCmp_trans a b c h1 h2]; simp
      · rw [h1]; simp
    · exact h2
  lt_iff_le_not_ge a b := by
    show termCmp a b = .lt ↔ termCmp a b ≠ .gt ∧ ¬ termCmp b a ≠ .gt
    simp only [ne_eq, termCmp_gt_iff b a]
    cases termCmp a b <;> simp
  le_antisymm a b h1 h2 := by
    rcases termCmp_lt_or_eq h1 with h1 | e
    · exact absurd ((termCmp_gt_iff b a).2 h1) h2
    · exact e
  le_total a b := by
    show termCmp a b ≠ .gt ∨ termCmp b a ≠ .gt
    simp only [ne_eq, termCmp_gt_iff b a]
    cases termCmp a b <;> simp
  toDecidableLE := fun a b => inferInstanceAs (Decidable (termCmp a b ≠ .gt))

theorem term_lt_iff (a b : Term) : a < b ↔ native_tcmp a b = true := by
  rw [native_tcmp_iff]; rfl

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder

/-! ## Canonicity of well-formed normal forms -/

/-- The variables of a monomial, as a list. -/
def toL : Term → List Term
  | .Apply (.Apply .__eo_List_cons a) l => a :: toL l
  | _ => []

/-- `v` is an `eo` list of (non-stuck) variables. -/
def IsVars : Term → Prop
  | .Apply (.Apply .__eo_List_cons a) l => a ≠ .Stuck ∧ IsVars l
  | .__eo_List_nil => True
  | _ => False

/-- A well-formed monomial: a list of variables, largest first, with repeats. -/
def WfVars (v : Term) : Prop := IsVars v ∧ (toL v).Pairwise (· ≥ ·)

/-- The exponent vector of a monomial. -/
noncomputable def expOf (v : Term) : Term →₀ ℕ := Multiset.toFinsupp (toL v : Multiset Term)

theorem toL_cons (a l : Term) : toL (.Apply (.Apply .__eo_List_cons a) l) = a :: toL l := rfl

theorem expOf_cons (a l : Term) :
    expOf (.Apply (.Apply .__eo_List_cons a) l) = Finsupp.single a 1 + expOf l := by
  rw [expOf, expOf, toL_cons, ← Multiset.cons_coe, ← Multiset.singleton_add,
    Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

theorem varsVal_eq_monomial (v : Term) : varsVal v = monomial (expOf v) 1 := by
  fun_induction varsVal v with
  | case1 a l ih =>
    rw [ih, expOf_cons, X, monomial_mul_monomial, one_mul]
  | case2 v hv =>
    have : toL v = [] := by unfold toL; split <;> simp_all
    simp [expOf, this]

theorem eq_of_toL_eq : ∀ {v w : Term}, IsVars v → IsVars w → toL v = toL w → v = w := by
  intro v w hv hw h
  fun_induction toL v generalizing w with
  | case1 a l ih =>
    unfold IsVars at hv
    unfold IsVars at hw; split at hw
    · next b m =>
      simp only [toL_cons, List.cons.injEq] at h
      rw [h.1, ih hv.2 hw.2 h.2]
    · simp [toL] at h
    · exact hw.elim
  | case2 v hv' =>
    unfold IsVars at hv; split at hv
    · next a l => exact absurd rfl (hv' a l)
    · unfold IsVars at hw; split at hw
      · next b m => simp [toL] at h
      · rfl
      · exact hw.elim
    · exact hv.elim

theorem expOf_inj {v w : Term} (hv : WfVars v) (hw : WfVars w) (h : expOf v = expOf w) : v = w := by
  apply eq_of_toL_eq hv.1 hw.1
  have hm : (toL v : Multiset Term) = (toL w : Multiset Term) := Multiset.toFinsupp.injective h
  exact List.Perm.eq_of_pairwise' hv.2 hw.2 (Multiset.coe_eq_coe.1 hm)

/-- The entries `(variables, coefficient)` of a polynomial term. -/
def entries : Term → List (Term × Term)
  | .Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c)) p =>
    (v, c) :: entries p
  | _ => []

/-- `p` is a polynomial term: monomials ending in `@@poly_zero`. -/
def IsPoly : Term → Prop
  | .Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon) _) _)) p =>
    IsPoly p
  | .UOp UserOp._at__at_poly_zero => True
  | _ => False

/-- Well-formed entries: monomials in decreasing order, each well formed, with
nonzero rational coefficients. -/
def WfEntries (E : List (Term × Term)) : Prop :=
  (∀ e ∈ E, WfVars e.1 ∧ ∃ q : ℚ, e.2 = .Rational q ∧ q ≠ 0) ∧ E.Pairwise (fun e f => f.1 < e.1)

/-- A well-formed polynomial term: Logos's normal forms are these. -/
def WfPoly (p : Term) : Prop := IsPoly p ∧ WfEntries (entries p)

noncomputable def sumE (E : List (Term × Term)) : P :=
  (E.map fun e => monomial (expOf e.1) (coeffOf e.2)).sum

theorem sumE_cons (e : Term × Term) (E : List (Term × Term)) :
    sumE (e :: E) = monomial (expOf e.1) (coeffOf e.2) + sumE E := by
  simp [sumE]

theorem polyVal_eq_sumE (p : Term) (hp : IsPoly p) : polyVal p = sumE (entries p) := by
  fun_induction entries p with
  | case1 v c p ih =>
    rw [polyVal_cons, monVal_mon, sumE_cons, ← ih hp, varsVal_eq_monomial, C_mul_monomial, mul_one]
  | case2 p hp' =>
    unfold IsPoly at hp; split at hp
    · next v c q => exact absurd rfl (hp' v c q)
    · simp [sumE]
    · exact hp.elim

theorem coeff_sumE_of_not_mem {v : Term} (hv : WfVars v) :
    ∀ E : List (Term × Term), (∀ e ∈ E, WfVars e.1) → (∀ e ∈ E, e.1 ≠ v) →
      (sumE E).coeff (expOf v) = 0
  | [], _, _ => by simp [sumE]
  | e :: E, hw, hne => by
    rw [sumE_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_sumE_of_not_mem hv E (fun f hf => hw f (by simp [hf])) (fun f hf => hne f (by simp [hf]))]
    have : expOf e.1 ≠ expOf v := fun h => hne e (by simp) (expOf_inj (hw e (by simp)) hv h)
    simp [this]

theorem WfEntries.tail {e : Term × Term} {E : List (Term × Term)} (h : WfEntries (e :: E)) :
    WfEntries E :=
  ⟨fun f hf => h.1 f (List.mem_cons_of_mem e hf), (List.pairwise_cons.1 h.2).2⟩

theorem WfEntries.head_vars {v c : Term} {E : List (Term × Term)} (h : WfEntries ((v, c) :: E)) :
    WfVars v := (h.1 (v, c) List.mem_cons_self).1

theorem WfEntries.head_coeff {v c : Term} {E : List (Term × Term)} (h : WfEntries ((v, c) :: E)) :
    coeffOf c ≠ 0 := by
  obtain ⟨q, hq, hq0⟩ := (h.1 (v, c) List.mem_cons_self).2
  subst hq; exact hq0

theorem WfEntries.vars {E : List (Term × Term)} (h : WfEntries E) : ∀ e ∈ E, WfVars e.1 :=
  fun e he => (h.1 e he).1

theorem coeff_sumE_head {v c : Term} {E : List (Term × Term)} (h : WfEntries ((v, c) :: E)) :
    (sumE ((v, c) :: E)).coeff (expOf v) = coeffOf c := by
  have hz : (sumE E).coeff (expOf v) = 0 := by
    apply coeff_sumE_of_not_mem h.head_vars E h.tail.vars
    intro f hf e
    have := List.rel_of_pairwise_cons h.2 hf
    rw [e] at this; exact lt_irrefl _ this
  rw [sumE_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), hz, add_zero]

/-- Every monomial of `(w, d) :: E` is below `v`, so `v`'s coefficient there is zero. -/
theorem coeff_sumE_of_lt {v : Term} (hv : WfVars v) {w d : Term} {E : List (Term × Term)}
    (h : WfEntries ((w, d) :: E)) (hlt : w < v) : (sumE ((w, d) :: E)).coeff (expOf v) = 0 := by
  apply coeff_sumE_of_not_mem hv _ h.vars
  intro f hf e
  rcases List.mem_cons.1 hf with rfl | hf
  · exact (ne_of_lt hlt) e
  · have := List.rel_of_pairwise_cons h.2 hf
    rw [e] at this; exact lt_asymm this hlt

theorem entries_eq : ∀ E F : List (Term × Term), WfEntries E → WfEntries F → sumE E = sumE F → E = F
  | [], [], _, _, _ => rfl
  | [], (w, d) :: F, _, hF, h => by
    have := coeff_sumE_head hF
    rw [← h] at this
    exact absurd (by simpa [sumE] using this.symm) hF.head_coeff
  | (v, c) :: E, [], hE, _, h => by
    have := coeff_sumE_head hE
    rw [h] at this
    exact absurd (by simpa [sumE] using this.symm) hE.head_coeff
  | (v, c) :: E, (w, d) :: F, hE, hF, h => by
    have hvw : v = w := by
      rcases lt_trichotomy v w with hlt | heq | hgt
      · have h1 := coeff_sumE_head hF
        rw [← h, coeff_sumE_of_lt hF.head_vars hE hlt] at h1
        exact absurd h1.symm hF.head_coeff
      · exact heq
      · have h1 := coeff_sumE_head hE
        rw [h, coeff_sumE_of_lt hE.head_vars hF hgt] at h1
        exact absurd h1.symm hE.head_coeff
    subst hvw
    have hcd : c = d := by
      have h1 := coeff_sumE_head hE
      rw [h, coeff_sumE_head hF] at h1
      obtain ⟨q, hq, -⟩ := (hE.1 (v, c) List.mem_cons_self).2
      obtain ⟨r, hr, -⟩ := (hF.1 (v, d) List.mem_cons_self).2
      subst hq hr; simp only [coeffOf] at h1; rw [h1]
    subst hcd
    rw [entries_eq E F hE.tail hF.tail (by rw [sumE_cons, sumE_cons] at h; exact add_left_cancel h)]

theorem eq_of_entries_eq : ∀ {p q : Term}, IsPoly p → IsPoly q → entries p = entries q → p = q := by
  intro p q hp hq h
  fun_induction entries p generalizing q with
  | case1 v c p ih =>
    unfold IsPoly at hp hq; split at hq
    · next w d q' =>
      simp only [entries, List.cons.injEq, Prod.mk.injEq] at h
      rw [h.1.1, h.1.2, ih hp hq h.2]
    · simp [entries] at h
    · exact hq.elim
  | case2 p hp' =>
    unfold IsPoly at hp; split at hp
    · next v c q' => exact absurd rfl (hp' v c q')
    · unfold IsPoly at hq; split at hq
      · simp [entries] at h
      · rfl
      · exact hq.elim
    · exact hp.elim

/-- **Canonicity**: well-formed polynomial terms with the same value are equal. -/
theorem WfPoly.eq_of_polyVal_eq {p q : Term} (hp : WfPoly p) (hq : WfPoly q)
    (h : polyVal p = polyVal q) : p = q := by
  rw [polyVal_eq_sumE p hp.1, polyVal_eq_sumE q hq.1] at h
  exact eq_of_entries_eq hp.1 hq.1 (entries_eq _ _ hp.2 hq.2 h)

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder

/-! ## Logos's operations produce well-formed polynomials -/

@[simp] theorem entries_cons (v c p : Term) :
    entries (.Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c)) p) =
      (v, c) :: entries p := rfl
@[simp] theorem entries_zero : entries (.UOp UserOp._at__at_poly_zero) = [] := rfl
@[simp] theorem isPoly_cons (v c p : Term) :
    IsPoly (.Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c)) p) ↔
      IsPoly p := Iff.rfl
@[simp] theorem isPoly_zero : IsPoly (.UOp UserOp._at__at_poly_zero) := trivial

theorem WfPoly.zero : WfPoly (.UOp UserOp._at__at_poly_zero) := ⟨trivial, by simp [WfEntries]⟩

theorem WfPoly.cons {v c p : Term} :
    WfPoly (.Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c)) p) ↔
      WfVars v ∧ (∃ q : ℚ, c = .Rational q ∧ q ≠ 0) ∧ WfPoly p ∧ ∀ e ∈ entries p, e.1 < v := by
  simp only [WfPoly, WfEntries, entries_cons, isPoly_cons, List.forall_mem_cons, List.pairwise_cons]
  tauto

theorem cmp_true {a b : Term} (h : __eo_cmp a b = .Boolean true) : a < b := by
  rw [term_lt_iff]
  cases a <;> cases b <;> simp_all [__eo_cmp]

theorem cmp_false {a b : Term} (h : __eo_cmp a b = .Boolean false) : ¬ a < b := by
  rw [term_lt_iff]
  cases a <;> cases b <;> simp_all [__eo_cmp]

theorem rat_zero_eq : native_mk_rational 0 1 = (0 : ℚ) := by
  simp [native_mk_rational]

/-- `__poly_add` keeps polynomials well formed, and adds no monomial above a bound
of both arguments. -/
theorem poly_add_wf : ∀ p q : Term, WfPoly p → WfPoly q → __poly_add p q ≠ .Stuck →
    WfPoly (__poly_add p q) ∧ ∀ b, (∀ e ∈ entries p, e.1 < b) → (∀ e ∈ entries q, e.1 < b) →
      ∀ e ∈ entries (__poly_add p q), e.1 < b := by
  intro p q hp hq h
  fun_induction __poly_add p q with
  | case1 => exact absurd rfl h
  | case2 => exact absurd rfl h
  | case3 a1 c1 p1 a2 c2 p2 v0 v1 v2 v3 v4 ih1 ih2 ih3 =>
    obtain ⟨hv1, ⟨q1, rfl, hq1⟩, hp1, hlt1⟩ := WfPoly.cons.1 hp
    obtain ⟨hv2, ⟨q2, rfl, hq2⟩, hp2, hlt2⟩ := WfPoly.cons.1 hq
    rcases ite_cases h with ⟨hc, e⟩ | ⟨hc, e⟩ <;> rw [e] at h ⊢
    · have ha1 : a1 ≠ .Stuck := by rintro rfl; simp [__eo_eq] at hc
      have ha2 : a2 ≠ .Stuck := by rintro rfl; cases a1 <;> simp [__eo_eq] at hc
      rw [eo_eq_of_ne ha1 ha2] at hc
      have ha : a2 = a1 := by simpa using hc
      subst ha
      rcases ite_cases h with ⟨_, e2⟩ | ⟨hz, e2⟩ <;> rw [e2] at h ⊢
      · obtain ⟨w, hb⟩ := ih1 hp1 hp2 h
        exact ⟨w, fun b hb1 hb2 => hb b (fun f hf => hb1 f (by simp [hf]))
          (fun f hf => hb2 f (by simp [hf]))⟩
      · obtain ⟨h1, h2, e3⟩ := mk_apply_of_ne h
        obtain ⟨-, h3, e4⟩ := mk_apply_of_ne h1
        obtain ⟨-, -, e5⟩ := mk_apply_of_ne h3
        obtain ⟨w, hb⟩ := ih1 hp1 hp2 h2
        have hv4 : v4 = .Rational (q1 + q2) := by simp [v4, __eo_add, native_qplus]
        have hne : q1 + q2 ≠ 0 := by
          intro h0; rw [hv4, h0, ← rat_zero_eq] at hz; simp [__eo_eq, native_teq] at hz
        rw [e3, e4, e5]
        refine ⟨WfPoly.cons.2 ⟨hv2, ⟨q1 + q2, hv4, hne⟩, w, hb a2 hlt1 hlt2⟩, ?_⟩
        intro b hb1 hb2 f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact hb1 (a2, .Rational q1) List.mem_cons_self
        · exact hb b (fun g hg => hb1 g (by simp [hg])) (fun g hg => hb2 g (by simp [hg])) f hf
    · rcases ite_cases h with ⟨hc2, e2⟩ | ⟨hc2, e2⟩ <;> rw [e2] at h ⊢
      · -- `a2 < a1`: the head of `p` comes first.
        have hlt := cmp_true hc2
        obtain ⟨-, h2, e3⟩ := mk_apply_of_ne h
        have hq' : WfPoly (v2.Apply p2) := hq
        obtain ⟨w, hb⟩ := ih2 hp1 hq' h2
        rw [e3]
        refine ⟨WfPoly.cons.2 ⟨hv1, ⟨q1, rfl, hq1⟩, w, hb a1 hlt1 ?_⟩, ?_⟩
        · intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hlt
          · exact lt_trans (hlt2 f hf) hlt
        · intro b hb1 hb2 f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hb1 _ (by simp)
          · exact hb b (fun g hg => hb1 g (by simp [hg])) hb2 f hf
      · -- `a1 < a2`: the head of `q` comes first.
        have hne : a1 ≠ a2 := by
          intro e'; subst e'
          have ha1 : a1 ≠ .Stuck := by rintro rfl; exact hv1.1
          rw [eo_eq_of_ne ha1 ha1] at hc; simp at hc
        have hlt : a1 < a2 := lt_of_le_of_ne (not_lt.1 (cmp_false hc2)) hne
        obtain ⟨-, h2, e3⟩ := mk_apply_of_ne h
        have hp' : WfPoly (v1.Apply p1) := hp
        obtain ⟨w, hb⟩ := ih3 hp' hp2 h2
        rw [e3]
        refine ⟨WfPoly.cons.2 ⟨hv2, ⟨q2, rfl, hq2⟩, w, hb a2 ?_ hlt2⟩, ?_⟩
        · intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hlt
          · exact lt_trans (hlt1 f hf) hlt
        · intro b hb1 hb2 f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact hb2 _ (by simp)
          · exact hb b hb1 (fun g hg => hb2 g (by simp [hg])) f hf
  | case4 p => exact ⟨hq, fun b _ hb2 => hb2⟩
  | case5 p _ => exact ⟨hp, fun b hb1 _ => hb1⟩
  | case6 => exact absurd rfl h

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder

theorem poly_neg_wf : ∀ p : Term, WfPoly p → __poly_neg p ≠ .Stuck →
    WfPoly (__poly_neg p) ∧ ∀ b, (∀ e ∈ entries p, e.1 < b) → ∀ e ∈ entries (__poly_neg p), e.1 < b := by
  intro p hp h
  fun_induction __poly_neg p with
  | case1 => exact ⟨WfPoly.zero, fun _ _ e he => by simp at he⟩
  | case2 a c p ih =>
    obtain ⟨hv, ⟨q, rfl, hq⟩, hp1, hlt⟩ := WfPoly.cons.1 hp
    obtain ⟨h1, h2, e1⟩ := mk_apply_of_ne h
    obtain ⟨-, h3, e2⟩ := mk_apply_of_ne h1
    obtain ⟨-, -, e3⟩ := mk_apply_of_ne h3
    obtain ⟨w, hb⟩ := ih hp1 h2
    rw [e1, e2, e3]
    refine ⟨WfPoly.cons.2 ⟨hv, ⟨-q, by simp [__eo_neg, native_qneg], neg_ne_zero.2 hq⟩, w, hb a hlt⟩, ?_⟩
    intro b hb1 f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hb1 (a, .Rational q) List.mem_cons_self
    · exact hb b (fun g hg => hb1 g (by simp [hg])) f hf
  | case3 p hp' => exact absurd rfl h

@[simp] theorem toL_nil : toL .__eo_List_nil = [] := rfl

theorem WfVars.nil : WfVars .__eo_List_nil := ⟨trivial, by simp⟩

theorem WfVars.cons {a l : Term} :
    WfVars (.Apply (.Apply .__eo_List_cons a) l) ↔ a ≠ .Stuck ∧ WfVars l ∧ ∀ x ∈ toL l, x ≤ a := by
  simp only [WfVars, IsVars, toL_cons, List.pairwise_cons, ge_iff_le]
  tauto

theorem mvar_mul_wf : ∀ a b : Term, WfVars a → WfVars b → __mvar_mul_mvar a b ≠ .Stuck →
    WfVars (__mvar_mul_mvar a b) ∧ ∀ u, (∀ x ∈ toL a, x ≤ u) → (∀ x ∈ toL b, x ≤ u) →
      ∀ x ∈ toL (__mvar_mul_mvar a b), x ≤ u := by
  intro a b ha hb h
  fun_induction __mvar_mul_mvar a b with
  | case1 => exact absurd rfl h
  | case2 => exact absurd rfl h
  | case3 a1 a2 c1 c2 v0 v1 ih1 ih2 =>
    obtain ⟨ha1, ha2, hle1⟩ := WfVars.cons.1 ha
    obtain ⟨hc1, hc2, hle2⟩ := WfVars.cons.1 hb
    rcases ite_cases h with ⟨hc, e⟩ | ⟨hc, e⟩ <;> rw [e] at h ⊢
    · have hlt := cmp_true hc
      obtain ⟨-, h2, e2⟩ := mk_apply_of_ne h
      obtain ⟨w, hbd⟩ := ih1 ha2 hb h2
      rw [e2]
      refine ⟨WfVars.cons.2 ⟨ha1, w, hbd a1 hle1 ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_of_lt hlt
        · exact le_trans (hle2 x hx) (le_of_lt hlt)
      · intro u hu1 hu2 x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hu1 _ List.mem_cons_self
        · exact hbd u (fun y hy => hu1 y (List.mem_cons_of_mem _ hy)) hu2 x hx
    · have hle : a1 ≤ c1 := not_lt.1 (cmp_false hc)
      obtain ⟨-, h2, e2⟩ := mk_apply_of_ne h
      obtain ⟨w, hbd⟩ := ih2 ha hc2 h2
      rw [e2]
      refine ⟨WfVars.cons.2 ⟨hc1, w, hbd c1 ?_ hle2⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hle
        · exact le_trans (hle1 x hx) hle
      · intro u hu1 hu2 x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hu2 _ List.mem_cons_self
        · exact hbd u hu1 (fun y hy => hu2 y (List.mem_cons_of_mem _ hy)) x hx
  | case4 a2 _ => exact ⟨ha, fun u hu _ => hu⟩
  | case5 c2 _ _ => exact ⟨hb, fun u _ hu => hu⟩
  | case6 => exact absurd rfl h

/-- A well-formed monomial: well-formed variables and a nonzero rational coefficient. -/
def WfMon (m : Term) : Prop :=
  ∃ v c, m = .Apply (.Apply (.UOp UserOp._at__at_mon) v) c ∧ WfVars v ∧ ∃ q : ℚ, c = .Rational q ∧ q ≠ 0

theorem mon_mul_wf {m₁ m₂ : Term} (h1 : WfMon m₁) (h2 : WfMon m₂) (h : __mon_mul_mon m₁ m₂ ≠ .Stuck) :
    WfMon (__mon_mul_mon m₁ m₂) := by
  obtain ⟨v1, c1, rfl, hv1, q1, rfl, hq1⟩ := h1
  obtain ⟨v2, c2, rfl, hv2, q2, rfl, hq2⟩ := h2
  simp only [__mon_mul_mon] at h ⊢
  obtain ⟨h3, -, e1⟩ := mk_apply_of_ne h
  obtain ⟨-, h4, e2⟩ := mk_apply_of_ne h3
  rw [e1, e2]
  exact ⟨_, _, rfl, (mvar_mul_wf v1 v2 hv1 hv2 h4).1, q1 * q2,
    by simp [__eo_mul, native_qmult], mul_ne_zero hq1 hq2⟩

theorem WfPoly.single {m : Term} (hm : WfMon m) :
    WfPoly (.Apply (.Apply (.UOp UserOp._at__at_poly) m) (.UOp UserOp._at__at_poly_zero)) := by
  obtain ⟨v, c, rfl, hv, hc⟩ := hm
  exact WfPoly.cons.2 ⟨hv, hc, WfPoly.zero, by simp⟩

theorem WfPoly.of_poly {m p : Term} (h : WfPoly (.Apply (.Apply (.UOp UserOp._at__at_poly) m) p)) :
    WfMon m ∧ WfPoly p := by
  have hi := h.1
  unfold IsPoly at hi; split at hi
  · next v c q heq =>
    simp only [Term.Apply.injEq] at heq
    obtain ⟨⟨-, rfl⟩, rfl⟩ := heq
    obtain ⟨hv, hc, hp, -⟩ := WfPoly.cons.1 h
    exact ⟨⟨v, c, rfl, hv, hc⟩, hp⟩
  · next heq => cases heq
  · exact hi.elim

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder

theorem poly_neg_arg {p : Term} (h : __poly_neg p ≠ .Stuck) : p ≠ .Stuck := by
  rintro rfl; simp [__poly_neg] at h

theorem is_q_true {v : Term} (h : __eo_is_q v = .Boolean true) : ∃ q, v = .Rational q := by
  cases v <;> simp_all [__eo_is_q, __eo_is_q_internal, native_and, native_not, native_teq]

theorem not_eq_true {v w : Term} (hw : w ≠ .Stuck) (h : __eo_not (__eo_eq v w) = .Boolean true) :
    v ≠ w := by
  rintro rfl
  cases v <;> simp_all [__eo_not, __eo_eq, native_teq, native_not]

theorem is_eq_false {v w : Term} (_hv : v ≠ .Stuck) (_hw : w ≠ .Stuck)
    (h : __eo_is_eq v w = .Boolean false) : v ≠ w := by
  rintro rfl; simp_all [__eo_is_eq, native_and, native_not, native_teq]

theorem WfVars.single {a : Term} (ha : a ≠ .Stuck) :
    WfVars (.Apply (.Apply .__eo_List_cons a) .__eo_List_nil) :=
  WfVars.cons.2 ⟨ha, WfVars.nil, by simp⟩

theorem WfPoly.atom {t : Term} (ht : t ≠ .Stuck) :
    WfPoly (.Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon)
      (.Apply (.Apply .__eo_List_cons t) .__eo_List_nil)) (.Rational (native_mk_rational 1 1))))
      (.UOp UserOp._at__at_poly_zero)) :=
  WfPoly.single ⟨_, _, rfl, WfVars.single ht, _, rfl, by simp [native_mk_rational]⟩

/-- The constant monomial `1/q` of a division by a nonzero constant `q`. -/
theorem wfMon_qdiv {v : Term}
    (hc : __eo_ite (__eo_is_q v) (__eo_not (__eo_eq v (.Rational (native_mk_rational 0 1))))
      (.Boolean false) = .Boolean true)
    (h : __eo_mk_apply (.Apply (.UOp UserOp._at__at_mon) .__eo_List_nil)
      (__eo_qdiv (.Rational (native_mk_rational 1 1)) v) ≠ .Stuck) :
    WfMon (__eo_mk_apply (.Apply (.UOp UserOp._at__at_mon) .__eo_List_nil)
      (__eo_qdiv (.Rational (native_mk_rational 1 1)) v)) := by
  have hq : __eo_is_q v = .Boolean true := by
    rcases ite_cases (show __eo_ite (__eo_is_q v) _ (.Boolean false) ≠ .Stuck by rw [hc]; simp)
      with ⟨h1, -⟩ | ⟨-, e⟩
    · exact h1
    · rw [e] at hc; cases hc
  obtain ⟨q, rfl⟩ := is_q_true hq
  have hne : q ≠ 0 := by
    have hn : __eo_not (__eo_eq (.Rational q) (.Rational (native_mk_rational 0 1))) = .Boolean true := by
      simpa [__eo_ite, native_ite, native_teq, hq] using hc
    have := not_eq_true (by simp) hn
    rw [rat_zero_eq] at this; simpa using this
  obtain ⟨-, -, e⟩ := mk_apply_of_ne h
  rw [e]
  refine ⟨_, _, rfl, WfVars.nil, 1 / q, ?_, by simpa using hne⟩
  simp [__eo_qdiv, native_ite, native_qeq, native_qdiv_total, native_mk_rational, hne, Ne.symm hne]

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm

/-! ## The normal form of an arithmetic term is not stuck -/

theorem mk_apply_eq {f x : Term} (hf : f ≠ .Stuck) (hx : x ≠ .Stuck) :
    __eo_mk_apply f x = .Apply f x := by
  cases f <;> cases x <;> simp_all [__eo_mk_apply]

theorem mk_apply_ne_stuck {f x : Term} (hf : f ≠ .Stuck) (hx : x ≠ .Stuck) :
    __eo_mk_apply f x ≠ .Stuck := by
  rw [mk_apply_eq hf hx]; simp

theorem ite_true (x y : Term) : __eo_ite (.Boolean true) x y = x := by
  simp [__eo_ite, native_ite, native_teq]

theorem ite_false (x y : Term) : __eo_ite (.Boolean false) x y = y := by
  simp [__eo_ite, native_ite, native_teq]

theorem IsVars.ne_stuck {v : Term} (h : IsVars v) : v ≠ .Stuck := by
  rintro rfl; exact h

theorem cmp_eq (a b : Term) (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) :
    __eo_cmp a b = .Boolean (native_tcmp a b) := by
  cases a <;> cases b <;> simp_all [__eo_cmp]

theorem isPoly_cases {p : Term} (h : IsPoly p) :
    p = .UOp UserOp._at__at_poly_zero ∨
      ∃ v c r, p = .Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c)) r := by
  unfold IsPoly at h; split at h
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl rfl
  · exact h.elim

theorem poly_add_ne_stuck : ∀ p q : Term, WfPoly p → WfPoly q → __poly_add p q ≠ .Stuck := by
  intro p q hp hq
  fun_induction __poly_add p q with
  | case1 => exact absurd hp.1 (by simp [IsPoly])
  | case2 => exact absurd hq.1 (by simp [IsPoly])
  | case3 a1 c1 p1 a2 c2 p2 v0 v1 v2 v3 v4 ih1 ih2 ih3 =>
    obtain ⟨hv1, ⟨q1, rfl, hq1⟩, hp1, hlt1⟩ := WfPoly.cons.1 hp
    obtain ⟨hv2, ⟨q2, rfl, hq2⟩, hp2, hlt2⟩ := WfPoly.cons.1 hq
    have ha1 := hv1.1.ne_stuck
    have ha2 := hv2.1.ne_stuck
    rw [eo_eq_of_ne ha1 ha2]
    by_cases e : a2 = a1
    · subst e
      have hv4 : v4 = .Rational (q1 + q2) := by simp [v4, __eo_add, native_qplus]
      simp only [decide_true, ite_true]
      rw [eo_eq_of_ne (by rw [hv4]; simp) (by simp)]
      by_cases hz : Term.Rational (native_mk_rational 0 1) = v4
      · simp only [hz, decide_true, ite_true]; exact ih1 hp1 hp2
      · simp only [hz, decide_false, ite_false]
        refine mk_apply_ne_stuck (mk_apply_ne_stuck (by simp) (mk_apply_ne_stuck (by simp [v0])
          (by rw [hv4]; simp))) (ih1 hp1 hp2)
    · simp only [e, decide_false, ite_false]
      rw [cmp_eq _ _ ha2 ha1]
      cases native_tcmp a2 a1
      · rw [ite_false]; exact mk_apply_ne_stuck (by simp [v2]) (ih3 hp hp2)
      · rw [ite_true]; exact mk_apply_ne_stuck (by simp [v1]) (ih2 hp1 hq)
  | case4 p => exact fun h => by subst h; exact hq.1
  | case5 p _ => exact fun h => by subst h; exact hp.1
  | case6 p q _ _ hcc hzp hzq =>
    exfalso
    rcases isPoly_cases hp.1 with rfl | ⟨v, c, r, rfl⟩
    · exact hzp rfl
    · rcases isPoly_cases hq.1 with rfl | ⟨w, d, t, rfl⟩
      · exact hzq rfl
      · exact hcc v c r w d t rfl rfl

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm

theorem poly_neg_ne_stuck : ∀ p : Term, WfPoly p → __poly_neg p ≠ .Stuck := by
  intro p hp
  fun_induction __poly_neg p with
  | case1 => simp
  | case2 a c p ih =>
    obtain ⟨-, ⟨q, rfl, -⟩, hp1, -⟩ := WfPoly.cons.1 hp
    exact mk_apply_ne_stuck (mk_apply_ne_stuck (by simp)
      (mk_apply_ne_stuck (by simp) (by simp [__eo_neg]))) (ih hp1)
  | case3 p hz hc =>
    exfalso
    rcases isPoly_cases hp.1 with rfl | ⟨v, c, r, rfl⟩
    · exact hz rfl
    · exact hc v c r rfl

theorem isVars_cases {v : Term} (h : IsVars v) :
    v = .__eo_List_nil ∨ ∃ a l, v = .Apply (.Apply .__eo_List_cons a) l := by
  unfold IsVars at h; split at h
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact h.elim

theorem mvar_mul_ne_stuck : ∀ a b : Term, WfVars a → WfVars b → __mvar_mul_mvar a b ≠ .Stuck := by
  intro a b ha hb
  fun_induction __mvar_mul_mvar a b with
  | case1 => exact absurd ha.1 (by simp [IsVars])
  | case2 => exact absurd hb.1 (by simp [IsVars])
  | case3 a1 a2 c1 c2 v0 v1 ih1 ih2 =>
    obtain ⟨ha1, ha2, -⟩ := WfVars.cons.1 ha
    obtain ⟨hc1, hc2, -⟩ := WfVars.cons.1 hb
    rw [cmp_eq _ _ hc1 ha1]
    cases native_tcmp c1 a1
    · rw [ite_false]; exact mk_apply_ne_stuck (by simp [v1]) (ih2 ha hc2)
    · rw [ite_true]; exact mk_apply_ne_stuck (by simp [v0]) (ih1 ha2 hb)
  | case4 a2 _ => exact ha.1.ne_stuck
  | case5 c2 _ _ => exact hb.1.ne_stuck
  | case6 a b _ _ hcc hnb hna =>
    exfalso
    rcases isVars_cases ha.1 with rfl | ⟨x, l, rfl⟩
    · exact hna rfl
    · rcases isVars_cases hb.1 with rfl | ⟨y, m, rfl⟩
      · exact hnb rfl
      · exact hcc x l y m rfl rfl

theorem mon_mul_ne_stuck {m₁ m₂ : Term} (h1 : WfMon m₁) (h2 : WfMon m₂) : __mon_mul_mon m₁ m₂ ≠ .Stuck := by
  obtain ⟨v1, c1, rfl, hv1, q1, rfl, -⟩ := h1
  obtain ⟨v2, c2, rfl, hv2, q2, rfl, -⟩ := h2
  simp only [__mon_mul_mon]
  exact mk_apply_ne_stuck (mk_apply_ne_stuck (by simp) (mvar_mul_ne_stuck _ _ hv1 hv2))
    (by simp [__eo_mul])

/-! ## Sums and products through lists of polynomials

Logos sums the polynomials of an `eo` list pairwise (`__poly_sum`), and
multiplies through lists of runs, each a well-formed polynomial
(`__poly_runs_cons`, `__poly_mul_mon_runs`, `__poly_mul_list`). As in Logos's
`PolyNormListSupport`, but keeping the order of the monomials: from
well-formed polynomials they compute a well-formed polynomial, whose value is
the sum or the product. -/

/-- A nil-terminated `eo` list of well-formed polynomials. -/
inductive WL : Term → Prop
  | nil : WL .__eo_List_nil
  | cons {q ps : Term} : WfPoly q → WL ps → WL (.Apply (.Apply .__eo_List_cons q) ps)

/-- The sum of the values of a list of polynomials. -/
noncomputable def lsum : Term → P
  | .Apply (.Apply .__eo_List_cons q) ps => polyVal q + lsum ps
  | _ => 0

/-- The length of an `eo` list. -/
def llen : Term → Nat
  | .Apply (.Apply .__eo_List_cons _) ps => llen ps + 1
  | _ => 0

@[simp] theorem lsum_cons (q ps : Term) :
    lsum (.Apply (.Apply .__eo_List_cons q) ps) = polyVal q + lsum ps := rfl
@[simp] theorem lsum_nil : lsum .__eo_List_nil = 0 := rfl
@[simp] theorem llen_cons (q ps : Term) : llen (.Apply (.Apply .__eo_List_cons q) ps) = llen ps + 1 := rfl
@[simp] theorem llen_nil : llen .__eo_List_nil = 0 := rfl

theorem WfPoly.ne_stuck {p : Term} (h : WfPoly p) : p ≠ .Stuck := by
  rintro rfl; exact h.1

theorem WL.ne_stuck {ps : Term} (h : WL ps) : ps ≠ .Stuck := by
  intro hs; cases h <;> cases hs

theorem poly_add_full {p q : Term} (hp : WfPoly p) (hq : WfPoly q) :
    WfPoly (__poly_add p q) ∧ polyVal (__poly_add p q) = polyVal p + polyVal q :=
  ⟨(poly_add_wf p q hp hq (poly_add_ne_stuck p q hp hq)).1, polyVal_add p q (poly_add_ne_stuck p q hp hq)⟩

theorem merge_pairs_spec : ∀ {ps : Term}, WL ps →
    WL (__poly_merge_pairs ps) ∧ lsum (__poly_merge_pairs ps) = lsum ps ∧
      2 * llen (__poly_merge_pairs ps) ≤ llen ps + 1
  | _, .nil => by
      refine ⟨?_, ?_, ?_⟩ <;> simp [__poly_merge_pairs, WL.nil]
  | _, .cons (q := q) hq .nil => by
      refine ⟨?_, ?_, ?_⟩ <;> simp [__poly_merge_pairs]
      exact WL.cons hq WL.nil
  | _, .cons (q := q1) hq1 (.cons (q := q2) (ps := ps) hq2 hps) => by
      obtain ⟨ihL, ihS, ihN⟩ := merge_pairs_spec hps
      obtain ⟨hAdd, hAddV⟩ := poly_add_full hq1 hq2
      rw [__poly_merge_pairs, mk_apply_eq (mk_apply_ne_stuck (by simp) hAdd.ne_stuck) ihL.ne_stuck,
        mk_apply_eq (by simp) hAdd.ne_stuck]
      refine ⟨WL.cons hAdd ihL, ?_, ?_⟩
      · simp [ihS, hAddV, add_assoc]
      · simp only [llen]; omega

theorem poly_sum_rec_spec :
    ∀ {f : Term}, WL f → ∀ {ps : Term}, WL ps → llen ps ≤ llen f + 1 →
      WfPoly (__poly_sum_rec f ps) ∧ polyVal (__poly_sum_rec f ps) = lsum ps := by
  intro f hf
  induction hf with
  | nil =>
      intro ps hps hLen
      cases hps with
      | nil => exact ⟨by simpa [__poly_sum_rec] using WfPoly.zero, by simp [__poly_sum_rec]⟩
      | cons hq hps' =>
          cases hps' with
          | nil => exact ⟨by simpa [__poly_sum_rec] using hq, by simp [__poly_sum_rec]⟩
          | cons _ _ => simp at hLen
  | @cons x f hx hf ih =>
      intro ps hps hLen
      have hfNe := hf.ne_stuck
      cases hps with
      | nil => exact ⟨by simpa [__poly_sum_rec] using WfPoly.zero, by simp [__poly_sum_rec]⟩
      | @cons q1 r hq1 hr =>
          cases hr with
          | nil => exact ⟨by simpa [__poly_sum_rec] using hq1, by simp [__poly_sum_rec]⟩
          | @cons q2 r2 hq2 hr2 =>
              have hps := WL.cons hq1 (WL.cons hq2 hr2)
              obtain ⟨hL, hS, hN⟩ := merge_pairs_spec hps
              have hStep :
                  __poly_sum_rec (.Apply (.Apply .__eo_List_cons x) f)
                      (.Apply (.Apply .__eo_List_cons q1) (.Apply (.Apply .__eo_List_cons q2) r2)) =
                    __poly_sum_rec f (__poly_merge_pairs
                      (.Apply (.Apply .__eo_List_cons q1) (.Apply (.Apply .__eo_List_cons q2) r2))) := by
                simp [__poly_sum_rec]
              rw [hStep, ← hS]
              apply ih hL
              simp only [llen] at hLen hN ⊢
              omega

theorem poly_sum_spec {ps : Term} (hps : WL ps) :
    WfPoly (__poly_sum ps) ∧ polyVal (__poly_sum ps) = lsum ps := by
  have hNe := hps.ne_stuck
  have h := poly_sum_rec_spec hps hps (by omega)
  simpa [__poly_sum, hNe] using h

theorem poly_sum_arg {ps : Term} (h : __poly_sum ps ≠ .Stuck) : ps ≠ .Stuck := by
  rintro rfl; simp [__poly_sum] at h

/-- Consing a monomial onto the runs: onto the first run if it is above its
head, else as a run of its own. -/
theorem runs_cons_spec {m ps : Term} (hm : WfMon m) (hps : WL ps) :
    WL (__poly_runs_cons m ps) ∧ lsum (__poly_runs_cons m ps) = monVal m + lsum ps := by
  obtain ⟨a, c, rfl, ha, hc⟩ := hm
  have haNe := ha.1.ne_stuck
  have hSingle := WfPoly.single ⟨a, c, rfl, ha, hc⟩
  cases hps with
  | nil =>
      simp only [__poly_runs_cons]
      exact ⟨WL.cons hSingle WL.nil, by simp⟩
  | @cons q r hq hr =>
      rcases isPoly_cases hq.1 with rfl | ⟨b, d, q2, rfl⟩
      · simp only [__poly_runs_cons]
        exact ⟨WL.cons hSingle (WL.cons hq hr), by simp⟩
      · obtain ⟨hb, -, -, hlt⟩ := WfPoly.cons.1 hq
        simp only [__poly_runs_cons, cmp_eq _ _ hb.1.ne_stuck haNe]
        cases hcmp : native_tcmp b a
        · rw [ite_false]
          exact ⟨WL.cons hSingle (WL.cons hq hr), by simp⟩
        · rw [ite_true]
          have hba : b < a := (term_lt_iff b a).2 hcmp
          refine ⟨WL.cons (WfPoly.cons.2 ⟨ha, hc, hq, ?_⟩) hr, by simp [add_assoc]⟩
          intro e he
          simp only [entries_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact hba
          · exact lt_trans (hlt e he) hba

theorem mul_mon_runs_spec {m : Term} (hm : WfMon m) {p : Term} (hp : WfPoly p) :
    WL (__poly_mul_mon_runs m p) ∧ lsum (__poly_mul_mon_runs m p) = monVal m * polyVal p := by
  induction m, p using __poly_mul_mon_runs.induct with
  | case1 t => obtain ⟨_, _, h, -⟩ := hm; cases h
  | case2 m1 hne => simp [__poly_mul_mon_runs, hne, WL.nil]
  | case3 m1 m2 p2 hne ih =>
      obtain ⟨hm2, hp2⟩ := WfPoly.of_poly hp
      obtain ⟨hL, hS⟩ := ih hm hp2
      have hmm := mon_mul_ne_stuck hm hm2
      have h := runs_cons_spec (mon_mul_wf hm hm2 hmm) hL
      simp only [__poly_mul_mon_runs, hne]
      refine ⟨h.1, ?_⟩
      rw [h.2, hS, monVal_mul hmm, polyVal_cons]; ring
  | case4 t x hx h0 hc =>
      exfalso
      rcases isPoly_cases hp.1 with rfl | ⟨v, c, r, rfl⟩
      · exact h0 rfl
      · exact hc _ _ rfl

/-- `__poly_sum (__poly_mul_mon_runs m p)`, which Logos's `$poly_mul_mon` stands for. -/
theorem poly_mul_mon_spec {m p : Term} (hm : WfMon m) (hp : WfPoly p) :
    WfPoly (__poly_sum (__poly_mul_mon_runs m p)) ∧
      polyVal (__poly_sum (__poly_mul_mon_runs m p)) = monVal m * polyVal p := by
  obtain ⟨hL, hS⟩ := mul_mon_runs_spec hm hp
  obtain ⟨hW, hD⟩ := poly_sum_spec hL
  exact ⟨hW, hD.trans hS⟩

theorem mul_mon_runs_arg {m p : Term} (h : __poly_sum (__poly_mul_mon_runs m p) ≠ .Stuck) :
    m ≠ .Stuck ∧ p ≠ .Stuck := by
  have h := poly_sum_arg h
  constructor <;> rintro rfl
  · simp [__poly_mul_mon_runs] at h
  · cases m <;> simp [__poly_mul_mon_runs] at h

theorem mul_list_spec {p : Term} (hp : WfPoly p) {p1 : Term} (hp1 : WfPoly p1) :
    WL (__poly_mul_list p1 p) ∧ lsum (__poly_mul_list p1 p) = polyVal p1 * polyVal p := by
  induction p1, p using __poly_mul_list.induct with
  | case1 t => exact absurd rfl hp.ne_stuck
  | case2 m p1 p hne ih =>
      obtain ⟨hm, hp1'⟩ := WfPoly.of_poly hp1
      obtain ⟨hW, hD⟩ := poly_mul_mon_spec hm hp
      obtain ⟨hL, hS⟩ := ih hp hp1'
      rw [__poly_mul_list, mk_apply_eq (mk_apply_ne_stuck (by simp) hW.ne_stuck) hL.ne_stuck,
        mk_apply_eq (by simp) hW.ne_stuck]
      refine ⟨WL.cons hW hL, ?_⟩
      · rw [lsum_cons, hD, hS, polyVal_cons]; ring
      · exact hne
  | case3 p hne => simp [__poly_mul_list, hne, WL.nil]
  | case4 t x hx hc h0 =>
      exfalso
      rcases isPoly_cases hp1.1 with rfl | ⟨v, c, r, rfl⟩
      · exact h0 rfl
      · exact hc _ _ rfl

theorem poly_mul_spec {p1 p : Term} (hp1 : WfPoly p1) (hp : WfPoly p) :
    WfPoly (__poly_mul p1 p) ∧ polyVal (__poly_mul p1 p) = polyVal p1 * polyVal p := by
  have hp1Ne := hp1.ne_stuck
  have hGen : __poly_mul p1 p = __poly_sum (__poly_mul_list p1 p) →
      WfPoly (__poly_mul p1 p) ∧ polyVal (__poly_mul p1 p) = polyVal p1 * polyVal p := by
    intro hEq
    obtain ⟨hL, hS⟩ := mul_list_spec hp hp1
    obtain ⟨hW, hD⟩ := poly_sum_spec hL
    rw [hEq]; exact ⟨hW, hD.trans hS⟩
  rcases isPoly_cases hp.1 with rfl | ⟨v, c, r, rfl⟩
  · exact hGen (by simp [__poly_mul, hp1Ne])
  · obtain ⟨hm, hr⟩ := WfPoly.of_poly hp
    rcases isPoly_cases hr.1 with rfl | ⟨w, d, t, rfl⟩
    · obtain ⟨hW, hD⟩ := poly_mul_mon_spec hm hp1
      have hEq : __poly_mul p1 (.Apply (.Apply (.UOp UserOp._at__at_poly)
          (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c)) (.UOp UserOp._at__at_poly_zero)) =
          __poly_sum (__poly_mul_mon_runs (.Apply (.Apply (.UOp UserOp._at__at_mon) v) c) p1) := by
        simp [__poly_mul, hp1Ne]
      rw [hEq, polyVal_cons, polyVal_zero]
      exact ⟨hW, by rw [hD]; ring⟩
    · exact hGen (by simp [__poly_mul, hp1Ne])

theorem poly_mul_args {p q : Term} (h : __poly_mul p q ≠ .Stuck) : p ≠ .Stuck ∧ q ≠ .Stuck := by
  constructor <;> rintro rfl
  · simp [__poly_mul] at h
  · cases p <;> simp [__poly_mul] at h

/-! ## The normal form is well formed

`__get_arith_poly_norm` sums the normal forms of the summands of a `+` chain
(`__get_arith_poly_norm_summands`): the two are proven together, by their
mutual induction. -/

/-- The summands of `t`, if not stuck, are well-formed polynomials adding up to
the value of `t`'s normal form, which is not stuck. -/
def SummandsOk (t : Term) : Prop :=
  __get_arith_poly_norm_summands t ≠ .Stuck →
    WL (__get_arith_poly_norm_summands t) ∧ __get_arith_poly_norm t ≠ .Stuck ∧
      lsum (__get_arith_poly_norm_summands t) = polyVal (__get_arith_poly_norm t)

/-- `t`'s normal form, if not stuck, is well formed. -/
def NormOk (t : Term) : Prop := __get_arith_poly_norm t ≠ .Stuck → WfPoly (__get_arith_poly_norm t)

/-- A term that is not a sum is its only summand. -/
theorem summandsOk_of {t : Term} (hw : NormOk t) (hs : t = .Stuck → False)
    (hp : ∀ a1 a2, t = .Apply (.Apply (.UOp .plus) a1) a2 → False) : SummandsOk t := by
  intro h
  rw [__get_arith_poly_norm_summands.eq_3 t hs hp] at h ⊢
  obtain ⟨h1, -, -⟩ := mk_apply_of_ne h
  obtain ⟨-, h2, -⟩ := mk_apply_of_ne h1
  rw [mk_apply_eq (mk_apply_ne_stuck (by simp) h2) (by simp), mk_apply_eq (by simp) h2]
  exact ⟨WL.cons (hw h2) WL.nil, h2, by simp⟩

theorem gn_plus (a b : Term) : __get_arith_poly_norm (.Apply (.Apply (.UOp .plus) a) b) =
    __poly_sum (__get_arith_poly_norm_summands (.Apply (.Apply (.UOp .plus) a) b)) := by
  rw [__get_arith_poly_norm, __get_arith_poly_norm_summands]

theorem summandsOk_plus {a b : Term} (ha : NormOk a) (hb : SummandsOk b) :
    SummandsOk (.Apply (.Apply (.UOp .plus) a) b) := by
  intro h
  have e : __get_arith_poly_norm_summands (.Apply (.Apply (.UOp .plus) a) b) =
      __eo_mk_apply (__eo_mk_apply .__eo_List_cons (__get_arith_poly_norm a))
        (__get_arith_poly_norm_summands b) := by
    rw [__get_arith_poly_norm_summands]
  rw [e] at h
  obtain ⟨h1, h2, -⟩ := mk_apply_of_ne h
  obtain ⟨-, h3, -⟩ := mk_apply_of_ne h1
  obtain ⟨hL2, -, -⟩ := hb h2
  have e' : __get_arith_poly_norm_summands (.Apply (.Apply (.UOp .plus) a) b) =
      .Apply (.Apply .__eo_List_cons (__get_arith_poly_norm a)) (__get_arith_poly_norm_summands b) := by
    rw [e, mk_apply_eq (mk_apply_ne_stuck (by simp) h3) h2, mk_apply_eq (by simp) h3]
  have hL := WL.cons (ha h3) hL2
  obtain ⟨hW, hV⟩ := poly_sum_spec hL
  rw [gn_plus, e']
  exact ⟨hL, hW.ne_stuck, hV.symm⟩

theorem normOk_plus {a b : Term} (h : SummandsOk (.Apply (.Apply (.UOp .plus) a) b)) :
    NormOk (.Apply (.Apply (.UOp .plus) a) b) := by
  intro hn
  rw [gn_plus] at hn ⊢
  exact (poly_sum_spec (h (poly_sum_arg hn)).1).1

theorem norm_ok : ∀ t : Term, NormOk t ∧ SummandsOk t := by
  intro t
  induction t using __get_arith_poly_norm.induct
    (motive1 := SummandsOk) with
  | case1 => intro h; simp [__get_arith_poly_norm_summands] at h
  | case2 a b iha ihb => exact summandsOk_plus iha.1 ihb
  | case3 a hs hp ih => exact ih.2
  | case4 =>
    exact ⟨fun h => by simp [__get_arith_poly_norm] at h,
      fun h => by simp [__get_arith_poly_norm_summands] at h⟩
  | case5 a ih =>
    have hN : NormOk (.Apply (.UOp .__eoo_neg_2) a) := by
      intro h; rw [__get_arith_poly_norm] at h ⊢
      exact (poly_neg_wf _ (ih.1 (poly_neg_arg h)) h).1
    exact ⟨hN, summandsOk_of hN (by simp) (by simp)⟩
  | case6 a b iha ihb =>
    have hS := summandsOk_plus iha.1 ihb
    exact ⟨normOk_plus hS, hS⟩
  | case7 a b iha ihb =>
    have hN : NormOk (.Apply (.Apply (.UOp .neg) a) b) := by
      intro h; rw [__get_arith_poly_norm] at h ⊢
      obtain ⟨h1, h2⟩ := poly_add_args h
      exact (poly_add_wf _ _ (iha.1 h1) (poly_neg_wf _ (ihb.1 (poly_neg_arg h2)) h2).1 h).1
    exact ⟨hN, summandsOk_of hN (by simp) (by simp)⟩
  | case8 a b iha ihb =>
    have hN : NormOk (.Apply (.Apply (.UOp .mult) a) b) := by
      intro h; rw [__get_arith_poly_norm] at h ⊢
      obtain ⟨h1, h2⟩ := poly_mul_args h
      exact (poly_mul_spec (iha.1 h1) (ihb.1 h2)).1
    exact ⟨hN, summandsOk_of hN (by simp) (by simp)⟩
  | case9 a b ih =>
    have hN : NormOk (.Apply (.Apply (.UOp .qdiv) a) b) := by
      intro h; rw [__get_arith_poly_norm] at h ⊢
      rcases ite_cases h with ⟨hc, e⟩ | ⟨_, e⟩ <;> rw [e] at h ⊢
      · obtain ⟨hm, hp⟩ := mul_mon_runs_arg h
        exact (poly_mul_mon_spec (wfMon_qdiv hc hm) (ih.1 hp)).1
      · exact WfPoly.atom (by simp)
    exact ⟨hN, summandsOk_of hN (by simp) (by simp)⟩
  | case10 a b ih =>
    have hN : NormOk (.Apply (.Apply (.UOp .qdiv_total) a) b) := by
      intro h; rw [__get_arith_poly_norm] at h ⊢
      rcases ite_cases h with ⟨hc, e⟩ | ⟨_, e⟩ <;> rw [e] at h ⊢
      · obtain ⟨hm, hp⟩ := mul_mon_runs_arg h
        exact (poly_mul_mon_spec (wfMon_qdiv hc hm) (ih.1 hp)).1
      · exact WfPoly.atom (by simp)
    exact ⟨hN, summandsOk_of hN (by simp) (by simp)⟩
  | case11 a ih =>
    have hN : NormOk (.Apply (.UOp .to_real) a) := by
      intro h; rw [__get_arith_poly_norm] at h ⊢; exact ih.1 h
    exact ⟨hN, summandsOk_of hN (by simp) (by simp)⟩
  | case12 a hs h1 h2 h3 h4 h5 h6 h7 =>
    have hN : NormOk a := by
      intro h
      rw [__get_arith_poly_norm.eq_9 a hs h1 h2 h3 h4 h5 h6 h7] at h ⊢
      rcases ite_cases h with ⟨hc, e⟩ | ⟨_, e⟩ <;> rw [e] at h ⊢
      · obtain ⟨q, hq⟩ := is_q_true hc
        rcases ite_cases h with ⟨_, e2⟩ | ⟨hz, e2⟩ <;> rw [e2] at h ⊢
        · exact WfPoly.zero
        · have hne : __eo_to_q a ≠ .Rational (native_mk_rational 0 1) :=
            is_eq_false (by rw [hq]; simp) (by simp) hz
          obtain ⟨h1, -, e3⟩ := mk_apply_of_ne h
          obtain ⟨-, h2, e4⟩ := mk_apply_of_ne h1
          obtain ⟨-, -, e5⟩ := mk_apply_of_ne h2
          rw [e3, e4, e5]
          refine WfPoly.single ⟨_, _, rfl, WfVars.nil, q, hq, ?_⟩
          rintro rfl; rw [hq, rat_zero_eq] at hne; exact hne rfl
      · exact WfPoly.atom hs
    exact ⟨hN, summandsOk_of hN hs h2⟩

theorem get_norm_wf (t : Term) (h : __get_arith_poly_norm t ≠ .Stuck) :
    WfPoly (__get_arith_poly_norm t) := (norm_ok t).1 h

/-- **Logos's normal form is canonical**: two terms whose normal forms have the
same value have the same normal form. -/
theorem get_norm_eq_of_polyVal_eq {a b : Term} (ha : __get_arith_poly_norm a ≠ .Stuck)
    (hb : __get_arith_poly_norm b ≠ .Stuck)
    (h : polyVal (__get_arith_poly_norm a) = polyVal (__get_arith_poly_norm b)) :
    __get_arith_poly_norm a = __get_arith_poly_norm b :=
  (get_norm_wf a ha).eq_of_polyVal_eq (get_norm_wf b hb) h

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm

/-- The SMT type of a term's translation. -/
def smtty (t : Term) : SmtType := __smtx_typeof (__eo_to_smt t)

/-- An arithmetic type. -/
def ArithTy (T : SmtType) : Prop := T = .Int ∨ T = .Real

theorem smtty_stuck : smtty .Stuck = .None := by
  unfold smtty; rw [show __eo_to_smt .Stuck = SmtTerm.None from rfl]
  rw [__smtx_typeof.eq_def]

theorem smtty_uneg (a : Term) : smtty (.Apply (.UOp .__eoo_neg_2) a) =
    __smtx_typeof_arith_overload_op_1 (smtty a) := by
  unfold smtty; rw [show __eo_to_smt (.Apply (.UOp .__eoo_neg_2) a) = SmtTerm.uneg (__eo_to_smt a) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem smtty_plus (a b : Term) : smtty (.Apply (.Apply (.UOp .plus) a) b) =
    __smtx_typeof_arith_overload_op_2 (smtty a) (smtty b) := by
  unfold smtty
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .plus) a) b) = SmtTerm.plus (__eo_to_smt a) (__eo_to_smt b) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem smtty_neg (a b : Term) : smtty (.Apply (.Apply (.UOp .neg) a) b) =
    __smtx_typeof_arith_overload_op_2 (smtty a) (smtty b) := by
  unfold smtty
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .neg) a) b) = SmtTerm.neg (__eo_to_smt a) (__eo_to_smt b) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem smtty_mult (a b : Term) : smtty (.Apply (.Apply (.UOp .mult) a) b) =
    __smtx_typeof_arith_overload_op_2 (smtty a) (smtty b) := by
  unfold smtty
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .mult) a) b) = SmtTerm.mult (__eo_to_smt a) (__eo_to_smt b) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem smtty_qdiv (a b : Term) : smtty (.Apply (.Apply (.UOp .qdiv) a) b) =
    __smtx_typeof_arith_overload_op_2_ret (smtty a) (smtty b) .Real := by
  unfold smtty
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .qdiv) a) b) = SmtTerm.qdiv (__eo_to_smt a) (__eo_to_smt b) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem smtty_qdiv_total (a b : Term) : smtty (.Apply (.Apply (.UOp .qdiv_total) a) b) =
    __smtx_typeof_arith_overload_op_2_ret (smtty a) (smtty b) .Real := by
  unfold smtty
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .qdiv_total) a) b) =
    SmtTerm.qdiv_total (__eo_to_smt a) (__eo_to_smt b) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem smtty_to_real (a : Term) : smtty (.Apply (.UOp .to_real) a) =
    native_ite (native_Teq (smtty a) .Int) .Real .None := by
  unfold smtty; rw [show __eo_to_smt (.Apply (.UOp .to_real) a) = SmtTerm.to_real (__eo_to_smt a) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem arith_op_1_inv {T : SmtType} (h : ArithTy (__smtx_typeof_arith_overload_op_1 T)) : ArithTy T := by
  unfold ArithTy at *; cases T <;> simp_all [__smtx_typeof_arith_overload_op_1]

theorem arith_op_2_inv {T U : SmtType} (h : ArithTy (__smtx_typeof_arith_overload_op_2 T U)) :
    ArithTy T ∧ ArithTy U := by
  unfold ArithTy at *; cases T <;> cases U <;> simp_all [__smtx_typeof_arith_overload_op_2]

theorem arith_op_2_ret_inv {T U : SmtType} (h : ArithTy (__smtx_typeof_arith_overload_op_2_ret T U .Real)) :
    ArithTy T ∧ ArithTy U := by
  unfold ArithTy at *; cases T <;> cases U <;> simp_all [__smtx_typeof_arith_overload_op_2_ret]

theorem to_real_inv {T : SmtType} (h : ArithTy (native_ite (native_Teq T .Int) .Real .None)) : ArithTy T := by
  unfold ArithTy at *; cases T <;> simp_all [native_ite, native_Teq]

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm

theorem is_q_bool (v : Term) : ∃ b, __eo_is_q v = .Boolean b := ⟨_, rfl⟩

theorem is_eq_bool (v w : Term) : ∃ b, __eo_is_eq v w = .Boolean b := ⟨_, rfl⟩

/-- The condition of a division by a constant is a Boolean. -/
theorem qdiv_cond_bool (v : Term) :
    ∃ b, __eo_ite (__eo_is_q v) (__eo_not (__eo_eq v (.Rational (native_mk_rational 0 1))))
      (.Boolean false) = .Boolean b := by
  obtain ⟨b, hb⟩ := is_q_bool v
  rw [hb]; cases b
  · exact ⟨false, ite_false _ _⟩
  · obtain ⟨q, rfl⟩ := is_q_true hb
    rw [ite_true, eo_eq_of_ne (by simp) (by simp)]
    exact ⟨_, rfl⟩

theorem qdiv_cond_true {v : Term}
    (hc : __eo_ite (__eo_is_q v) (__eo_not (__eo_eq v (.Rational (native_mk_rational 0 1))))
      (.Boolean false) = .Boolean true) : ∃ q : ℚ, v = .Rational q ∧ q ≠ 0 := by
  obtain ⟨b, hb⟩ := is_q_bool v
  rw [hb] at hc; cases b
  · rw [ite_false] at hc; cases hc
  · obtain ⟨q, rfl⟩ := is_q_true hb
    rw [ite_true] at hc
    refine ⟨q, rfl, ?_⟩
    have := not_eq_true (by simp) hc
    rintro rfl; exact this (by rw [rat_zero_eq])

/-- **The normal form of an arithmetic term is not stuck.** -/
theorem get_norm_ne_stuck : ∀ t : Term, ArithTy (smtty t) → __get_arith_poly_norm t ≠ .Stuck := by
  intro t
  induction t using __get_arith_poly_norm.induct
    (motive1 := fun t => ArithTy (smtty t) → __get_arith_poly_norm_summands t ≠ .Stuck) with
  | case1 => rename_i ht; rw [smtty_stuck] at ht; rcases ht with h | h <;> cases h
  | case4 => intro ht; rw [smtty_stuck] at ht; rcases ht with h | h <;> cases h
  | case2 a b iha ihb =>
    rename_i ht
    rw [smtty_plus] at ht
    obtain ⟨h1, h2⟩ := arith_op_2_inv ht
    rw [__get_arith_poly_norm_summands]
    exact mk_apply_ne_stuck (mk_apply_ne_stuck (by simp) (iha h1)) (ihb h2)
  | case3 a hs hp ih =>
    rename_i ht
    rw [__get_arith_poly_norm_summands.eq_3 a hs hp]
    exact mk_apply_ne_stuck (mk_apply_ne_stuck (by simp) (ih ht)) (by simp)
  | case5 a ih =>
    intro ht
    rw [smtty_uneg] at ht
    have h := ih (arith_op_1_inv ht)
    rw [__get_arith_poly_norm]
    exact poly_neg_ne_stuck _ (get_norm_wf a h)
  | case6 a b iha ihb =>
    intro ht
    have hs : __get_arith_poly_norm_summands (.Apply (.Apply (.UOp .plus) a) b) ≠ .Stuck := by
      rw [smtty_plus] at ht
      obtain ⟨h1, h2⟩ := arith_op_2_inv ht
      rw [__get_arith_poly_norm_summands]
      exact mk_apply_ne_stuck (mk_apply_ne_stuck (by simp) (iha h1)) (ihb h2)
    rw [gn_plus]
    exact (poly_sum_spec ((norm_ok _).2 hs).1).1.ne_stuck
  | case7 a b iha ihb =>
    intro ht
    rw [smtty_neg] at ht
    obtain ⟨h1, h2⟩ := arith_op_2_inv ht
    have hb := get_norm_wf b (ihb h2)
    rw [__get_arith_poly_norm]
    exact poly_add_ne_stuck _ _ (get_norm_wf a (iha h1))
      ((poly_neg_wf _ hb (poly_neg_ne_stuck _ hb)).1)
  | case8 a b iha ihb =>
    intro ht
    rw [smtty_mult] at ht
    obtain ⟨h1, h2⟩ := arith_op_2_inv ht
    rw [__get_arith_poly_norm]
    exact (poly_mul_spec (get_norm_wf a (iha h1)) (get_norm_wf b (ihb h2))).1.ne_stuck
  | case9 a b ih | case10 a b ih =>
    intro ht
    first | rw [smtty_qdiv] at ht | rw [smtty_qdiv_total] at ht
    obtain ⟨h1, -⟩ := arith_op_2_ret_inv ht
    rw [__get_arith_poly_norm]
    obtain ⟨c, hc⟩ := qdiv_cond_bool (__eo_to_q b)
    simp only [hc]; cases c
    · rw [ite_false]; simp
    · rw [ite_true]
      have hm : __eo_mk_apply (.Apply (.UOp UserOp._at__at_mon) .__eo_List_nil)
          (__eo_qdiv (.Rational (native_mk_rational 1 1)) (__eo_to_q b)) ≠ .Stuck := by
        obtain ⟨q, hq, hq0⟩ := qdiv_cond_true hc
        rw [hq]
        refine mk_apply_ne_stuck (by simp) ?_
        simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq0]
      exact (poly_mul_mon_spec (wfMon_qdiv hc hm) (get_norm_wf a (ih h1))).1.ne_stuck
  | case11 a ih =>
    intro ht
    rw [smtty_to_real] at ht
    rw [__get_arith_poly_norm]
    exact ih (to_real_inv ht)
  | case12 a hs h1 h2 h3 h4 h5 h6 h7 =>
    intro _
    rw [__get_arith_poly_norm.eq_9 a hs h1 h2 h3 h4 h5 h6 h7]
    obtain ⟨c, hc⟩ := is_q_bool (__eo_to_q a)
    rw [hc]; cases c
    · rw [ite_false]; simp
    · rw [ite_true]
      obtain ⟨q, hq⟩ := is_q_true hc
      obtain ⟨d, hd⟩ := is_eq_bool (__eo_to_q a) (.Rational (native_mk_rational 0 1))
      rw [hd]; cases d
      · rw [ite_false]
        exact mk_apply_ne_stuck (mk_apply_ne_stuck (by simp)
          (mk_apply_ne_stuck (by simp) (by rw [hq]; simp))) (by simp)
      · rw [ite_true]; simp

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm

/-! ## Values of normal forms, operator by operator -/

/-- The value of a term's normal form. -/
noncomputable def V (t : Term) : P := polyVal (__get_arith_poly_norm t)

/-- `t`'s normal form is not stuck. -/
def NS (t : Term) : Prop := __get_arith_poly_norm t ≠ .Stuck

theorem V_plus {a b : Term} (h : NS (.Apply (.Apply (.UOp .plus) a) b)) :
    NS a ∧ NS b ∧ V (.Apply (.Apply (.UOp .plus) a) b) = V a + V b := by
  unfold NS at h; rw [gn_plus] at h
  have hs := poly_sum_arg h
  obtain ⟨-, -, hS⟩ := (norm_ok _).2 hs
  have e : __get_arith_poly_norm_summands (.Apply (.Apply (.UOp .plus) a) b) =
      __eo_mk_apply (__eo_mk_apply .__eo_List_cons (__get_arith_poly_norm a))
        (__get_arith_poly_norm_summands b) := by
    rw [__get_arith_poly_norm_summands]
  rw [e] at hs
  obtain ⟨h1, h2, -⟩ := mk_apply_of_ne hs
  obtain ⟨-, h3, -⟩ := mk_apply_of_ne h1
  obtain ⟨-, hb, hSb⟩ := (norm_ok b).2 h2
  refine ⟨h3, hb, ?_⟩
  unfold V
  rw [← hS, e, mk_apply_eq (mk_apply_ne_stuck (by simp) h3) h2, mk_apply_eq (by simp) h3, lsum_cons, hSb]

theorem V_sub {a b : Term} (h : NS (.Apply (.Apply (.UOp .neg) a) b)) :
    NS a ∧ NS b ∧ V (.Apply (.Apply (.UOp .neg) a) b) = V a - V b := by
  unfold NS at h; rw [__get_arith_poly_norm] at h
  obtain ⟨h1, h2⟩ := poly_add_args h
  refine ⟨h1, poly_neg_arg h2, ?_⟩
  unfold V; rw [__get_arith_poly_norm, polyVal_add _ _ h, polyVal_neg _ h2]; ring

theorem V_mult {a b : Term} (h : NS (.Apply (.Apply (.UOp .mult) a) b)) :
    NS a ∧ NS b ∧ V (.Apply (.Apply (.UOp .mult) a) b) = V a * V b := by
  unfold NS at h; rw [__get_arith_poly_norm] at h
  obtain ⟨h1, h2⟩ := poly_mul_args h
  exact ⟨h1, h2, by
    unfold V; rw [__get_arith_poly_norm, (poly_mul_spec (get_norm_wf a h1) (get_norm_wf b h2)).2]⟩

theorem V_uneg {a : Term} (h : NS (.Apply (.UOp .__eoo_neg_2) a)) :
    NS a ∧ V (.Apply (.UOp .__eoo_neg_2) a) = - V a := by
  unfold NS at h; rw [__get_arith_poly_norm] at h
  exact ⟨poly_neg_arg h, by unfold V; rw [__get_arith_poly_norm, polyVal_neg _ h]⟩

theorem V_to_real {a : Term} (h : NS (.Apply (.UOp .to_real) a)) :
    NS a ∧ V (.Apply (.UOp .to_real) a) = V a := by
  unfold NS at h; rw [__get_arith_poly_norm] at h
  exact ⟨h, by unfold V; rw [__get_arith_poly_norm]⟩

/-- The condition of a division by the nonzero rational `q` holds. -/
theorem qdiv_cond_rat {q : ℚ} (hq : q ≠ 0) :
    __eo_ite (__eo_is_q (.Rational q)) (__eo_not (__eo_eq (.Rational q) (.Rational (native_mk_rational 0 1))))
      (.Boolean false) = .Boolean true := by
  rw [show __eo_is_q (.Rational q) = .Boolean true by simp [__eo_is_q, __eo_is_q_internal, native_and,
    native_not, native_teq], ite_true, eo_eq_of_ne (by simp) (by simp)]
  simp [__eo_not, native_not, rat_zero_eq, Ne.symm hq]

theorem V_qdiv_rat {a : Term} {q : ℚ} (hq : q ≠ 0) (h : NS (.Apply (.Apply (.UOp .qdiv) a) (.Rational q))) :
    NS a ∧ V (.Apply (.Apply (.UOp .qdiv) a) (.Rational q)) = C (1 / q) * V a := by
  unfold NS at h; rw [__get_arith_poly_norm] at h
  simp only [__eo_to_q] at h
  rw [qdiv_cond_rat hq, ite_true] at h
  obtain ⟨hm, ha⟩ := mul_mon_runs_arg h
  refine ⟨ha, ?_⟩
  unfold V; rw [__get_arith_poly_norm]; simp only [__eo_to_q]
  rw [qdiv_cond_rat hq, ite_true, (poly_mul_mon_spec (wfMon_qdiv (qdiv_cond_rat hq) hm) (get_norm_wf a ha)).2]
  rw [mk_apply_eq (by simp) (by simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq])]
  simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq, native_qdiv_total, coeffOf]

theorem V_qdiv_total_rat {a : Term} {q : ℚ} (hq : q ≠ 0)
    (h : NS (.Apply (.Apply (.UOp .qdiv_total) a) (.Rational q))) :
    NS a ∧ V (.Apply (.Apply (.UOp .qdiv_total) a) (.Rational q)) = C (1 / q) * V a := by
  unfold NS at h; rw [__get_arith_poly_norm] at h
  simp only [__eo_to_q] at h
  rw [qdiv_cond_rat hq, ite_true] at h
  obtain ⟨hm, ha⟩ := mul_mon_runs_arg h
  refine ⟨ha, ?_⟩
  unfold V; rw [__get_arith_poly_norm]; simp only [__eo_to_q]
  rw [qdiv_cond_rat hq, ite_true, (poly_mul_mon_spec (wfMon_qdiv (qdiv_cond_rat hq) hm) (get_norm_wf a ha)).2]
  rw [mk_apply_eq (by simp) (by simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq])]
  simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq, native_qdiv_total, coeffOf]

theorem V_qdiv_num {a : Term} {i : Int} (hi : i ≠ 0) (h : NS (.Apply (.Apply (.UOp .qdiv) a) (.Numeral i))) :
    NS a ∧ V (.Apply (.Apply (.UOp .qdiv) a) (.Numeral i)) = C (1 / (i : ℚ)) * V a := by
  have hq : (i : ℚ) ≠ 0 := by exact_mod_cast hi
  have e : __eo_to_q (.Numeral i) = .Rational (i : ℚ) := by
    simp [__eo_to_q, native_to_real, native_mk_rational]
  unfold NS at h; rw [__get_arith_poly_norm] at h
  rw [e, qdiv_cond_rat hq, ite_true] at h
  obtain ⟨hm, ha⟩ := mul_mon_runs_arg h
  refine ⟨ha, ?_⟩
  unfold V
  rw [__get_arith_poly_norm, e, qdiv_cond_rat hq, ite_true,
    (poly_mul_mon_spec (wfMon_qdiv (qdiv_cond_rat hq) hm) (get_norm_wf a ha)).2]
  rw [mk_apply_eq (by simp) (by simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq])]
  simp [__eo_qdiv, native_ite, native_qeq, native_mk_rational, Ne.symm hq, native_qdiv_total, coeffOf]

theorem gn_rational (q : ℚ) : __get_arith_poly_norm (.Rational q) =
    __eo_ite (__eo_is_q (.Rational q))
      (__eo_ite (__eo_is_eq (.Rational q) (.Rational (native_mk_rational 0 1))) (.UOp UserOp._at__at_poly_zero)
        (__eo_mk_apply (__eo_mk_apply (.UOp UserOp._at__at_poly)
          (__eo_mk_apply (.Apply (.UOp UserOp._at__at_mon) .__eo_List_nil) (.Rational q)))
          (.UOp UserOp._at__at_poly_zero)))
      (.Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon)
        (.Apply (.Apply .__eo_List_cons (.Rational q)) .__eo_List_nil)) (.Rational (native_mk_rational 1 1))))
        (.UOp UserOp._at__at_poly_zero)) := by
  rw [__get_arith_poly_norm] <;> simp [__eo_to_q]

theorem gn_numeral (i : Int) : __get_arith_poly_norm (.Numeral i) =
    __eo_ite (__eo_is_q (.Rational (i : ℚ)))
      (__eo_ite (__eo_is_eq (.Rational (i : ℚ)) (.Rational (native_mk_rational 0 1))) (.UOp UserOp._at__at_poly_zero)
        (__eo_mk_apply (__eo_mk_apply (.UOp UserOp._at__at_poly)
          (__eo_mk_apply (.Apply (.UOp UserOp._at__at_mon) .__eo_List_nil) (.Rational (i : ℚ))))
          (.UOp UserOp._at__at_poly_zero)))
      (.Apply (.Apply (.UOp UserOp._at__at_poly) (.Apply (.Apply (.UOp UserOp._at__at_mon)
        (.Apply (.Apply .__eo_List_cons (.Numeral i)) .__eo_List_nil)) (.Rational (native_mk_rational 1 1))))
        (.UOp UserOp._at__at_poly_zero)) := by
  rw [__get_arith_poly_norm] <;> simp [__eo_to_q, native_to_real, native_mk_rational]

theorem V_const_of {q : ℚ} {t : Term}
    (e : __get_arith_poly_norm t =
      __eo_ite (__eo_is_q (.Rational q))
        (__eo_ite (__eo_is_eq (.Rational q) (.Rational (native_mk_rational 0 1))) (.UOp UserOp._at__at_poly_zero)
          (__eo_mk_apply (__eo_mk_apply (.UOp UserOp._at__at_poly)
            (__eo_mk_apply (.Apply (.UOp UserOp._at__at_mon) .__eo_List_nil) (.Rational q)))
            (.UOp UserOp._at__at_poly_zero))) t') : V t = C q := by
  unfold V; rw [e]
  rw [show __eo_is_q (.Rational q) = .Boolean true by simp [__eo_is_q, __eo_is_q_internal, native_and,
    native_not, native_teq], ite_true]
  by_cases hq : q = 0
  · subst hq
    rw [show __eo_is_eq (.Rational 0) (.Rational (native_mk_rational 0 1)) = .Boolean true by
      simp [__eo_is_eq, native_and, native_not, native_teq, rat_zero_eq], ite_true]
    simp
  · rw [show __eo_is_eq (.Rational q) (.Rational (native_mk_rational 0 1)) = .Boolean false by
      simp [__eo_is_eq, native_and, native_not, native_teq, rat_zero_eq, Ne.symm hq], ite_false]
    rw [mk_apply_eq (f := .Apply (.UOp UserOp._at__at_mon) .__eo_List_nil) (x := .Rational q)
      (by simp) (by simp)]
    rw [mk_apply_eq (f := .UOp UserOp._at__at_poly) (by simp) (by simp)]
    rw [mk_apply_eq (by simp) (by simp)]
    simp [coeffOf]

theorem V_rational (q : ℚ) : V (.Rational q) = C q := V_const_of (gn_rational q)

theorem V_numeral (i : Int) : V (.Numeral i) = C (i : ℚ) := V_const_of (gn_numeral i)

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith

/-! ## Translations of the operators telos decomposes -/

theorem toEo_sub (a b : Node) : (Node.app (.kind .SUB) ⟨[a, b]⟩).toEo =
    .Apply (.Apply (.UOp .neg) a.toEo) b.toEo := by
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]

theorem toEo_neg (a : Node) : (Node.app (.kind .NEG) ⟨[a]⟩).toEo = .Apply (.UOp .__eoo_neg_2) a.toEo := by
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]

theorem toEo_to_real (a : Node) : (Node.app (.kind .TO_REAL) ⟨[a]⟩).toEo = .Apply (.UOp .to_real) a.toEo := by
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]

theorem toEo_div (a b : Node) : (Node.app (.kind .DIVISION) ⟨[a, b]⟩).toEo =
    .Apply (.Apply (.UOp .qdiv) a.toEo) b.toEo := by
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]

theorem toEo_add (cs : Array Node) : (Node.app (.kind .ADD) cs).toEo =
    if 2 ≤ cs.size then eoRightAssocNil .plus (typedNil .plus ((cs.toList.map Node.toEo).headD .Stuck))
      (cs.toList.map Node.toEo) else .Stuck := by
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval]

theorem toEo_mult (cs : Array Node) : (Node.app (.kind .MULT) cs).toEo =
    if 2 ≤ cs.size then eoRightAssocNil .mult (typedNil .mult ((cs.toList.map Node.toEo).headD .Stuck))
      (cs.toList.map Node.toEo) else .Stuck := by
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval]

theorem NS_stuck : ¬ NS .Stuck := by simp [NS, __get_arith_poly_norm]

theorem V_typedNil_plus (x : Term) (h : NS (typedNil .plus x)) : V (typedNil .plus x) = 0 := by
  unfold typedNil at *
  generalize __smtx_typeof (__eo_to_smt x) = T at *
  cases T
  case Int => rw [typedNilOfType, V_numeral]; simp
  case Real => rw [typedNilOfType, V_rational, rat_zero_eq]; simp
  all_goals exact absurd h (by simpa [typedNilOfType] using NS_stuck)

theorem V_typedNil_mult (x : Term) (h : NS (typedNil .mult x)) : V (typedNil .mult x) = 1 := by
  unfold typedNil at *
  generalize __smtx_typeof (__eo_to_smt x) = T at *
  cases T
  case Int => rw [typedNilOfType, V_numeral]; simp
  case Real => rw [typedNilOfType, V_rational]; simp [native_mk_rational]
  all_goals exact absurd h (by simpa [typedNilOfType] using NS_stuck)

theorem V_chain_plus {nil : Term} (hnil : NS nil → V nil = 0) :
    ∀ xs : List Term, NS (eoRightAssocNil .plus nil xs) →
      (∀ x ∈ xs, NS x) ∧ V (eoRightAssocNil .plus nil xs) = (xs.map V).sum
  | [], h => ⟨by simp, by rw [eoRightAssocNil] at h ⊢; simpa using hnil h⟩
  | x :: xs, h => by
    obtain ⟨h1, h2, e⟩ := V_plus (a := x) (b := eoRightAssocNil .plus nil xs) h
    obtain ⟨h3, e'⟩ := V_chain_plus hnil xs h2
    refine ⟨?_, ?_⟩
    · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h3 y hy
    · show V (eoApp2 .plus x _) = _
      rw [eoApp2, e, e']; simp

theorem V_chain_mult {nil : Term} (hnil : NS nil → V nil = 1) :
    ∀ xs : List Term, NS (eoRightAssocNil .mult nil xs) →
      (∀ x ∈ xs, NS x) ∧ V (eoRightAssocNil .mult nil xs) = (xs.map V).prod
  | [], h => ⟨by simp, by rw [eoRightAssocNil] at h ⊢; simpa using hnil h⟩
  | x :: xs, h => by
    obtain ⟨h1, h2, e⟩ := V_mult (a := x) (b := eoRightAssocNil .mult nil xs) h
    obtain ⟨h3, e'⟩ := V_chain_mult hnil xs h2
    refine ⟨?_, ?_⟩
    · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact h3 y hy
    · show V (eoApp2 .mult x _) = _
      rw [eoApp2, e, e']; simp

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith

/-! ## telos's polynomials and their values -/

noncomputable def monoV (m : Mono) : P := (m.map fun l => V l.toEo).prod

/-- The value of a telos polynomial: its leaves are read by `V`, the value of their
translations' normal forms. -/
noncomputable def embedT (p : Poly) : P := (p.map fun e => C e.2 * monoV e.1).sum

/-- No monomial occurs twice. -/
def Keys (p : Poly) : Prop := (p.map Prod.fst).Nodup

@[simp] theorem embedT_nil : embedT [] = 0 := rfl
@[simp] theorem embedT_cons (e : Mono × Rat) (p : Poly) : embedT (e :: p) = C e.2 * monoV e.1 + embedT p := by
  simp [embedT]
@[simp] theorem embedT_append (p q : Poly) : embedT (p ++ q) = embedT p + embedT q := by
  simp [embedT]

theorem filter_of_not_mem {m : Mono} : ∀ {p : Poly}, m ∉ p.map Prod.fst →
    p.filter (fun e => !decide (e.1 = m)) = p
  | [], _ => rfl
  | e :: p, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.filter_cons, Ne.symm h.1, filter_of_not_mem h.2]

theorem embedT_find {m : Mono} : ∀ {p : Poly} {m' : Mono} {d : Rat}, Keys p →
    p.find? (fun e => decide (e.1 = m)) = some (m', d) →
    embedT p = embedT (p.filter (fun e => !decide (e.1 = m))) + C d * monoV m
  | [], _, _, _, h => by simp at h
  | e :: p, m', d, hk, h => by
    have hk' : e.1 ∉ p.map Prod.fst ∧ Keys p := by
      simpa [Keys, List.nodup_cons] using hk
    by_cases he : e.1 = m
    · simp only [List.find?_cons, he, decide_true, Option.some.injEq] at h
      subst h; subst he
      simp [List.filter_cons, filter_of_not_mem hk'.1]; ring
    · simp only [List.find?_cons, he, decide_false] at h
      rw [embedT_cons, embedT_find hk'.2 h]
      simp [List.filter_cons, he]; ring

theorem not_mem_of_find_none {m : Mono} {p : Poly} (h : p.find? (fun e => decide (e.1 = m)) = none) :
    m ∉ p.map Prod.fst := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.find?_eq_none.1 h e he
  simp at this

theorem keys_filter {m : Mono} {p : Poly} (h : Keys p) :
    Keys (p.filter (fun e => !decide (e.1 = m))) ∧ m ∉ (p.filter (fun e => !decide (e.1 = m))).map Prod.fst := by
  refine ⟨?_, ?_⟩
  · exact (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h)
  · intro hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    simp at he

theorem addMono_val (p : Poly) (m : Mono) (c : Rat) (hk : Keys p) :
    Keys (p.addMono m c) ∧ embedT (p.addMono m c) = embedT p + C c * monoV m := by
  unfold Poly.addMono
  by_cases hc : c = 0
  · simp [hc, hk]
  · simp only [hc, ↓reduceIte]
    split
    · next m' d hf =>
      obtain ⟨hk1, hm⟩ := keys_filter (m := m) hk
      have e := embedT_find hk hf
      by_cases hz : c + d = 0
      · simp only [hz, ↓reduceIte]
        refine ⟨hk1, ?_⟩
        rw [e, show c = -d by linear_combination hz]; simp
      · simp only [hz, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · simp only [Keys, List.map_append, List.map_cons, List.map_nil]
          exact List.nodup_append.2 ⟨hk1, List.nodup_singleton _, fun a ha b hb => by
            rw [List.mem_singleton] at hb; subst hb; rintro rfl; exact hm ha⟩
        · rw [e]; simp; ring
    · next hf =>
      have hm := not_mem_of_find_none hf
      refine ⟨?_, by simp⟩
      simp only [Keys, List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.2 ⟨hk, List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; rintro rfl; exact hm ha⟩

/-! ### `addAll`: the coefficients summed in a hash map -/

/-- The value of a hash map of coefficients (with positions). -/
noncomputable def embedH (h : Std.HashMap Mono (Rat × Nat)) : P :=
  (h.toList.map fun e => C e.2.1 * monoV e.1).sum

/-- A list with distinct keys is its entries off the key `m`, and the entry at
`m` if any. -/
theorem sum_find_split (m : Mono) : ∀ (L : List (Mono × (Rat × Nat))),
    L.Pairwise (fun a b => (a.1 == b.1) = false) →
    (L.map fun e => C e.2.1 * monoV e.1).sum =
      ((L.filter (fun e => ¬ (m == e.1) = true)).map fun e => C e.2.1 * monoV e.1).sum +
      (match L.find? (·.1 == m) with | some e => C e.2.1 * monoV m | none => 0)
  | [], _ => by simp
  | e :: L, hp => by
    obtain ⟨hd, hp⟩ := List.pairwise_cons.1 hp
    have ih := sum_find_split m L hp
    by_cases he : e.1 = m
    · subst he
      have hL : L.filter (fun x => ¬ (e.1 == x.1) = true) = L :=
        List.filter_eq_self.2 fun x hx => by simp [hd x hx]
      have hf : (e :: L).filter (fun x => ¬ (e.1 == x.1) = true) = L := by
        rw [List.filter_cons_of_neg (by simp), hL]
      have hfind : (e :: L).find? (·.1 == e.1) = some e := List.find?_cons_of_pos (by simp)
      rw [hf, hfind, List.map_cons, List.sum_cons]
      exact add_comm _ _
    · have hf : (e :: L).filter (fun x => ¬ (m == x.1) = true) =
          e :: L.filter (fun x => ¬ (m == x.1) = true) :=
        List.filter_cons_of_pos (by simp only [beq_iff_eq, decide_eq_true_eq]; exact fun h => he h.symm)
      have hfind : (e :: L).find? (·.1 == m) = L.find? (·.1 == m) :=
        List.find?_cons_of_neg (by simpa using he)
      rw [hf, hfind, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, add_assoc]

theorem embedH_insert (h : Std.HashMap Mono (Rat × Nat)) (m : Mono) (c : Rat) (i : Nat) :
    embedH (h.insert m ((h.getD m (0, 0)).1 + c, i)) = embedH h + C c * monoV m := by
  unfold embedH
  rw [(Std.HashMap.toList_insert_perm.map _).sum_eq,
    sum_find_split m h.toList Std.HashMap.distinct_keys_toList]
  simp only [List.map_cons, List.sum_cons]
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases hf : h.toList.find? (·.1 == m) with
  | none =>
    have hn : h[m]? = none := Std.HashMap.getElem?_eq_none (Std.HashMap.find?_toList_eq_none_iff_not_mem.1 hf)
    simp [hn]; ring
  | some e =>
    obtain ⟨k, v⟩ := e
    have hs := (Std.HashMap.find?_toList_eq_some_iff_getKey?_eq_some_and_getElem?_eq_some.1 hf).2
    simp [hs]; ring

theorem addAllMap_val : ∀ (es : List (Mono × Rat)) (h : Std.HashMap Mono (Rat × Nat) × Nat),
    embedH (Poly.addAllMap es h).1 = embedH h.1 + embedT es
  | [], h => by simp [Poly.addAllMap]
  | (m, c) :: es, (h, i) => by
    have step : Poly.addAllMap ((m, c) :: es) (h, i) =
        Poly.addAllMap es (if c = 0 then (h, i) else (h.insert m ((h.getD m (0, 0)).1 + c, i), i + 1)) := rfl
    rw [step]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte]; rw [addAllMap_val es]; simp
    · simp only [hc, ↓reduceIte]; rw [addAllMap_val es, embedH_insert]; simp; ring

theorem sum_filter_nonzero : ∀ (L : List (Mono × (Rat × Nat))),
    (((L.filter (·.2.1 ≠ 0)).map fun e => C e.2.1 * monoV e.1).sum) = (L.map fun e => C e.2.1 * monoV e.1).sum
  | [] => rfl
  | e :: L => by
    by_cases he : e.2.1 = 0
    · rw [List.filter_cons_of_neg (by simpa using he), sum_filter_nonzero L]; simp [he]
    · rw [List.filter_cons_of_pos (by simpa using he), List.map_cons, List.sum_cons,
        sum_filter_nonzero L]; simp

theorem addAllHash_val (p : Poly) (es : List (Mono × Rat)) :
    Keys (p.addAllHash es) ∧ embedT (p.addAllHash es) = embedT p + embedT es := by
  unfold Poly.addAllHash
  generalize hh : (Poly.addAllMap (p ++ es) ({}, 0)).1 = h
  have hv : embedH h = embedT p + embedT es := by
    rw [← hh, addAllMap_val]; simp [embedH]
  have hperm := List.mergeSort_perm (h.toList.filter (·.2.1 ≠ 0)) (fun a b => decide (a.2.2 ≤ b.2.2))
  refine ⟨?_, ?_⟩
  · have hd : (h.toList.map Prod.fst).Nodup :=
      (Std.HashMap.distinct_keys_toList (m := h)).map Prod.fst fun a b hab => by
        simpa using hab
    have hf : ((h.toList.filter (·.2.1 ≠ 0)).map Prod.fst).Nodup :=
      hd.sublist (List.filter_sublist.map _)
    unfold Keys
    rw [List.map_map]
    exact (hperm.map Prod.fst).nodup_iff.2 hf
  · have hmap : ∀ L : List (Mono × (Rat × Nat)),
        embedT (L.map fun (m, c, _) => (m, c)) = (L.map fun e => C e.2.1 * monoV e.1).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons x L ih => obtain ⟨m, c, i⟩ := x; simp only [List.map_cons, embedT_cons, List.sum_cons, ih]
    rw [hmap, (hperm.map _).sum_eq, sum_filter_nonzero, ← hv]; rfl

theorem addSeq_val : ∀ (es : List (Mono × Rat)) (p : Poly), Keys p →
    Keys (es.foldl (fun acc (e : Mono × Rat) => acc.addMono e.1 e.2) p) ∧
    embedT (es.foldl (fun acc (e : Mono × Rat) => acc.addMono e.1 e.2) p) = embedT p + embedT es
  | [], p, hk => ⟨hk, by simp⟩
  | e :: es, p, hk => by
    have h1 := addMono_val p e.1 e.2 hk
    have h2 := addSeq_val es _ h1.1
    simp only [List.foldl_cons]
    exact ⟨h2.1, by rw [h2.2, h1.2]; simp; ring⟩

theorem addAll_val (p : Poly) (es : List (Mono × Rat)) (hk : Keys p) :
    Keys (p.addAll es) ∧ embedT (p.addAll es) = embedT p + embedT es := by
  unfold Poly.addAll
  split
  · exact addSeq_val es p hk
  · exact addAllHash_val p es

theorem add_val (q p : Poly) (hk : Keys p) : Keys (p.add q) ∧ embedT (p.add q) = embedT p + embedT q :=
  addAll_val p q hk

theorem scale_val (p : Poly) (c : Rat) (hk : Keys p) :
    Keys (p.scale c) ∧ embedT (p.scale c) = C c * embedT p := by
  unfold Poly.scale
  by_cases hc : c = 0
  · simp [hc, Keys]
  · simp only [hc, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have e : (p.map fun x : Mono × Rat => (x.1, c * x.2)).map Prod.fst = p.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      unfold Keys; rw [e]; exact hk
    simp only [embedT, List.map_map]
    rw [← List.sum_map_mul_left]
    congr 1; apply List.map_congr_left; intro e _; simp; ring

theorem sortLeaves_insert_perm (x : Node) : ∀ l : List Node, List.Perm (sortLeaves.insert x l) (x :: l)
  | [] => by simp [sortLeaves.insert]
  | y :: ys => by
    unfold sortLeaves.insert
    split
    · exact ((sortLeaves_insert_perm x ys).cons y).trans (List.Perm.swap x y ys)
    · exact List.Perm.refl _

theorem sortLeaves_perm : ∀ l : List Node, List.Perm (sortLeaves l) l
  | [] => by simp [sortLeaves]
  | x :: xs => by
    have h := sortLeaves_perm xs
    simp only [sortLeaves, List.foldr_cons] at h ⊢
    exact (sortLeaves_insert_perm x _).trans (h.cons x)

theorem monoV_perm {l l' : List Node} (h : List.Perm l l') : monoV l = monoV l' := by
  unfold monoV; exact (h.map _).prod_eq

theorem monoV_append (l l' : List Node) : monoV (l ++ l') = monoV l * monoV l' := by
  simp [monoV]

theorem embedT_products_row (m₁ : Mono) (c₁ : Rat) : ∀ q : Poly,
    embedT (q.map fun (e : Mono × Rat) => (sortLeaves (m₁ ++ e.1), c₁ * e.2)) =
      C c₁ * monoV m₁ * embedT q
  | [] => by simp
  | e :: q => by
    simp only [List.map_cons, embedT_cons, embedT_products_row m₁ c₁ q]
    rw [monoV_perm (sortLeaves_perm _), monoV_append]; simp; ring

theorem embedT_products : ∀ p q : Poly, embedT (Poly.products p q) = embedT p * embedT q
  | [], q => by simp [Poly.products]
  | e :: p, q => by
    have ih := embedT_products p q
    simp only [Poly.products, List.flatMap_cons, embedT_append] at ih ⊢
    rw [embedT_products_row, ih]; simp; ring

theorem mul_inner_val (m₁ : Mono) (c₁ : Rat) : ∀ (q acc : Poly), Keys acc →
    Keys (q.foldl (fun acc (e : Mono × Rat) => acc.addMono (sortLeaves (m₁ ++ e.1)) (c₁ * e.2)) acc) ∧
    embedT (q.foldl (fun acc (e : Mono × Rat) => acc.addMono (sortLeaves (m₁ ++ e.1)) (c₁ * e.2)) acc) =
      embedT acc + C c₁ * monoV m₁ * embedT q
  | [], acc, hk => ⟨hk, by simp⟩
  | e :: q, acc, hk => by
    have h1 := addMono_val acc (sortLeaves (m₁ ++ e.1)) (c₁ * e.2) hk
    have h2 := mul_inner_val m₁ c₁ q _ h1.1
    simp only [List.foldl_cons]
    refine ⟨h2.1, ?_⟩
    rw [h2.2, h1.2, monoV_perm (sortLeaves_perm _), monoV_append]; simp; ring

theorem mul_seq_val (p q : Poly) : Keys (p.foldl (fun acc (e : Mono × Rat) =>
        q.foldl (fun acc (f : Mono × Rat) => acc.addMono (sortLeaves (e.1 ++ f.1)) (e.2 * f.2)) acc) []) ∧
    embedT (p.foldl (fun acc (e : Mono × Rat) =>
        q.foldl (fun acc (f : Mono × Rat) => acc.addMono (sortLeaves (e.1 ++ f.1)) (e.2 * f.2)) acc) []) = embedT p * embedT q := by
  suffices h : ∀ (p acc : Poly), Keys acc →
      Keys (p.foldl (fun acc (e : Mono × Rat) =>
        q.foldl (fun acc (f : Mono × Rat) => acc.addMono (sortLeaves (e.1 ++ f.1)) (e.2 * f.2)) acc) acc) ∧
      embedT (p.foldl (fun acc (e : Mono × Rat) =>
        q.foldl (fun acc (f : Mono × Rat) => acc.addMono (sortLeaves (e.1 ++ f.1)) (e.2 * f.2)) acc) acc) =
        embedT acc + embedT p * embedT q by
    have := h p [] (by simp [Keys]); simpa using this
  intro p
  induction p with
  | nil => intro acc hk; exact ⟨hk, by simp⟩
  | cons e p ih =>
    intro acc hk
    have h1 := mul_inner_val e.1 e.2 q acc hk
    have h2 := ih _ h1.1
    simp only [List.foldl_cons]
    refine ⟨h2.1, ?_⟩
    rw [h2.2, h1.2]; simp; ring

theorem mul_val (p q : Poly) : Keys (p.mul q) ∧ embedT (p.mul q) = embedT p * embedT q := by
  unfold Poly.mul
  split
  · exact mul_seq_val p q
  · have h := addAllHash_val [] (Poly.products p q)
    exact ⟨h.1, by rw [h.2, embedT_products]; simp⟩

theorem const_val (c : Rat) : Keys (Poly.const c) ∧ embedT (Poly.const c) = C c := by
  unfold Poly.const
  by_cases hc : c = 0
  · simp [hc, Keys]
  · simp [hc, Keys, monoV]

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith

theorem embedT_flatten : ∀ ps : List Poly, embedT ps.flatten = (ps.map embedT).sum
  | [] => rfl
  | p :: ps => by simp [embedT_flatten ps]

theorem foldl_mul_val : ∀ (ps : List Poly) (acc : Poly), Keys acc →
    Keys (ps.foldl Poly.mul acc) ∧ embedT (ps.foldl Poly.mul acc) = embedT acc * (ps.map embedT).prod
  | [], acc, hk => ⟨hk, by simp⟩
  | p :: ps, acc, _ => by
    have h1 := mul_val acc p
    have h2 := foldl_mul_val ps _ h1.1
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    exact ⟨h2.1, by rw [h2.2, h1.2]; ring⟩

theorem attach_map_polyOf (cs : Array Node) :
    (cs.attach.toList.map fun x => match x with | ⟨c, _⟩ => polyOf c) = cs.toList.map polyOf := by
  simp

theorem single_val (n : Node) : Keys [([n], (1 : Rat))] ∧ V n.toEo = embedT [([n], 1)] := by
  simp [Keys, monoV]

/-- The value of a list of children, given the value of each. -/
theorem sum_children {cs : Array Node}
    (ih : ∀ c ∈ cs, NS c.toEo → Keys (polyOf c) ∧ V c.toEo = embedT (polyOf c))
    (hns : ∀ x ∈ cs.toList.map Node.toEo, NS x) :
    ((cs.toList.map Node.toEo).map V) = (cs.toList.map polyOf).map embedT := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro c hc
  exact (ih c (Array.mem_def.2 hc) (hns _ (List.mem_map_of_mem hc))).2

theorem toEo_int (i : Int) : (Node.const (.integer i)).toEo = .Numeral i := by
  rw [Node.toEo]; rfl
theorem toEo_rat (q : Rat) : (Node.const (.rational q)).toEo = .Rational q := by
  rw [Node.toEo]; rfl

theorem polyOf_val : ∀ n : Node, NS n.toEo → Keys (polyOf n) ∧ V n.toEo = embedT (polyOf n) := by
  intro n h
  fun_induction polyOf n with
  | case1 i => exact ⟨(const_val _).1, by rw [(const_val _).2]; rw [toEo_int]; exact V_numeral i⟩
  | case2 q => exact ⟨(const_val _).1, by rw [(const_val _).2]; rw [toEo_rat]; exact V_rational q⟩
  | case3 cs ih =>
    rw [attach_map_polyOf]
    rw [toEo_add] at h ⊢
    by_cases hs : 2 ≤ cs.size
    · simp only [hs, ↓reduceIte] at h ⊢
      obtain ⟨hns, e⟩ := V_chain_plus (fun h' => V_typedNil_plus _ h') _ h
      have hf := addAll_val [] (cs.toList.map polyOf).flatten (by simp [Keys])
      refine ⟨hf.1, ?_⟩
      rw [e, hf.2, sum_children ih hns, embedT_flatten]; simp
    · simp only [hs, ↓reduceIte] at h; exact absurd h NS_stuck
  | case4 a b iha ihb =>
    rw [toEo_sub] at h ⊢
    obtain ⟨h1, h2, e⟩ := V_sub h
    obtain ⟨ka, va⟩ := iha h1
    obtain ⟨kb, vb⟩ := ihb h2
    have hs := scale_val (polyOf b) (-1) kb
    have ha := add_val ((polyOf b).scale (-1)) (polyOf a) ka
    refine ⟨ha.1, ?_⟩
    rw [e, ha.2, hs.2, va, vb]; simp; ring
  | case5 a ih =>
    rw [toEo_neg] at h ⊢
    obtain ⟨h1, e⟩ := V_uneg h
    obtain ⟨ka, va⟩ := ih h1
    have hs := scale_val (polyOf a) (-1) ka
    refine ⟨hs.1, ?_⟩
    rw [e, hs.2, va]; simp
  | case6 cs ih =>
    rw [attach_map_polyOf]
    rw [toEo_mult] at h ⊢
    by_cases hs : 2 ≤ cs.size
    · simp only [hs, ↓reduceIte] at h ⊢
      obtain ⟨hns, e⟩ := V_chain_mult (fun h' => V_typedNil_mult _ h') _ h
      have hf := foldl_mul_val (cs.toList.map polyOf) (Poly.const 1) (const_val 1).1
      refine ⟨hf.1, ?_⟩
      rw [e, hf.2, (const_val 1).2, sum_children ih hns]; simp
    · simp only [hs, ↓reduceIte] at h; exact absurd h NS_stuck
  | case7 a ih =>
    rw [toEo_to_real] at h ⊢
    obtain ⟨h1, e⟩ := V_to_real h
    obtain ⟨ka, va⟩ := ih h1
    exact ⟨ka, by rw [e, va]⟩
  | case8 a q => exact single_val _
  | case9 a q hq ih =>
    rw [toEo_div, toEo_rat] at h ⊢
    have hq' : q ≠ 0 := by simpa using hq
    obtain ⟨h1, e⟩ := V_qdiv_rat hq' h
    obtain ⟨ka, va⟩ := ih h1
    have hs := scale_val (polyOf a) (1 / q) ka
    exact ⟨hs.1, by rw [e, hs.2, va]⟩
  | case10 a i => exact single_val _
  | case11 a i hi ih =>
    rw [toEo_div, toEo_int] at h ⊢
    have hi' : i ≠ 0 := by simpa using hi
    obtain ⟨h1, e⟩ := V_qdiv_num hi' h
    obtain ⟨ka, va⟩ := ih h1
    have hs := scale_val (polyOf a) (1 / (i : Rat)) ka
    exact ⟨hs.1, by rw [e, hs.2, va]⟩
  | case12 n => exact single_val n

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith Telos.Node

/-! ## Rendering a polynomial keeps its value -/

theorem toEo_mkNode_to_real (a : Node) : (mkNode .TO_REAL #[a]).toEo = .Apply (.UOp .to_real) a.toEo :=
  toEo_to_real a

theorem V_wrap {real : Bool} {l : Node} (h : NS (wrapLeaf real l).toEo) :
    NS l.toEo ∧ V (wrapLeaf real l).toEo = V l.toEo := by
  unfold wrapLeaf at *
  split
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    rw [toEo_mkNode_to_real] at h ⊢; exact V_to_real h
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨h, rfl⟩

/-- The value of an application of `*` or `+` to at least two children. -/
theorem V_mult_list {xs : List Node} (hlen : 2 ≤ xs.length) (h : NS (mkNode .MULT xs.toArray).toEo) :
    (∀ x ∈ xs, NS x.toEo) ∧ V (mkNode .MULT xs.toArray).toEo = (xs.map fun x => V x.toEo).prod := by
  unfold mkNode at *
  rw [toEo_mult] at h ⊢
  simp only [List.size_toArray, hlen, ↓reduceIte, List.toList_toArray] at h ⊢
  obtain ⟨hns, e⟩ := V_chain_mult (fun h' => V_typedNil_mult _ h') _ h
  exact ⟨fun x hx => hns _ (List.mem_map_of_mem hx), by rw [e, List.map_map]; rfl⟩

theorem V_add_list {xs : List Node} (hlen : 2 ≤ xs.length) (h : NS (mkNode .ADD xs.toArray).toEo) :
    (∀ x ∈ xs, NS x.toEo) ∧ V (mkNode .ADD xs.toArray).toEo = (xs.map fun x => V x.toEo).sum := by
  unfold mkNode at *
  rw [toEo_add] at h ⊢
  simp only [List.size_toArray, hlen, ↓reduceIte, List.toList_toArray] at h ⊢
  obtain ⟨hns, e⟩ := V_chain_plus (fun h' => V_typedNil_plus _ h') _ h
  exact ⟨fun x hx => hns _ (List.mem_map_of_mem hx), by rw [e, List.map_map]; rfl⟩

theorem V_product {fs : List Node} (hne : fs ≠ []) (h : NS (productNode fs).toEo) :
    (∀ f ∈ fs, NS f.toEo) ∧ V (productNode fs).toEo = (fs.map fun f => V f.toEo).prod := by
  match fs, hne with
  | [x], _ => exact ⟨by simpa [productNode] using h, by simp [productNode]⟩
  | x :: y :: zs, _ => exact V_mult_list (by simp) h

theorem V_monoNode {real : Bool} {fs : Mono} (hne : fs ≠ []) (h : NS (monoNode real fs).toEo) :
    V (monoNode real fs).toEo = monoV fs := by
  unfold monoNode at *
  obtain ⟨hns, e⟩ := V_product (by simpa using hne) h
  rw [e, monoV, List.map_map]
  congr 1; apply List.map_congr_left
  intro f hf
  exact (V_wrap (hns _ (List.mem_map_of_mem hf))).2

theorem V_constNode {real : Bool} {c : Rat} (hc : real = true ∨ c.isInt = true) :
    V (constNode real c).toEo = C c := by
  unfold constNode
  split
  · rw [toEo_rat, V_rational]
  · rename_i hr
    have hi : c.den = 1 := by
      rcases hc with hc | hc
      · simp_all
      · simpa [Rat.isInt] using hc
    rw [toEo_int, V_numeral]
    congr 1; exact Rat.intCast_num_of_den_eq_one hi

theorem V_two_mult {a b : Node} (h : NS (mkNode .MULT #[a, b]).toEo) :
    NS a.toEo ∧ NS b.toEo ∧ V (mkNode .MULT #[a, b]).toEo = V a.toEo * V b.toEo := by
  have := V_mult_list (xs := [a, b]) (by simp) h
  exact ⟨this.1 a (by simp), this.1 b (by simp), by rw [this.2]; simp⟩

theorem V_termNodeRaw {real : Bool} {fs : Mono} {c : Rat} (hc : real = true ∨ c.isInt = true)
    (h : NS (termNodeRaw real (fs, c)).toEo) : V (termNodeRaw real (fs, c)).toEo = C c * monoV fs := by
  cases fs with
  | nil => simp only [termNodeRaw] at h ⊢; rw [V_constNode hc]; simp [monoV]
  | cons f fs =>
    have hne : f :: fs ≠ [] := by simp
    simp only [termNodeRaw] at h ⊢
    by_cases hra : (real && (f :: fs).all isInt) = true
    · simp only [hra, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hci : c.isInt = true
      · simp only [hci, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [toEo_mkNode_to_real] at h ⊢
        obtain ⟨h1, e⟩ := V_to_real h
        rw [e]
        by_cases h1c : c = 1
        · simp only [h1c, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          rw [(V_product hne h1).2, monoV]; simp
        · simp only [h1c, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          obtain ⟨-, h3, e2⟩ := V_two_mult h1
          rw [e2, V_constNode (Or.inr hci), (V_product hne h3).2, monoV]
      · simp only [hci, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨-, h3, e2⟩ := V_two_mult h
        rw [toEo_mkNode_to_real] at h3
        obtain ⟨h4, e3⟩ := V_to_real h3
        rw [e2, V_constNode (Or.inl rfl), toEo_mkNode_to_real, e3, (V_product hne h4).2, monoV]
    · simp only [hra, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h1c : c = 1
      · simp only [h1c, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [V_monoNode hne h]; simp
      · simp only [h1c, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨-, h3, e2⟩ := V_two_mult h
        rw [e2, V_constNode hc, V_monoNode hne h3]

theorem orderLeaves_perm (o : NodeOrder) (fs : Mono) : List.Perm (orderLeaves o fs) fs := by
  unfold orderLeaves
  split
  · exact List.Perm.refl _
  · exact List.mergeSort_perm fs _

theorem V_termNode {real : Bool} {fs : Mono} {c : Rat} {o : NodeOrder} (hc : real = true ∨ c.isInt = true)
    (h : NS (termNode real (fs, c) o).toEo) : V (termNode real (fs, c) o).toEo = C c * monoV fs := by
  unfold termNode at *
  rw [V_termNodeRaw hc h, monoV_perm (orderLeaves_perm o fs)]

theorem V_sumNode {real : Bool} {ts : List Node} (h : NS (sumNode real ts).toEo) :
    (∀ t ∈ ts, NS t.toEo) ∧ V (sumNode real ts).toEo = (ts.map fun t => V t.toEo).sum := by
  match ts with
  | [] => exact ⟨by simp, by simp [sumNode, V_constNode (c := 0) (Or.inr rfl)]⟩
  | [t] => exact ⟨by simpa [sumNode] using h, by simp [sumNode]⟩
  | t :: u :: us => exact V_add_list (by simp) h

theorem embedT_perm {p q : Poly} (h : List.Perm p q) : embedT p = embedT q := by
  unfold embedT; exact (h.map _).sum_eq

theorem V_toNodeAt {real : Bool} {p : Poly} {o : NodeOrder} (hc : real = true ∨ p.all (·.2.isInt) = true)
    (h : NS (p.toNodeAt real o).toEo) : V (p.toNodeAt real o).toEo = embedT p := by
  unfold Poly.toNodeAt at *
  obtain ⟨hns, e⟩ := V_sumNode h
  rw [e, ← embedT_perm (Poly.sorted_perm p o), embedT, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hmem : t ∈ p := (Poly.sorted_perm p o).mem_iff.1 ht
  have hc' : real = true ∨ t.2.isInt = true := by
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr (by simpa using List.all_eq_true.1 hc t hmem)
  exact V_termNode hc' (hns _ (List.mem_map_of_mem ht))

theorem V_toNode {real : Bool} {p : Poly} {o : NodeOrder} (hc : real = true ∨ p.all (·.2.isInt) = true)
    (h : NS (p.toNode real o).toEo) : V (p.toNode real o).toEo = embedT p := by
  unfold Poly.toNode at *
  split
  · rename_i hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    rw [toEo_mkNode_to_real] at h ⊢
    obtain ⟨h1, e⟩ := V_to_real h
    have hall : (p.all fun x => x.2.isInt) = true := by
      simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
    rw [e, V_toNodeAt (Or.inr hall) h1]
  · rename_i hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
    exact V_toNodeAt hc h

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith Telos.Node

/-! ## telos's normal form has Logos's normal form -/

theorem smtty_eq (a b : Term) : smtty (.Apply (.Apply (.UOp .eq) a) b) = __smtx_typeof_eq (smtty a) (smtty b) := by
  unfold smtty
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .eq) a) b) = SmtTerm.eq (__eo_to_smt a) (__eo_to_smt b) from rfl]
  rw [__smtx_typeof.eq_def] <;> simp only

theorem eq_types {T U : SmtType} (h : __smtx_typeof_eq T U = .Bool) : T = U := by
  unfold __smtx_typeof_eq __smtx_typeof_guard at h
  cases T <;> simp_all [native_ite, native_Teq]
  all_goals (split at h <;> simp_all)

theorem sameArithSort_sound {a b : Node} (h : sameArithSort a b = true) :
    (a.smtType = .Int ∨ a.smtType = .Real) ∧
    __smtx_typeof (__eo_to_smt (eqFormula a b)) = .Bool := by
  simp only [sameArithSort, Option.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨t, ha, ht, hb⟩ := h
  rw [Node.typeof_eqFormula, Node.checkedType_sound ha, Node.checkedType_sound hb]
  rcases ht with rfl | rfl
  · exact ⟨.inl rfl, rfl⟩
  · exact ⟨.inr rfl, rfl⟩

theorem checkedEq_sound {a b : Node} (h : (a.eqNode b).checkedBool = true) :
    __smtx_typeof (__eo_to_smt (eqFormula a b)) = .Bool := by
  have ht := Node.checkedBool_sound h
  unfold Node.smtType Node.toSmt at ht
  rw [show (a.eqNode b).toEo = eqFormula a b by rw [Node.eqNode, Node.mkNode, Node.toEo_app]; rfl] at ht
  exact ht

/-- **telos's arithmetic normal form is accepted by `arith_poly_norm`**: under
`ArithNormOk`, `n` and `arithNorm n` have the same Logos normal form, which is
not stuck. -/
theorem arithNorm_get_norm {n : Node} {o : NodeOrder} (h : ArithNormOk n (polyOf n) (arithNorm n o)) :
    __get_arith_poly_norm n.toEo ≠ .Stuck ∧
      __get_arith_poly_norm n.toEo = __get_arith_poly_norm (arithNorm n o).toEo := by
  obtain ⟨hs, hint⟩ := h
  obtain ⟨hty, heq⟩ := sameArithSort_sound hs
  have hn : ArithTy (smtty n.toEo) := hty
  have hmn : smtty n.toEo = smtty (arithNorm n o).toEo := by
    have : smtty (eqFormula n (arithNorm n o)) = .Bool := heq
    rw [eqFormula, eoApp2, smtty_eq] at this
    exact eq_types this
  have hm : ArithTy (smtty (arithNorm n o).toEo) := hmn ▸ hn
  have ns_n := get_norm_ne_stuck _ hn
  have ns_m := get_norm_ne_stuck _ hm
  refine ⟨ns_n, get_norm_eq_of_polyVal_eq ns_n ns_m ?_⟩
  show V n.toEo = V (arithNorm n o).toEo
  rw [(polyOf_val n ns_n).2]
  exact (V_toNode hint ns_m).symm

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith Telos.Node

/-- **The static step is a CPC step**: under `ArithNormOk`, Logos's checker,
run on `[arith_poly_norm (= n (arithNorm n o))]` from the empty state, proves
`(= n (arithNorm n o))`. The Eunoia type of the equation is assumed here
(`hty`) and derived from its SMT type in `ArithNorm.lean`. -/
theorem arithNorm_provesEq_of_typeof {n : Node} {o : NodeOrder} (h : ArithNormOk n (polyOf n) (arithNorm n o))
    (hty : __eo_typeof (eqFormula n (arithNorm n o)) = .Bool) :
    ProvesEq (StaticProc.arithNormCmds n o) n (arithNorm n o) := by
  obtain ⟨hns, hgn⟩ := arithNorm_get_norm h
  have hF : __eo_prog_arith_poly_norm (eqFormula n (arithNorm n o)) = eqFormula n (arithNorm n o) := by
    simp only [eqFormula, eoApp2, __eo_prog_arith_poly_norm, __eo_requires, native_ite, native_teq,
      native_not, hgn]
    simp [← hgn, hns]
  have hbool : __eo_is_bool_type (eqFormula n (arithNorm n o)) = .Boolean true := by
    have hne : eqFormula n (arithNorm n o) ≠ .Stuck := by simp [eqFormula, eoApp2]
    unfold __eo_is_bool_type
    split
    · next he => exact absurd he hne
    · rw [hty]; simp [__eo_eq, native_teq]
  have hrun : runFromEmpty (StaticProc.arithNormCmds n o) =
      CState.cons (CStateObj.proven (eqFormula n (arithNorm n o))) CState.nil := by
    show __eo_invoke_cmd_list CState.nil
      (.cons (.step .arith_poly_norm (.cons (eqFormula n (arithNorm n o)) .nil) .nil) .nil) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [show __eo_cmd_step_proven CState.nil CRule.arith_poly_norm (.cons (eqFormula n (arithNorm n o)) .nil) .nil =
      __eo_prog_arith_poly_norm (eqFormula n (arithNorm n o)) from rfl, hF]
    rw [__eo_push_proven, hbool, __eo_push_proven_check]
  refine ⟨?_, ?_, ?_⟩
  · refine CmdListTranslationOk.cons _ _ ?_ CmdListTranslationOk.nil
    refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show __smtx_typeof (__eo_to_smt (eqFormula n (arithNorm n o))) ≠ .None
    rw [(sameArithSort_sound h.1).2]; simp
  · rw [hrun]; rfl
  · rw [hrun]; rfl

end Telos.PolyNorm

namespace Telos.PolyNorm
open Telos.TermOrder Smtm Telos.Arith Telos.Node

/-! ## Equations between terms with the same telos polynomial -/

/-- A polynomial is its constant and the rest. -/
theorem constant_split : ∀ p : Poly, Keys p → embedT p = embedT p.removeConstant + C p.constant
  | [], _ => by simp [Poly.removeConstant, Poly.constant]
  | ([], c) :: q, hk => by
    have hn : [] ∉ q.map Prod.fst := (List.nodup_cons.1 hk).1
    have hq : q.filter (·.1 != []) = q := List.filter_eq_self.2 fun e he => by
      obtain ⟨m, d⟩ := e
      cases m with
      | nil => exact absurd (List.mem_map_of_mem he) hn
      | cons => rfl
    have e₁ : Poly.removeConstant (([], c) :: q) = q := hq
    have e₂ : Poly.constant (([], c) :: q) = c := rfl
    rw [e₁, e₂]; simp [monoV]; ring
  | (x :: xs, c) :: q, hk => by
    have e₁ : Poly.removeConstant ((x :: xs, c) :: q) = (x :: xs, c) :: Poly.removeConstant q := rfl
    have e₂ : Poly.constant ((x :: xs, c) :: q) = Poly.constant q := rfl
    rw [e₁, e₂, embedT_cons, embedT_cons, constant_split q (List.nodup_cons.1 hk).2]; ring

theorem V_nodeOf {o : NodeOrder} {p : Poly} {s : Node} (hs : NodeOf o p s) (h : NS s.toEo) :
    V s.toEo = embedT p := by
  cases hs with
  | node hc => exact V_toNode (by simpa using hc) h
  | toReal hc =>
    rw [toEo_mkNode_to_real] at h ⊢
    obtain ⟨h1, e⟩ := V_to_real h
    rw [e, V_toNode (.inr hc) h1]

/-- A difference made from the polynomial `p` scaled by `μ` has that value. -/
theorem V_scaledDiff {o : NodeOrder} {p : Poly} {μ : Rat} {y : Node} (hk : Keys p) (hy : ScaledDiff o p μ y)
    (h : NS y.toEo) : V y.toEo = C μ * embedT p := by
  induction hy with
  | sub hs hc =>
    rw [mkNode, toEo_sub] at h ⊢
    obtain ⟨h1, -, e⟩ := V_sub h
    obtain ⟨ks, vs⟩ := scale_val p μ hk
    rw [e, V_nodeOf hs h1, V_constNode (by simpa using hc), ← vs, constant_split _ ks]; simp
  | flip hs hc =>
    rw [mkNode, toEo_sub] at h ⊢
    obtain ⟨-, h2, e⟩ := V_sub h
    obtain ⟨ks, vs⟩ := scale_val p (-μ) hk
    have hv : embedT (p.scale (-μ)) = - (C μ * embedT p) := by rw [vs]; simp
    rw [constant_split _ ks] at hv
    rw [e, V_nodeOf hs h2, V_constNode (by simpa using hc), ← neg_neg (C μ * embedT p), ← hv]; simp; ring
  | toReal _ ih =>
    rw [toEo_mkNode_to_real] at h ⊢
    obtain ⟨h1, e⟩ := V_to_real h
    rw [e, ih h1]

theorem V_samePoly {a b : Node} (hp : SamePoly a b) (ha : NS a.toEo) (hb : NS b.toEo) : V a.toEo = V b.toEo := by
  cases hp with
  | perm hp => rw [(polyOf_val a ha).2, (polyOf_val b hb).2, embedT_perm hp]
  | scaled ea eb hc hμ h =>
    subst ea eb
    have hc := Bool.or_eq_true_iff.1 hc
    obtain ⟨-, hx, e₁⟩ := V_two_mult ha
    obtain ⟨-, hy, e₂⟩ := V_two_mult hb
    obtain ⟨kx, vx⟩ := polyOf_val _ hx
    rw [scaledNode, e₁, scaledNode, e₂, V_scaledDiff kx h hy, vx,
      V_constNode (hc.imp_right fun h => (Bool.and_eq_true_iff.1 h).1),
      V_constNode (hc.imp_right fun h => (Bool.and_eq_true_iff.1 h).2), hμ]
    simp; ring

/-- If `a` and `b` have the same telos polynomial (and `(= a b)` is
well typed, `a` arithmetic), they have the same Logos normal form, not stuck. -/
theorem polyEq_get_norm {a b : Node} (hty : a.smtType = .Int ∨ a.smtType = .Real)
    (heq : __smtx_typeof (__eo_to_smt (eqFormula a b)) = .Bool) (hp : SamePoly a b) :
    __get_arith_poly_norm a.toEo ≠ .Stuck ∧ __get_arith_poly_norm a.toEo = __get_arith_poly_norm b.toEo := by
  have ha : ArithTy (smtty a.toEo) := hty
  have hab : smtty a.toEo = smtty b.toEo := by
    have : smtty (eqFormula a b) = .Bool := heq
    rw [eqFormula, eoApp2, smtty_eq] at this
    exact eq_types this
  have hb : ArithTy (smtty b.toEo) := hab ▸ ha
  have ns_a := get_norm_ne_stuck _ ha
  have ns_b := get_norm_ne_stuck _ hb
  exact ⟨ns_a, get_norm_eq_of_polyVal_eq ns_a ns_b (V_samePoly hp ns_a ns_b)⟩

theorem eqFormula_ne_stuck (a b : Node) : eqFormula a b ≠ .Stuck := by simp [eqFormula, eoApp2]

theorem is_bool_type_of_typeof {F : Term} (hne : F ≠ .Stuck) (hty : __eo_typeof F = .Bool) :
    __eo_is_bool_type F = .Boolean true := by
  have e : __eo_is_bool_type F = __eo_eq (__eo_typeof F) .Bool := by
    cases F <;> first | rfl | exact absurd rfl hne
  rw [e, hty]; simp [__eo_eq, native_teq]

theorem prog_poly_norm_eq {a b : Node}
    (h : __get_arith_poly_norm a.toEo ≠ .Stuck ∧ __get_arith_poly_norm a.toEo = __get_arith_poly_norm b.toEo) :
    __eo_prog_arith_poly_norm (eqFormula a b) = eqFormula a b := by
  obtain ⟨hns, hgn⟩ := h
  simp only [eqFormula, eoApp2, __eo_prog_arith_poly_norm, __eo_requires, native_ite, native_teq,
    native_not, hgn]
  simp [← hgn, hns]

/-! ### The native check of `arith_poly_norm_rel` (`relShapeOk`) -/

theorem toEo_spine2 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 2))
    (p q : Node) : (Node.app (.kind k) #[p, q]).toEo = eoApp2 op p.toEo q.toEo := by
  rw [toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts, eoApp2]

theorem toEo_mult2 (c x : Node) : (Node.app (.kind .MULT) #[c, x]).toEo =
    eoApp2 .mult c.toEo (eoApp2 .mult x.toEo (typedNil .mult c.toEo)) := by
  rw [toEo_app]; simp [Op.eoShape, Kind.eoShape, AppShape.toEo, eoRightAssocNil, Nil.eval]

theorem toEo_toReal (d : Node) : (Node.app (.kind .TO_REAL) #[d]).toEo = eoApp1 .to_real d.toEo := by
  rw [toEo_app]; simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, eoApp1]

/-- The operator of a relation that `arith_poly_norm_rel` relates. -/
def relOp? : Kind → Option UserOp
  | .LT => some .lt
  | .LEQ => some .leq
  | .EQUAL => some .eq
  | .GEQ => some .geq
  | .GT => some .gt
  | _ => none

private theorem relOp_exists {k : Kind} (h : isRelation k = true) : ∃ op, relOp? k = some op := by
  unfold isRelation at h
  split at h <;> first | exact ⟨_, rfl⟩ | contradiction

theorem relOp_shape {k : Kind} {op : UserOp} (h : relOp? k = some op) :
    k.eoShape = .spine (Term.UOp op) (.exactly 2) := by
  unfold relOp? at h; split at h <;> (try cases h) <;> rfl

theorem eo_eq_self {t : Term} (h : t ≠ .Stuck) : __eo_eq t t = .Boolean true := by
  unfold __eo_eq; split <;> simp_all [native_teq]

/-- What `isDiffOf` decides, as Logos's `__is_eq_maybe_to_real` checks it. -/
theorem isDiffOf_maybe {x p q : Node} (h : isDiffOf x p q = true) :
    __is_eq_maybe_to_real x.toEo (eoApp2 .neg p.toEo q.toEo) = .Boolean true := by
  simp only [isDiffOf, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · rw [toEo_spine2 rfl]
    simp [__is_eq_maybe_to_real, eoApp2, __eo_eq, native_teq, native_ite]
  · rw [toEo_toReal, toEo_spine2 rfl]
    simp [__is_eq_maybe_to_real, __eo_l_1___is_eq_maybe_to_real, eoApp1, eoApp2, __eo_eq, native_teq,
      native_ite, __eo_requires, native_not]

private def signTerm (x : Term) :=
  __eo_ite (__eo_is_neg x) (.Numeral (-1))
    (__eo_ite (__eo_is_neg (__eo_neg x)) (.Numeral 1) (.Numeral 0))

private theorem coeffTest {k : Kind} {op : UserOp} (hop : relOp? k = some op)
    {x y : Term} (hx : __eo_eq (__eo_to_q x) (.Rational (native_mk_rational 0 1)) = .Boolean false)
    (hy : __eo_eq (__eo_to_q y) (.Rational (native_mk_rational 0 1)) = .Boolean false)
    (hs : op = .eq ∨ __eo_eq (signTerm x) (signTerm y) = .Boolean true) :
    __is_poly_norm_rel_consts (eoApp2 op x y) = .Boolean true := by
  rw [eoApp2, __is_poly_norm_rel_consts, hx, hy]
  have h : __is_poly_norm_rel_consts_rel (.Apply (.Apply (.UOp op) x) y) = .Boolean true := by
    unfold relOp? at hop
    split at hop <;> cases hop <;> first | rfl | exact hs.resolve_left (by decide)
  rw [h]; rfl

private theorem relCoeffsSound {k : Kind} {op : UserOp} {x y : Node}
    (hop : relOp? k = some op) (h : relCoeffsOk k x y = true) :
    typedNil .mult x.toEo = typedNil .mult y.toEo ∧
    __eo_to_q (typedNil .mult x.toEo) = .Rational (native_mk_rational 1 1) ∧
    __is_poly_norm_rel_consts (eoApp2 op x.toEo y.toEo) = .Boolean true := by
  have he : k = .EQUAL → op = .eq := by rintro rfl; cases hop; rfl
  unfold relCoeffsOk at h
  split at h
  · rename_i a b
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    rw [Node.toEo, Node.toEo, Const.toEo, Const.toEo]
    refine ⟨rfl, rfl, coeffTest hop ?_ ?_ (hs.imp he fun e => ?_)⟩
    · simp [__eo_to_q, native_to_real, native_mk_rational, __eo_eq, native_teq, Ne.symm ((Int.cast_ne_zero (α := ℚ)).mpr ha)]
    · simp [__eo_to_q, native_to_real, native_mk_rational, __eo_eq, native_teq, Ne.symm ((Int.cast_ne_zero (α := ℚ)).mpr hb)]
    · have step (z : Int) (hz : z ≠ 0) :
          signTerm (.Numeral z) = .Numeral (if decide (z < 0) then -1 else 1) := by
        rcases lt_or_gt_of_ne hz with hn | hp
        · simp [signTerm, __eo_is_neg, native_zlt, hn, __eo_ite, native_ite, native_teq]
        · simp [signTerm, __eo_is_neg, native_zlt, __eo_neg, native_zneg,
            hp.not_gt, hp, __eo_ite, native_ite, native_teq]
      rw [step a ha, step b hb, e]
      simp [__eo_eq, native_teq]
  · rename_i a b
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    rw [Node.toEo, Node.toEo, Const.toEo, Const.toEo]
    refine ⟨rfl, rfl, coeffTest hop ?_ ?_ (hs.imp he fun e => ?_)⟩
    · simp [__eo_to_q, native_mk_rational, __eo_eq, native_teq, Ne.symm ha]
    · simp [__eo_to_q, native_mk_rational, __eo_eq, native_teq, Ne.symm hb]
    · have step (z : Rat) (hz : z ≠ 0) :
          signTerm (.Rational z) = .Numeral (if decide (z < 0) then -1 else 1) := by
        rcases lt_or_gt_of_ne hz with hn | hp
        · simp [signTerm, __eo_is_neg, native_qlt, native_mk_rational, hn, __eo_ite, native_ite, native_teq]
        · simp [signTerm, __eo_is_neg, native_qlt, native_mk_rational, __eo_neg, native_qneg,
            hp.not_gt, hp, __eo_ite, native_ite, native_teq]
      rw [step a ha, step b hb, e]
      simp [__eo_eq, native_teq]
  · contradiction

theorem relPartsOk_prog {n m a b : Node} {p : RelParts} (h : relPartsOk n m a b p = true) :
    __eo_prog_arith_poly_norm_rel (eqFormula n m) (Proof.pf (eqFormula a b)) = eqFormula n m := by
  simp only [relPartsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hx⟩, hy⟩, hcoeff⟩ := h
  obtain ⟨op, hop⟩ := relOp_exists hk
  obtain ⟨hone, hq, hc⟩ := relCoeffsSound hop hcoeff
  have hs := relOp_shape hop
  have hne : typedNil UserOp.mult p.cx.toEo ≠ .Stuck := by
    intro e; rw [e] at hq; simp [__eo_to_q] at hq
  have hdx := isDiffOf_maybe hx
  have hdy := isDiffOf_maybe hy
  simp only [eqFormula, toEo_spine2 hs, toEo_mult2]
  simp only [eoApp2] at hdx hdy hc ⊢
  rw [← hone]
  simp only [__eo_prog_arith_poly_norm_rel, eo_eq_self hne, __eo_eq, native_teq, __eo_and, native_and,
    __eo_requires, native_ite, native_not, hq, hc, hdx, hdy]
  simp <;> rfl

theorem relShapeOk_prog {n m a b : Node} (h : relShapeOk n m a b = true) :
    __eo_prog_arith_poly_norm_rel (eqFormula n m) (Proof.pf (eqFormula a b)) = eqFormula n m := by
  unfold relShapeOk at h
  split at h
  · exact relPartsOk_prog h
  · cases h

/-- **The static `arith_poly_norm_rel` steps are CPC steps**, given the Eunoia
types of the two equations (derived from their SMT types in `ArithNorm.lean`). -/
theorem arithRel_provesEq_of_typeof {n m a b : Node} (h : ArithRelOk n m a b)
    (htyP : __eo_typeof (eqFormula a b) = .Bool) (htyF : __eo_typeof (eqFormula n m) = .Bool) :
    ProvesEq (StaticProc.arithRelCmds n m a b) n m := by
  obtain ⟨⟨hs, hp⟩, hF, hshape⟩ := h
  obtain ⟨hty, heq⟩ := sameArithSort_sound hs
  have hF := checkedEq_sound hF
  have hrel := relShapeOk_prog hshape
  have hP := prog_poly_norm_eq (polyEq_get_norm hty heq hp)
  have hbP := is_bool_type_of_typeof (eqFormula_ne_stuck a b) htyP
  have hbF := is_bool_type_of_typeof (eqFormula_ne_stuck n m) htyF
  have hrun : runFromEmpty (StaticProc.arithRelCmds n m a b) =
      CState.cons (CStateObj.proven (eqFormula n m))
        (CState.cons (CStateObj.proven (eqFormula a b)) CState.nil) := by
    show __eo_invoke_cmd_list CState.nil
      (.cons (.step .arith_poly_norm (.cons (eqFormula a b) .nil) .nil)
        (.cons (.step .arith_poly_norm_rel (.cons (eqFormula n m) .nil) (.cons 0 .nil)) .nil)) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [show __eo_cmd_step_proven CState.nil CRule.arith_poly_norm (.cons (eqFormula a b) .nil) .nil =
      __eo_prog_arith_poly_norm (eqFormula a b) from rfl, hP, __eo_push_proven, hbP, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [show __eo_cmd_step_proven (CState.cons (CStateObj.proven (eqFormula a b)) CState.nil)
        CRule.arith_poly_norm_rel (.cons (eqFormula n m) .nil) (.cons 0 .nil) =
      __eo_prog_arith_poly_norm_rel (eqFormula n m) (Proof.pf (eqFormula a b)) from rfl, hrel,
      __eo_push_proven, hbF, __eo_push_proven_check]
  refine ⟨?_, ?_, ?_⟩
  · refine CmdListTranslationOk.cons _ _ ?_ (CmdListTranslationOk.cons _ _ ?_ CmdListTranslationOk.nil)
    · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
      show __smtx_typeof (__eo_to_smt (eqFormula a b)) ≠ .None
      rw [heq]; simp
    · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
      show __smtx_typeof (__eo_to_smt (eqFormula n m)) ≠ .None
      rw [hF]; simp
  · rw [hrun]; rfl
  · rw [hrun]; rfl

end Telos.PolyNorm
