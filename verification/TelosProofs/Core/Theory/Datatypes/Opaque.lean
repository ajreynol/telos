import TelosProofs.Core.Node.EoNe
import TelosProofs.Core.Theory.Datatypes.Shape

/-! Comparisons of fields headed by variables, built-in operators, functions, or selectors. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

def compareTerms (a b : Term) : Term :=
  __eo_ite (__eo_eq a b) (.Boolean false) (__are_distinct_terms_type a b (__eo_typeof a))

private def literal : Term → Bool
  | .Boolean _ | .Numeral _ | .Rational _ | .Binary .. | .String _ => true
  | _ => false

private structure OpaqueTerm (t : Term) : Prop where
  scalar : literal t = false
  head : ctorOk (appHead t) = .Boolean false

private theorem opaqueSpine {f : Term} (h : OpaqueTerm f) (xs : List Term) :
    OpaqueTerm (xs.foldl Term.Apply f) := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact ih ⟨rfl, h.head⟩

open EoNeProof in
private theorem opaqueKind {k : Kind} {t : Term} (ht : k ≠ .TUPLE) (hu : k ≠ .TUPLE_UNIT)
    (h : keyOf (headOf t) = some (.kind k)) : OpaqueTerm t := by
  have hhead : OpaqueTerm (headOf t) := by
    generalize headOf t = u at h ⊢
    unfold keyOf at h
    split at h <;> try cases h
    rename_i o
    have nt : UserOp.tuple ≠ o := by
      rintro rfl
      exact ht (EoKey.kind.inj (Option.some.inj h).symm)
    have nu : UserOp.tuple_unit ≠ o := by
      rintro rfl
      exact hu (EoKey.kind.inj (Option.some.inj h).symm)
    exact ⟨rfl, by simp [ctorOk, appHead, __eo_dt_selectors, __eo_dt_selectors_main, __eo_is_eq,
      __eo_is_ok, native_and, native_teq, native_not, nt, nu, eo_ite_false]⟩
  clear h
  induction t using headOf.induct with
  | case1 f x ih => exact ⟨rfl, (ih hhead).head⟩
  | case2 t hn => rw [headOf.eq_2 t hn] at hhead; exact hhead

private theorem opaqueTerm {n : Node} (hs : n.toEo ≠ .Stuck) (h : opaqueHead n = true) :
    OpaqueTerm n.toEo := by
  unfold opaqueHead at h
  split at h
  · rw [Node.toEo]
    exact ⟨rfl, by simp [ctorOk, appHead, __eo_dt_selectors, __eo_dt_selectors_main, __eo_is_eq,
      __eo_is_ok, native_and, native_teq, native_not, eo_ite_false]⟩
  · rw [Node.toEo]
    exact ⟨rfl, by simp [ctorOk, appHead, __eo_dt_selectors, __eo_dt_selectors_main, __eo_is_eq,
      __eo_is_ok, native_and, native_teq, native_not, eo_ite_false]⟩
  · rename_i k cs
    simp at h
    exact opaqueKind h.1.2 h.2 (EoNeProof.kind_view h.1.1 cs hs).1
  · rename_i name T cs
    have hs : 1 ≤ cs.size := by
      have hn : cs ≠ #[] := by simpa using h
      by_contra he
      exact hn (Array.size_eq_zero_iff.mp (by omega))
    rw [toEo_app]
    have he : 1 ≤ (cs.toList.map Node.toEo).length := by simpa using hs
    simp only [Op.eoShape, nodeEoShape, Node.toEo, isFnSkolemTerm, ite_eq_right (by decide : ¬false = true),
      AppShape.toEo]
    have hh : (Arity.atLeast 1).accepts (cs.toList.map Node.toEo).length = true := decide_eq_true he
    rw [ite_eq_left hh]
    apply opaqueSpine
    exact ⟨rfl, by simp [ctorOk, appHead, __eo_dt_selectors, __eo_dt_selectors_main, __eo_is_eq,
      __eo_is_ok, native_and, native_teq, native_not, eo_ite_false]⟩
  · rename_i s d i j cs
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show cs.toList.length = 1 by simpa using beq_iff_eq.mp h)
    rw [toEo_app, ha]
    simp only [Op.eoShape, nodeEoShape, Node.toEo, Const.toEo, AppShape.toEo, Arity.accepts]
    exact ⟨rfl, by simp [ctorOk, appHead, __eo_dt_selectors, __eo_dt_selectors_main, __eo_is_eq,
      __eo_is_ok, native_and, native_teq, native_not, eo_ite_false]⟩
  · cases h

private theorem stuckIte (a b : Term) : __eo_ite .Stuck a b = .Stuck := by simp [native_ite, native_teq]

private theorem opaqueDt (a b : Term)
    (h : ctorOk (appHead a) = .Boolean false ∨ ctorOk (appHead b) = .Boolean false) :
    __dt_distinct_terms a b = .Stuck := by
  by_cases ha : a = .Stuck
  · subst a
    rw [__dt_distinct_terms.eq_1]
  by_cases hb : b = .Stuck
  · subst b
    rw [__dt_distinct_terms.eq_2 _ ha]
  by_cases af : ∃ f x, a = .Apply f x
  · obtain ⟨f, x, rfl⟩ := af
    by_cases bf : ∃ g y, b = .Apply g y
    · obtain ⟨g, y, rfl⟩ := bf
      rw [__dt_distinct_terms.eq_3, opaqueDt f g h, stuckIte]
    · rw [__dt_distinct_terms.eq_5 _ _ _ hb (fun g y e => bf ⟨g, y, e⟩)]
      exact opaqueDt f b h
  · by_cases bf : ∃ g y, b = .Apply g y
    · obtain ⟨g, y, rfl⟩ := bf
      rw [__dt_distinct_terms.eq_4 _ _ _ ha (fun f x e => af ⟨f, x, e⟩)]
      exact opaqueDt a g h
    · have nf : ∀ f x, a ≠ .Apply f x := fun f x e => af ⟨f, x, e⟩
      have ng : ∀ g y, b ≠ .Apply g y := fun g y e => bf ⟨g, y, e⟩
      rw [__dt_distinct_terms.eq_6 _ _ ha nf hb ng (fun f x _ _ e _ => nf f x e)]
      have hhead {t : Term} (h : ∀ x y, t ≠ .Apply x y) : appHead t = t := by
        cases t <;> first | rfl | exact (h _ _ rfl).elim
      rw [hhead nf, hhead ng] at h
      change __eo_requires (__eo_and (ctorOk a) (ctorOk b)) _ _ = _
      rcases h with h | h <;> rw [h]
      · generalize ctorOk b = t
        cases t <;> simp [__eo_and, __eo_requires, native_ite, native_teq, native_and]
      · generalize ctorOk a = t
        cases t <;> simp [__eo_and, __eo_requires, native_ite, native_teq, native_and]
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_all [Term.Apply.sizeOf_spec]; omega

private theorem notScalar {t : Term} (h : literal t = false) :
    __eo_is_z t = .Boolean false ∧ __eo_is_q t = .Boolean false ∧ __eo_is_str t = .Boolean false ∧
      __eo_is_bin t = .Boolean false ∧ __eo_is_bool t = .Boolean false := by
  cases t <;> simp_all [literal, __eo_is_z, __eo_is_q, __eo_is_str, __eo_is_bin, __eo_is_bool,
    __eo_is_z_internal, __eo_is_q_internal, __eo_is_str_internal, __eo_is_bin_internal, __eo_is_bool_internal,
    native_and, native_teq, native_not]

private theorem falseAnd {p : Term → Term} (h : ∀ t, ∃ b, p t = .Boolean b) {a b : Term}
    (hf : p a = .Boolean false ∨ p b = .Boolean false) :
    __eo_and (p a) (p b) = .Boolean false := by
  rcases hf with hf | hf
  · obtain ⟨v, hv⟩ := h b
    rw [hf, hv]
    rfl
  · obtain ⟨v, hv⟩ := h a
    rw [hv, hf]
    cases v <;> rfl

private theorem typeFalse {a b : Term} {T : TypeNode} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck)
    (hc : OpaqueTerm a ∨ OpaqueTerm b) (hs : opaqueSort T = true) :
    __are_distinct_terms_type a b T.toEo = .Boolean false := by
  have hdt := opaqueDt a b (hc.imp OpaqueTerm.head OpaqueTerm.head)
  have hl := hc.imp (fun h => notScalar h.scalar) (fun h => notScalar h.scalar)
  cases T <;> simp only [opaqueSort] at hs
  all_goals try contradiction
  all_goals rw [TypeNode.toEo]
  · rw [__are_distinct_terms_type.eq_8 _ _ ha hb]
    exact falseAnd (p := __eo_is_bool) (fun t => ⟨_, rfl⟩) (hl.imp (fun h => h.2.2.2.2) (fun h => h.2.2.2.2))
  · rw [__are_distinct_terms_type.eq_4 _ _ ha hb]
    exact falseAnd (p := __eo_is_z) (fun t => ⟨_, rfl⟩) (hl.imp And.left And.left)
  · rw [__are_distinct_terms_type.eq_5 _ _ ha hb]
    exact falseAnd (p := __eo_is_q) (fun t => ⟨_, rfl⟩) (hl.imp (fun h => h.2.1) (fun h => h.2.1))
  · rw [__are_distinct_terms_type.eq_6 _ _ ha hb]
    exact falseAnd (p := __eo_is_str) (fun t => ⟨_, rfl⟩) (hl.imp (fun h => h.2.2.1) (fun h => h.2.2.1))
  · rw [__are_distinct_terms_type.eq_7 _ _ _ ha hb]
    exact falseAnd (p := __eo_is_bin) (fun t => ⟨_, rfl⟩) (hl.imp (fun h => h.2.2.2.1) (fun h => h.2.2.2.1))
  all_goals
    rw [__are_distinct_terms_type.eq_11 _ _ _ ha hb (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hdt]
    change __eo_ite (.Boolean false) _ _ = _
    rw [eo_ite_false]

theorem opaqueComparison_sound [LogosFacts] {a b : Node} {v : Bool} (h : opaqueComparison a b = some v) :
    compareTerms a.toEo b.toEo = .Boolean v := by
  unfold opaqueComparison at h
  split at h
  next hhead =>
    obtain ⟨T, _, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    next htyped =>
      cases h
      simp only [Bool.and_eq_true] at htyped
      obtain ⟨⟨hsort, hty⟩, hb⟩ := htyped
      have ha := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact typedAs_wellTyped hty)
      have hb := Template.toEo_ne_stuck (checked_ne_none hb)
      have ho := (Bool.or_eq_true_iff.mp hhead).imp (opaqueTerm ha) (opaqueTerm hb)
      rw [compareTerms, typeOf (typedAs_sound hty), typeFalse ha hb ho hsort, eo_eq ha hb]
      cases decide (b.toEo = a.toEo) <;> rfl
    next => cases h
  next => cases h

end Telos.DtRewrite
