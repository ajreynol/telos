import Telos.Core.Native.StringsGen

/-! `aci_norm` of concatenations in linear time.

The normal form of an associative operator `f` (`__get_a_norm_rec`) is the
concatenation (`__eo_list_concat`) of the normal forms of the two sides of each
application, and each concatenation first finds the nil of both lists
(`__eo_get_nil_rec`), which takes their length: so a right-nested concatenation
of `n` terms (`str.++`, `re.++`, `concat`) takes a time quadratic in `n`. Here
the normal form is computed with its nil (`normNil`), and the nil of a
concatenation is that of its second list (`nil_concat`). The program
(`__eo_prog_aci_norm`) is replaced by the one using it (`progFast`), equal to it
(`aciNorm_csimp`). -/

open Eo SmtEval

set_option linter.unusedSimpArgs false

namespace Telos.NativeStrings

theorem getNil_stuck (f : Term) : __eo_get_nil_rec f Term.Stuck = Term.Stuck := by
  cases f <;> rfl

theorem getNil_cons (f g x y : Term) (hf : f ≠ Term.Stuck) :
    __eo_get_nil_rec f (Term.Apply (Term.Apply g x) y) =
      if f = g then __eo_get_nil_rec f y else Term.Stuck := by
  rw [__eo_get_nil_rec.eq_def]
  cases f <;> simp_all [__eo_requires, native_ite, native_teq, native_not] <;> split <;> simp_all

theorem mkApply_app (g x r : Term) :
    __eo_mk_apply (Term.Apply g x) r = if r = Term.Stuck then Term.Stuck else Term.Apply (Term.Apply g x) r := by
  cases r <;> simp [__eo_mk_apply]

/-- The nil of a concatenation of lists is that of the second, when the first
is a list (its nil is not stuck). -/
theorem nil_concat (f : Term) : ∀ (a b : Term), __eo_get_nil_rec f a ≠ Term.Stuck →
    __eo_get_nil_rec f (__eo_list_concat_rec a b) = __eo_get_nil_rec f b := by
  intro a b
  fun_induction __eo_list_concat_rec a b with
  | case1 => intro h; exact absurd (getNil_stuck f) h
  | case2 x h0 => intro _; rw [getNil_stuck]
  | case3 g x y z hz ih =>
    intro h
    have hf : f ≠ Term.Stuck := by rintro rfl; exact h rfl
    rw [getNil_cons f g x y hf] at h
    split at h
    · rename_i hfg
      subst hfg
      have ih' := ih h
      rw [mkApply_app]
      split
      · rename_i hr; rw [hr] at ih'; rw [getNil_stuck, ← ih', getNil_stuck]
      · rw [getNil_cons f f x _ hf]; simp [ih']
    · exact absurd rfl h
  | case4 a z h1 h2 h3 => intro _; rfl

/-- `__get_a_norm_rec f id t` and its nil. -/
def normNil (f id : Term) : Term → Term × Term
  | Term.Apply (Term.Apply g x1) x2 =>
    if native_teq f Term.Stuck = false ∧ native_teq id Term.Stuck = false ∧ native_teq g f = true then
      let p := normNil f id x1
      let q := normNil f id x2
      if native_teq p.2 q.2 = true ∧ native_teq p.2 Term.Stuck = false then
        (__eo_list_concat_rec p.1 q.1, q.2)
      else (Term.Stuck, Term.Stuck)
    else
      let r := __get_a_norm_rec f id (Term.Apply (Term.Apply g x1) x2)
      (r, __eo_get_nil_rec f r)
  | t =>
    let r := __get_a_norm_rec f id t
    (r, __eo_get_nil_rec f r)

theorem normRec_cons (f id x1 x2 : Term) (hf : f ≠ Term.Stuck) (hid : id ≠ Term.Stuck) :
    __get_a_norm_rec f id (Term.Apply (Term.Apply f x1) x2) =
      __eo_list_concat f (__get_a_norm_rec f id x1) (__get_a_norm_rec f id x2) := by
  rw [__get_a_norm_rec.eq_def]
  cases f <;> cases id <;> simp_all [__eo_ite, __eo_eq, native_ite, native_teq]

theorem eoEq_self (x : Term) (hx : x ≠ Term.Stuck) : __eo_eq x x = Term.Boolean true := by
  cases x <;> simp_all [__eo_eq, native_teq]

theorem listConcat_ok (f a b : Term) (h : __eo_get_nil_rec f a = __eo_get_nil_rec f b)
    (hs : __eo_get_nil_rec f a ≠ Term.Stuck) :
    __eo_list_concat f a b = __eo_list_concat_rec a b := by
  rw [__eo_list_concat, ← h, eoEq_self _ hs]
  simp [__eo_requires, native_ite, native_teq, native_not]

theorem listConcat_bad (f a b : Term)
    (h : ¬(__eo_get_nil_rec f a = __eo_get_nil_rec f b ∧ __eo_get_nil_rec f a ≠ Term.Stuck)) :
    __eo_list_concat f a b = Term.Stuck := by
  rw [__eo_list_concat]
  generalize __eo_get_nil_rec f a = na at h ⊢
  generalize __eo_get_nil_rec f b = nb at h ⊢
  by_cases hna : na = Term.Stuck
  · subst hna; simp [__eo_eq, __eo_requires, native_ite, native_teq, native_not]
  · by_cases hnb : nb = Term.Stuck
    · subst hnb; cases na <;> simp_all [__eo_eq, __eo_requires, native_ite, native_teq, native_not]
    · have hne : na ≠ nb := fun e => h ⟨e, hna⟩
      have he : __eo_eq na nb = Term.Boolean false := by
        rw [__eo_eq.eq_def]
        split
        · exact absurd rfl hna
        · exact absurd rfl hnb
        · simp only [native_teq, Term.Boolean.injEq, decide_eq_false_iff_not]
          exact fun e => hne e.symm
      rw [he]; simp [__eo_requires, native_ite, native_teq, native_not]

theorem normNil_eq (f id t : Term) :
    normNil f id t = (__get_a_norm_rec f id t, __eo_get_nil_rec f (__get_a_norm_rec f id t)) := by
  fun_induction normNil f id t with
  | case1 =>
    rename_i g x1 x2 hc p q hn ih₁ ih₂
    simp only [native_teq, decide_eq_false_iff_not, decide_eq_true_eq] at hc
    obtain ⟨hf, hid, hg⟩ := hc
    subst hg
    simp only [p, q, ih₁, ih₂, native_teq, decide_eq_false_iff_not, decide_eq_true_eq] at hn ⊢
    rw [normRec_cons g id x1 x2 hf hid, listConcat_ok _ _ _ hn.1 hn.2, nil_concat _ _ _ hn.2]
  | case2 =>
    rename_i g x1 x2 hc p q hn ih₁ ih₂
    simp only [native_teq, decide_eq_false_iff_not, decide_eq_true_eq] at hc
    obtain ⟨hf, hid, hg⟩ := hc
    subst hg
    simp only [p, q, ih₁, ih₂, native_teq, decide_eq_false_iff_not, decide_eq_true_eq] at hn ⊢
    rw [normRec_cons g id x1 x2 hf hid, listConcat_bad _ _ _ hn, getNil_stuck]
  | case3 => rfl
  | case4 => rfl

/-- `__get_a_norm`, by `normNil`. -/
def getANormFast : Term → Term
  | Term.Apply (Term.Apply f x) y =>
    let v := Term.Apply (Term.Apply f x) y
    __eo_list_singleton_elim f (normNil f (__eo_nil f (__eo_typeof v)) v).1
  | _ => Term.Stuck

theorem getANormFast_eq (t : Term) : getANormFast t = __get_a_norm t := by
  rw [getANormFast.eq_def, __get_a_norm.eq_def]
  split <;> simp only [normNil_eq]

/-- `__get_aci_normal_form`, by `getANormFast` for the associative operators. -/
def aciNormalFormFast (t : Term) : Term :=
  match t with
  | Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) _) _ =>
    __eo_mk_apply (Term.Apply (Term.UOp UserOp._at__at_aci_sorted) (Term.UOp UserOp.bvxor)) (getANormFast t)
  | Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) _) _
  | Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) _) _
  | Term.Apply (Term.Apply (Term.UOp UserOp.concat) _) _ => getANormFast t
  | t => __get_aci_normal_form t

theorem aciNormalFormFast_eq (t : Term) : aciNormalFormFast t = __get_aci_normal_form t := by
  unfold aciNormalFormFast
  split <;> simp only [getANormFast_eq] <;> rfl

/-- `__eo_prog_aci_norm`, by `aciNormalFormFast`. -/
def progFast : Term → Term
  | Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b =>
    let _v0 := aciNormalFormFast b
    let _v1 := aciNormalFormFast a
    (__eo_requires (__eo_ite (__aci_norm_eq _v1 b) (Term.Boolean true)
      (__eo_ite (__aci_norm_eq _v0 a) (Term.Boolean true) (__aci_norm_eq _v1 _v0))) (Term.Boolean true)
      (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b))
  | _ => Term.Stuck

@[csimp] theorem aciNorm_csimp : @__eo_prog_aci_norm = @progFast := by
  funext t
  rw [__eo_prog_aci_norm.eq_def, progFast.eq_def]
  split <;> simp only [aciNormalFormFast_eq]

end Telos.NativeStrings
