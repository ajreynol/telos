import TelosProofs.Core.Theory.Quantifiers.FreeVars
import TelosProofs.Core.Theory.Quantifiers.BinderHead

/-! The native unused-variable check certifies the CPC quantifier rewrite. -/

open Eo Smtm SmtEval

namespace Telos.QuantRewrite

open Node AciProof QuantBinderProof QuantFreeVars

private theorem boundForm {v : Node} (h : isBoundVar v = true) :
    ∃ (x : String) (T : TypeNode), v = .boundVar x T := by
  cases v <;> simp_all [isBoundVar]

theorem distinctBinders_sound {xs : List BinderKey} {seen : Std.HashSet BinderKey}
    (h : distinctBinders xs seen = true) : xs.Nodup ∧ ∀ x ∈ xs, seen.contains x = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hnd, hm⟩ := ih hs
    have hnot : x ∉ xs := by
      intro he
      simpa using hm x he
    refine ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simpa using hx
    · have := hm y hy
      simp_all

theorem nodupBinderTerms {xs : List Node} (h : ∀ v ∈ xs, isBoundVar v = true)
    (hn : (xs.map binderKey).Nodup) : (xs.map Node.toEo).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn ⊢
    refine ⟨?_, ih (fun v hv => h v (by simp [hv])) hn.2⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    obtain ⟨s, S, rfl⟩ := boundForm (h x (by simp))
    obtain ⟨t, T, rfl⟩ := boundForm (h y (by simp [hy]))
    rw [Node.toEo, Node.toEo] at he
    obtain ⟨hnm, hty⟩ := Term.Var.inj he
    have hnm := QuantFreeVars.stringLit_inj (Term.String.inj hnm)
    have hkey : binderKey (.boundVar t T) = binderKey (.boundVar s S) := by
      simp [binderKey, ← TypeNode.toEo_eq_eo, hnm, hty]
    exact hn.1 (List.mem_map.mpr ⟨.boundVar t T, hy, hkey⟩)

private theorem removedTargets {xs ys : List Node} {ts : List Term}
    (hx : ∀ v ∈ xs, isBoundVar v = true)
    (hr : ∀ t ∈ ts, t ∈ xs.map Node.toEo ∧ t ∉ ys.map Node.toEo) :
    QuantFreeVars.Targets (removedBinders xs ys) ts := by
  intro t ht
  obtain ⟨hs, hy⟩ := hr t ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
  have hnot : v ∉ ys := fun he => hy (List.mem_map.mpr ⟨v, he, rfl⟩)
  obtain ⟨x, T, rfl⟩ := boundForm (hx v hv)
  refine ⟨x, T.eo, ?_, by rw [Node.toEo, TypeNode.toEo_eq_eo]⟩
  simp only [removedBinders, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map,
    List.mem_filter, Bool.not_eq_true']
  refine ⟨.boundVar x T, ⟨hv, ?_⟩, rfl⟩
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp he)
  exact hnot (Key.mk.inj he ▸ hv)

private theorem unusedAll (q : UserOp) (xs : Term) {names body}
    (hc : QuantFreeVars.check names body = true) :
    __get_unused_vars (eoApp2 q xs body.toEo) body.toEo =
      __eo_list_setof .__eo_List_cons xs := by
  have hb := QuantFreeVars.neStuck hc
  by_cases ha : ∃ f a b, body.toEo = .Apply (.Apply f a) b
  · obtain ⟨f, a, b, he⟩ := ha
    obtain ⟨hf, hb'⟩ := QuantFreeVars.doubleAppArgs hc he
    have hn : b ≠ body.toEo := by
      intro h
      have hs := congrArg sizeOf he
      rw [← h] at hs
      simp only [Term.Apply.sizeOf_spec] at hs
      omega
    have hguard : __eo_and (__eo_eq (.UOp q) f) (__eo_eq body.toEo b) =
        .Boolean false := by
      rw [eo_eq (by simp) hf, eo_eq hb hb', decide_eq_false hn]
      cases decide (f = .UOp q) <;> rfl
    have hstep := __get_unused_vars.eq_3 (.UOp q) xs body.toEo f a b
    rw [← he] at hstep
    rw [eoApp2, hstep, hguard, eo_ite_false,
      __eo_l_1___get_unused_vars.eq_2 _ _ _ _ hb, eo_eq_self hb, requires_true]
  · rw [eoApp2, __get_unused_vars.eq_4 _ _ (by simp) hb (fun _ _ _ f a b _ he => ha ⟨f, a, b, he⟩),
      __eo_l_1___get_unused_vars.eq_2 _ _ _ _ hb, eo_eq_self hb, requires_true]

private theorem binderMem {xs : List Node} {v : Node}
    (h : (Std.HashSet.ofList (xs.map Key.mk)).contains ⟨v⟩ = true) : v ∈ xs := by
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨w, hw, he⟩ := h
  exact Key.mk.inj he ▸ hw

private theorem binderNe {xs : List Node} (h : ∀ v ∈ xs, isBoundVar v = true) :
    ∀ t ∈ xs.map Node.toEo, t ≠ .Stuck := by
  intro t ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  obtain ⟨x, T, rfl⟩ := boundForm (h v hv)
  rw [Node.toEo]
  simp

private theorem bindersOk {xs ys : List Node} {body}
    (h : unusedBindersOk xs ys body = true) :
    (∀ v ∈ xs, isBoundVar v = true) ∧ (∀ v ∈ ys, v ∈ xs) ∧ (ys.map binderKey).Nodup ∧
    QuantFreeVars.check (removedBinders xs ys) body = true := by
  simp only [unusedBindersOk, Bool.and_eq_true_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨hx, hy⟩, hd⟩, hc⟩ := h
  exact ⟨hx, fun v hv => binderMem (hy v hv), (distinctBinders_sound hd).1, hc⟩

private theorem occurrenceAll {q xs body} (h : unusedBindersOk xs [] body = true) :
    __contains_atomic_term_list_free_rec body.toEo
      (__get_unused_vars (eoApp2 q (eoList (xs.map Node.toEo)) body.toEo) body.toEo)
      Term.__eo_List_nil = .Boolean false := by
  obtain ⟨hx, _, _, hc⟩ := bindersOk h
  rw [unusedAll _ _ hc, setofBinders _ (binderNe hx)]
  exact QuantFreeVars.sound hc (removedTargets (ys := []) hx (by simp [mem_setofL])) []

private theorem occurrencePartial {q xs ys body} (hq : q = .forall ∨ q = .exists)
    (h : unusedBindersOk xs ys body = true) :
    __contains_atomic_term_list_free_rec (eoApp2 q (eoList (ys.map Node.toEo)) body.toEo)
      (__get_unused_vars (eoApp2 q (eoList (xs.map Node.toEo)) body.toEo)
        (eoApp2 q (eoList (ys.map Node.toEo)) body.toEo)) Term.__eo_List_nil = .Boolean false := by
  obtain ⟨hx, hy, hd, hc⟩ := bindersOk h
  let orig := setofL (xs.map Node.toEo)
  let kept := ys.map Node.toEo
  have ho : ∀ v ∈ orig, v ≠ .Stuck := fun v hv => binderNe hx v (mem_setofL.mp hv)
  have hsub : kept ⊆ orig := by
    intro v hv
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp hv
    exact mem_setofL.mpr (List.mem_map.mpr ⟨y, hy y hy', rfl⟩)
  have hi := includeBinders ((nodupBinderTerms (fun v hv => hx v (hy v hv)) hd).subperm hsub) ho
  have hd := diffBinders orig kept (nodup_setofL _) ho (fun v hv => ho v (hsub hv))
  rw [eoApp2, eoApp2, __get_unused_vars.eq_3, eo_eq_self (by simp), eo_eq_self (QuantFreeVars.neStuck hc)]
  change __contains_atomic_term_list_free_rec (eoApp2 q (eoList kept) body.toEo)
    (__eo_ite (.Boolean true) _ _) _ = _
  rw [eo_ite_true, setofBinders _ (binderNe hx), hi, requires_true, hd]
  refine QuantFreeVars.soundBinder hc ?_ q hq ys (fun v hv => hx v (hy v hv))
  apply removedTargets hx
  intro v hv
  simp only [List.mem_filter, decide_eq_true_eq, orig, mem_setofL] at hv
  exact hv

private theorem acceptsUnused {q : UserOp} {xs body m : Term}
    (hk : q = .forall ∨ q = .exists)
    (h : __contains_atomic_term_list_free_rec m (__get_unused_vars (eoApp2 q xs body) m)
      Term.__eo_List_nil = .Boolean false) :
    __eo_prog_quant_unused_vars (eoApp2 .eq (eoApp2 q xs body) m) =
      eoApp2 .eq (eoApp2 q xs body) m := by
  simp only [eoApp2] at h ⊢
  rw [__eo_prog_quant_unused_vars.eq_1, h]
  rcases hk with rfl | rfl <;> rfl

theorem unusedVars_step {n m} (h : unusedVarsOk n m = true) :
    __eo_prog_quant_unused_vars (eqFormula n m) = eqFormula n m := by
  unfold unusedVarsOk at h
  split at h
  next k xs body =>
    obtain ⟨hk, h⟩ := Bool.and_eq_true_iff.mp h
    have hk' : k = .FORALL ∨ k = .EXISTS := by simpa using hk
    have hq : binderOp k = .forall ∨ binderOp k = .exists := by rcases hk' with rfl | rfl <;> simp [binderOp]
    simp only [eqFormula, binderEo hk' xs body [] (by decide)]
    split at h
    next he =>
      obtain rfl := beq_iff_eq.mp he
      exact acceptsUnused hq (occurrenceAll h)
    next =>
      split at h
      next =>
        obtain ⟨hshape, h⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨hj, hb⟩ := Bool.and_eq_true_iff.mp hshape
        obtain rfl := beq_iff_eq.mp hj
        obtain rfl := beq_iff_eq.mp hb
        rw [binderEo hk' _ _ [] (by decide)]
        apply acceptsUnused hq
        apply occurrencePartial hq
        simpa using h
      next => cases h
  next => cases h

end Telos.QuantRewrite
