import Telos.Core.Theory.Quantifiers.Rewrite
import TelosProofs.Core.Theory.Quantifiers.BinderList
import TelosProofs.Core.Theory.Quantifiers.BinderHead
import TelosProofs.Core.Theory.Quantifiers.UnusedVars
import TelosProofs.Core.Theory.Quantifiers.DtSplit

/-! Logos accepts the native quantifier rewrites. -/

open Eo Smtm SmtEval

namespace Telos.QuantRewrite

open Node AciProof QuantBinderProof

private theorem dropPatterns_toEo (n : Node) : (dropPatterns n).toEo = n.toEo := by
  match n with
  | .app op ⟨cs⟩ =>
    rw [dropPatterns_app, toEo_app, toEo_app]
    have he : ((patternFreeArgs op cs).map dropPatterns).map Node.toEo =
        (patternFreeArgs op cs).map Node.toEo := by
      rw [List.map_map]
      exact List.map_congr_left fun c hc => dropPatterns_toEo c
    simp only [he]
    unfold patternFreeArgs
    split <;> rfl
  | .skolem .. | .var .. | .boundVar .. | .const .. => simp [dropPatterns]
termination_by sizeOf n
decreasing_by
  have := List.sizeOf_lt_of_mem (patternFreeArgs_subset op cs hc)
  simp [Node.app.sizeOf_spec]
  omega

theorem sameModuloPatterns_sound {n m : Node} (h : sameModuloPatterns n m = true) : n.toEo = m.toEo := by
  simp only [sameModuloPatterns, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · rw [← dropPatterns_toEo n, ← dropPatterns_toEo m, h]

private theorem count_getD (vs : List Node) (v : Node) :
    (counts vs).getD ⟨v⟩ 0 = vs.count v := by
  induction vs with
  | nil => simp [counts]
  | cons w ws ih =>
    rw [counts, Std.HashMap.getD_insert]
    by_cases h : w = v
    · subst w
      simp [ih]
    · have hne : (Key.mk w == Key.mk v) = false := by simpa using h
      simp [hne, ih, h]

private theorem perm_of_sameBinders {xs ys : List Node} (h : sameBinders xs ys = true) :
    xs.Perm ys := by
  simp only [sameBinders, Bool.and_eq_true_iff, List.all_eq_true, beq_iff_eq, count_getD] at h
  refine List.perm_iff_count.2 fun v => ?_
  by_cases hx : v ∈ xs
  · exact h.1 v hx
  by_cases hy : v ∈ ys
  · exact h.2 v hy
  rw [List.count_eq_zero_of_not_mem hx, List.count_eq_zero_of_not_mem hy]

private theorem forallEo (vs : Array Node) (body : Node) :
    (forallNode vs body).toEo = eoApp2 .forall (eoList (vs.toList.map Node.toEo)) body.toEo := by
  simp [forallNode, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo]

private theorem existsEo (vs : Array Node) (body : Node) :
    (existsNode vs body).toEo = eoApp2 .exists (eoList (vs.toList.map Node.toEo)) body.toEo := by
  simp [existsNode, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo]

private theorem notEo (body : Node) : (notNode body).toEo = eoApp1 .not body.toEo :=
  Template.toEo_spine1 rfl body

private theorem andEo (cs : Array Node) (h : 2 ≤ cs.size) :
    (mkNode .AND cs).toEo = eoRightAssocNil .and (.Boolean true) (cs.toList.map Node.toEo) := by
  have hl : 2 ≤ (cs.toList.map Node.toEo).length := by simpa using h
  simp only [mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, ite_eq_left hl, Nil.eval]

private theorem miniscopeAndChain (vs : Term) (hvs : vs ≠ .Stuck) (fs : List Term) :
    __mk_quant_miniscope_and vs (eoRightAssocNil .and (.Boolean true) fs) =
      eoRightAssocNil .and (.Boolean true) (fs.map (eoApp2 .forall vs)) := by
  induction fs with
  | nil => exact __mk_quant_miniscope_and.eq_3 _ hvs
  | cons f fs ih =>
    rw [eoRightAssocNil, eoApp2, __mk_quant_miniscope_and.eq_2 _ _ _ hvs, ih]
    have ht : eoRightAssocNil .and (.Boolean true) (fs.map (eoApp2 .forall vs)) ≠ .Stuck := by
      cases fs <;> simp [eoRightAssocNil, eoApp2]
    exact mk_apply (by simp) ht

private theorem existsElim_step {n m : Node} (h : existsElimOk n m = true) :
    __eo_prog_exists_elim (eqFormula n m) = eqFormula n m := by
  unfold existsElimOk at h
  split at h
  next vs body =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨ht, rfl⟩ := h
    have hb := Template.toEo_ne_stuck (a := body) (by rw [checked_bool ht]; decide)
    change __eo_prog_exists_elim
      (eqFormula (existsNode vs body) (notNode (forallNode vs (notNode body)))) =
        eqFormula (existsNode vs body) (notNode (forallNode vs (notNode body)))
    simp only [eqFormula, existsEo, notEo, forallEo, eoApp2, eoApp1]
    rw [__eo_prog_exists_elim.eq_1, eo_eq_self (eoList_ne _), eo_eq_self hb]
    rfl
  next => cases h

private theorem reordering_step {n m : Node} (h : varReorderingOk n m = true) :
    __eo_prog_quant_var_reordering (eqFormula n m) = eqFormula n m := by
  unfold varReorderingOk at h
  split at h
  next xs body pats ys other pats' =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hl, hl'⟩, he⟩, ht⟩, hv⟩, hp⟩ := h
    subst other
    have hb := Template.toEo_ne_stuck (a := body) (by rw [checked_bool ht]; decide)
    have hx : ∀ t ∈ xs.toList.map Node.toEo, t ≠ .Stuck := by
      rintro _ hm
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hm
      have hh : isBoundVar v = true := List.all_eq_true.mp hv v hv'
      cases v <;> simp_all [isBoundVar, Node.toEo]
    rw [eqFormula, binderEo (Or.inl rfl) _ _ _ (of_decide_eq_true hl),
      binderEo (Or.inl rfl) _ _ _ (of_decide_eq_true hl')]
    change __eo_prog_quant_var_reordering (eoApp2 .eq
      (eoApp2 .forall (eoList (xs.toList.map Node.toEo)) body.toEo)
      (eoApp2 .forall (eoList (ys.toList.map Node.toEo)) body.toEo)) = _
    simp only [eoApp2]
    rw [__eo_prog_quant_var_reordering.eq_1,
      eo_eq_self hb, listMeq ((perm_of_sameBinders hp).map Node.toEo) hx, requires_true, requires_true]
    rfl
  next => cases h

private theorem miniscopeAnd_step {n m : Node} (h : miniscopeAndOk n m = true) :
    __eo_prog_quant_miniscope_and (eqFormula n m) = eqFormula n m := by
  unfold miniscopeAndOk at h
  split at h
  next vs cs =>
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hc, rfl⟩ := h
    change __eo_prog_quant_miniscope_and
      (eqFormula (forallNode vs (mkNode .AND cs)) (mkNode .AND (cs.map (forallNode vs)))) =
        eqFormula (forallNode vs (mkNode .AND cs)) (mkNode .AND (cs.map (forallNode vs)))
    have hc' : 2 ≤ (cs.map (forallNode vs)).size := by simpa using hc
    simp only [eqFormula, forallEo, andEo _ hc, andEo _ hc', eoApp2]
    rw [__eo_prog_quant_miniscope_and.eq_1, miniscopeAndChain _ (eoList_ne _)]
    simp only [Array.toList_map, List.map_map, Function.comp_def, forallEo]
    exact requires_self (by cases cs.toList <;> simp [eoRightAssocNil, eoApp2]) _
  next => cases h

private theorem mergeStop {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS)
    {n : Node} (hhead : hasBinaryHead k n = false) (hnt : n.smtTypeF = .Bool) (xs : List Term) :
    __mk_quant_merge_prenex (.UOp (binderOp k)) n.toEo (eoList xs) =
      eoApp2 (binderOp k) (eoList xs) n.toEo := by
  have hn := Template.toEo_ne_stuck (a := n) (by rw [hnt]; decide)
  have hb : Term.UOp (binderOp k) ≠ .Stuck := by simp
  by_cases ha : ∃ f x y, n.toEo = .Apply (.Apply f x) y
  · obtain ⟨f, x, y, he⟩ := ha
    have hq : f ≠ .UOp (binderOp k) := by
      intro heq
      subst f
      exact not_binderHead hk hhead x y he
    rw [he, __mk_quant_merge_prenex.eq_4 _ _ _ _ _ hb (eoList_ne _)]
    have hfs : f ≠ .Stuck := by
      rintro rfl
      have hb' := (smtTypeF_eq n).symm.trans hnt
      change __smtx_typeof (__eo_to_smt n.toEo) = .Bool at hb'
      rw [he] at hb'
      change __smtx_typeof (.Apply (.Apply .None (__eo_to_smt x)) (__eo_to_smt y)) = .Bool at hb'
      rw [__smtx_typeof.eq_def] at hb'
      change __smtx_typeof_apply (__smtx_typeof (.Apply .None (__eo_to_smt x)))
        (__smtx_typeof (__eo_to_smt y)) = .Bool at hb'
      rw [__smtx_typeof.eq_def (SmtTerm.Apply .None _)] at hb'
      change __smtx_typeof_apply (__smtx_typeof_apply (__smtx_typeof .None) _) _ = .Bool at hb'
      rw [typeof_none] at hb'
      cases hb'
    have hc : __eo_eq (.UOp (binderOp k)) f = .Boolean false := by
      rw [eo_eq hb hfs, decide_eq_false hq]
    rw [hc, eo_ite_false, __eo_l_1___mk_quant_merge_prenex.eq_4 _ _ _ hb (by simp) (eoList_ne _)]
    rfl
  · rw [__mk_quant_merge_prenex.eq_5 _ _ _ hb hn (fun f x y he => ha ⟨f, x, y, he⟩)
        (eoList_ne _), __eo_l_1___mk_quant_merge_prenex.eq_4 _ _ _ hb hn (eoList_ne _)]
    rfl

private theorem mergeBinders_prog {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS) (n : Node)
    (xs : List Term) (hhead : hasBinaryHead k (mergeBinders k n).2 = false)
    (ht : (mergeBinders k n).2.smtTypeF = .Bool) :
    __mk_quant_merge_prenex (.UOp (binderOp k)) n.toEo (eoList xs) =
      eoApp2 (binderOp k) (eoList (xs ++ (mergeBinders k n).1.map Node.toEo))
        (mergeBinders k n).2.toEo := by
  fun_induction mergeBinders k n generalizing xs
  next j vs body rest hguard vars tail he ih =>
    have ⟨hj, hlen⟩ : j = k ∧ rest.length ≤ 1 := by
      simpa only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] using hguard
    subst j
    have hhead' : hasBinaryHead k (mergeBinders k body).2 = false := by simpa [he] using hhead
    have ht' : (mergeBinders k body).2.smtTypeF = .Bool := by simpa [he] using ht
    rw [binderEo hk _ _ _ hlen, eoApp2, __mk_quant_merge_prenex.eq_4 _ _ _ _ _ (by simp) (eoList_ne _),
      eo_eq_self (by simp), eo_ite_true, concatBinders, ih _ hhead' ht']
    simp [he, List.append_assoc, eoApp2]
  all_goals simpa using mergeStop hk hhead ht xs

private theorem mergeOrigin {k : Kind} (hk : k = .FORALL ∨ k = .EXISTS) {n : Node}
    (h : (mergeBinders k n).1 ≠ []) :
    ∃ vs body, n.toEo = eoApp2 (binderOp k) vs body := by
  rw [mergeBinders.eq_def] at h
  split at h
  next j vs body rest =>
    split at h
    next ht =>
      have ⟨hj, hlen⟩ : j = k ∧ rest.length ≤ 1 := by
        simpa only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] using ht
      subst j
      exact ⟨_, _, binderEo hk _ _ _ hlen⟩
    next => exact (h rfl).elim
  next => exact (h rfl).elim

private theorem mergePrenex_step {n m : Node} (h : mergePrenexOk n m = true) :
    __eo_prog_quant_merge_prenex (eqFormula n m) = eqFormula n m := by
  unfold mergePrenexOk at h
  split at h
  next k cs =>
    let n := Node.app (.kind k) cs
    cases he : mergeBinders k n with
    | mk vs body =>
      have h' := h
      change ((k == .FORALL || k == .EXISTS) && _) = true at h'
      rw [show mergeBinders k (Node.app (.kind k) cs) = (vs, body) from he] at h'
      simp only [Bool.and_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        List.isEmpty_eq_false_iff] at h'
      obtain ⟨hk, ⟨⟨⟨hne, hhead⟩, ht⟩, hm⟩⟩ := h'
      obtain ⟨xs, f, hf⟩ := mergeOrigin hk (n := n) (by rw [he]; exact hne)
      have hg := mergeBinders_prog hk n [] (by rw [he]; exact hhead) (by rw [he]; exact checked_bool ht)
      simp only [he, List.nil_append] at hg
      subst m
      have hr := binderEo hk vs.toArray body [] (by decide)
      change (mkNode k #[mkNode .BOUND_VAR_LIST vs.toArray, body]).toEo = _ at hr
      change __eo_prog_quant_merge_prenex (eqFormula n (mkNode k #[mkNode .BOUND_VAR_LIST vs.toArray, body])) =
        eqFormula n (mkNode k #[mkNode .BOUND_VAR_LIST vs.toArray, body])
      have hq : __eo_or (__eo_eq (.UOp (binderOp k)) (.UOp .forall))
          (__eo_eq (.UOp (binderOp k)) (.UOp .exists)) = .Boolean true := by
        rcases hk with rfl | rfl <;> rfl
      have hs : (mkNode k #[mkNode .BOUND_VAR_LIST vs.toArray, body]).toEo ≠ .Stuck := by
        rw [hr]; simp [eoApp2]
      rw [← hr] at hg
      simp only [eqFormula, hf, eoApp2]
      rw [__eo_prog_quant_merge_prenex.eq_1, hq, requires_true]
      change __eo_requires (__mk_quant_merge_prenex (.UOp (binderOp k)) (eoApp2 (binderOp k) xs f)
        (eoList [])) _ _ = _
      rw [← hf, hg, requires_self hs]
  next => cases h

/-- Every equation accepted by the node check is proved by the corresponding CPC step. -/
theorem provesEq [LogosFacts] {r : Rule} {n m : Node} (h : Ok r n m) : ProvesEq (cmds r n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have ht' : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact checkedBool_sound ht
  have harg : cArgListTranslationOk (.cons (eqFormula n m) .nil) :=
    ⟨by rw [eoHasSmtTranslation, ht']; simp, trivial⟩
  cases r
  · have he := sameModuloPatterns_sound hs
    have ht := ht'
    unfold HasBoolType at ht
    rw [typeof_eqFormula] at ht
    have hn := (typeof_eq_inv ht).1
    have hne : n.toEo ≠ .Stuck := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact hn)
    refine Template.provesEq_one (cmdTranslationOk_of_args ⟨hn, trivial⟩) ?_ ht'
    change __eo_prog_refl n.toEo = eqFormula n m
    rw [__eo_prog_refl.eq_2 _ hne, eqFormula, ← he]
    rfl
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (existsElim_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (reordering_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (miniscopeAnd_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (mergePrenex_step hs) ht'
  · have ht'' : HasBoolType (eqFormula m n) := by
      unfold HasBoolType at ht' ⊢
      rw [typeof_eqFormula] at ht' ⊢
      exact Template.typeof_eq_comm ht'
    exact Template.provesEq_one_symm
      (cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, ht'']; simp, trivial⟩)
      (mergePrenex_step hs) ht''
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (unusedVars_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (miniscopeIte_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (miniscopeOr_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (varElimEq_step hs) ht'
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (dtSplit_step hs) ht'

end Telos.QuantRewrite
