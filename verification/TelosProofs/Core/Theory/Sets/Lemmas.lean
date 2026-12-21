import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Datatypes.Shape

/-! CPC proofs of the node certificates for set choice and extensionality. -/

namespace Telos.SetsLemma

open Eo Smtm SmtEval Node Template ScopedLemma

private theorem member_toEo (x a : Node) :
    (member x a).toEo = .Apply (.Apply (.UOp .set_member) x.toEo) a.toEo :=
  toEo_spine2 rfl _ _

private theorem choose_toEo (a : Node) :
    (choose a).toEo = .Apply (.UOp .set_choose) a.toEo :=
  toEo_spine1 rfl _

theorem chooseMember_provesEq [LogosFacts] {a n m : Node} {E : TypeNode}
    (h : (StaticProc.setsChooseMember a E).Ok n m) :
    ProvesEq ((StaticProc.setsChooseMember a E).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [chooseMemberOk, Bool.and_eq_true] at hok
  obtain ⟨⟨ha, hc⟩, ht⟩ := hok
  have ha := typedAs_sound ha
  have hc := checkedType_wellTyped hc
  have ht := checkedBool_sound ht
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨hc, trivial⟩) ?_ ht
  show __eo_prog_sets_choose_member _ = _
  rw [chooseMember, orNode, or2_toEo, eq_toEo, member_toEo, choose_toEo,
    __eo_prog_sets_choose_member.eq_1, DtRewrite.typeOf ha]
  simp only [Node.toEo, Const.toEo, TypeNode.toEo, __eo_mk_uop1, __eo_mk_apply]

theorem ext_provesEq [LogosFacts] {a b n m : Node}
    (h : (StaticProc.setsExt a b).Ok n m) :
    ProvesEq ((StaticProc.setsExt a b).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [extOk, allCheckedBool_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hh, hf⟩, hc⟩ := hok
  have hh := checkedBool_sound hh
  have hf := checkedBool_sound hf
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hh hc ?_ hf
  show __eo_prog_sets_ext (Proof.pf _) = _
  simp only [extHyp, extConc, not_toEo, eq_toEo, member_toEo, nth0, skolem_toEo]
  rw [__eo_prog_sets_ext.eq_1]
  rfl

end Telos.SetsLemma

namespace Telos.EmptySetRule

open Eo Smtm SmtEval Node Template ScopedLemma

private theorem reflThen [LogosFacts] {r : CRule} {args : CArgList} {n m e : Node}
    (he : e.smtTypeF ≠ .None) (hee : termTy (eqFormula e e) = .Bool)
    (hT : cmdTranslationOk (.step r args (.cons 0 .nil)))
    (hstep : __eo_cmd_step_proven (.cons (.proven (eqFormula e e)) .nil) r args (.cons 0 .nil) =
      eqFormula n m)
    (hty : termTy (eqFormula n m) = .Bool) :
    ProvesEq (.cons (.step .refl (.cons e.toEo .nil) .nil)
      (.cons (.step r args (.cons 0 .nil)) .nil)) n m := by
  have hr : __eo_cmd_step_proven .nil .refl (.cons e.toEo .nil) .nil = eqFormula e e :=
    __eo_prog_refl.eq_2 _ (neStuck he)
  have hrun : runFromEmpty (.cons (.step .refl (.cons e.toEo .nil) .nil)
      (.cons (.step r args (.cons 0 .nil)) .nil)) =
      CState.cons (.proven (eqFormula n m)) (.cons (.proven (eqFormula e e)) .nil) := by
    unfold runFromEmpty
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hr, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck e e) hee, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck n m) hty, __eo_push_proven_check]
  rw [smtTypeF_eq] at he
  refine ⟨.cons _ _ (cmdTranslationOk_of_args ⟨he, trivial⟩) (.cons _ _ hT .nil), ?_, ?_⟩ <;>
    rw [hrun] <;> rfl

private theorem empty_toEo (E : TypeNode) :
    (empty E).toEo = .UOp1 .set_empty (.Apply (.UOp .Set) E.toEo) := by
  rw [empty, Node.toEo]; rfl

theorem provesEq [LogosFacts] {r : EmptySetRule} {x n m : Node} {E : TypeNode}
    (h : r.Ok x E n m) : ProvesEq (r.cmds x E) n m := by
  obtain ⟨rfl, rfl, hx, hsort, hee, ht⟩ := h
  have hx := checked_ne_none hx
  have he : (empty E).smtTypeF ≠ .None := by
    rw [smtTypeF_eq]
    exact typedAs_wellTyped hsort
  have hsort := typedAs_sound hsort
  have hxS := neStuck hx
  have hxT : __eo_translatable_term x.toEo = true := by
    rw [smtTypeF_eq] at hx
    exact (eo_translatable_term_eq_true _).2 hx
  have heT : __eo_translatable_term (empty E).toEo = true := by
    rw [smtTypeF_eq] at he
    exact (eo_translatable_term_eq_true _).2 he
  have hsT : __eo_translatable_type (TypeNode.set E).toEo = true := by
    obtain ⟨hS, hw⟩ := varTy_sound hsort
    rw [__eo_translatable_type, hS, hw]
  have hee := checkedBool_sound hee
  have ht := checkedBool_sound ht
  change termTy (eqNode (empty E) (empty E)).toEo = _ at hee
  change termTy (eqNode (r.lhs x E) (r.rhs x E)).toEo = _ at ht
  rw [toEo_eq] at hee ht
  have hs := DtRewrite.sortNotStuck E
  have hf : mkFalse.toEo = .Boolean false := by rw [mkFalse, Node.toEo]; rfl
  have left : native_and (__eo_translatable_term (empty E).toEo)
      (native_and (__eo_translatable_term x.toEo) (__eo_translatable_type (TypeNode.set E).toEo)) =
      true := by rw [heT, hxT, hsT]; rfl
  have right : native_and (__eo_translatable_term x.toEo)
      (native_and (__eo_translatable_term (empty E).toEo) (__eo_translatable_type (TypeNode.set E).toEo)) =
      true := by rw [heT, hxT, hsT]; rfl
  have single : native_and (__eo_translatable_term x.toEo)
      (__eo_translatable_type (TypeNode.set E).toEo) = true := by rw [hxT, hsT]; rfl
  cases r <;> simp only [cmds] <;>
    first | refine reflThen he hee left ?_ ht | refine reflThen he hee right ?_ ht |
      refine provesEq_one single ?_ ht
  all_goals
    unfold __eo_cmd_step_proven
    simp only [show ∀ F : Term, __eo_state_proven_nth (.cons (.proven F) .nil) 0 = F from fun _ => rfl,
      eqFormula, eoApp2, lhs, rhs, mkNode, eq_toEo,
      SetsLemma.member_toEo, hf, empty_toEo, TypeNode.toEo,
      toEo_spine2 (k := .SET_UNION) (op := .set_union) rfl,
      toEo_spine2 (k := .SET_MINUS) (op := .set_minus) rfl,
      toEo_spine2 (k := .SET_INTER) (op := .set_inter) rfl,
      toEo_spine1 (k := .SET_IS_EMPTY) (op := .set_is_empty) rfl,
      toEo_spine1 (k := .SET_SINGLETON) (op := .set_singleton) rfl]
    simp (disch := solve | exact hxS | exact hs | simp) only [
      __eo_prog_sets_union_emp1.eq_3, __eo_prog_sets_union_emp2.eq_3,
      __eo_prog_sets_inter_emp1.eq_3, __eo_prog_sets_inter_emp2.eq_3,
      __eo_prog_sets_minus_emp1.eq_3, __eo_prog_sets_minus_emp2.eq_3,
      __eo_prog_sets_eq_singleton_emp.eq_3, __eo_prog_sets_member_emp.eq_3,
      __eo_prog_sets_is_empty_elim.eq_2, __eo_prog_sets_minus_self.eq_2,
      eqSelf, and_true', requires_true]

end Telos.EmptySetRule
