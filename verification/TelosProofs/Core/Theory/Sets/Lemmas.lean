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
  simp only [chooseMemberOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
  obtain ⟨⟨ha, hc⟩, ht⟩ := hok
  rw [smtTypeF_eq] at ht hc
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨hc, trivial⟩) ?_ ht
  show __eo_prog_sets_choose_member _ = _
  rw [chooseMember, orNode, or2_toEo, eq_toEo, member_toEo, choose_toEo,
    __eo_prog_sets_choose_member.eq_1, DtRewrite.typeOf ha]
  simp only [Node.toEo, Const.toEo, TypeNode.toEo, __eo_mk_uop1, __eo_mk_apply]

theorem ext_provesEq [LogosFacts] {a b n m : Node}
    (h : (StaticProc.setsExt a b).Ok n m) :
    ProvesEq ((StaticProc.setsExt a b).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [extOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hh, hf⟩, hc⟩ := hok
  rw [smtTypeF_eq] at hh hf
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hh hc ?_ hf
  show __eo_prog_sets_ext (Proof.pf _) = _
  simp only [extHyp, extConc, not_toEo, eq_toEo, member_toEo, nth0, skolem_toEo]
  rw [__eo_prog_sets_ext.eq_1]
  rfl

end Telos.SetsLemma
