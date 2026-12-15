import TelosProofs.Core.Theory.Datatypes.ConsEq
import TelosProofs.Core.Theory.Datatypes.Clash
import TelosProofs.Core.Theory.Datatypes.Updater
import TelosProofs.Core.Theory.Datatypes.Cycle

/-! Logos accepts the native datatype rewrites. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

private theorem condDeq_provesEq [LogosFacts] {t a b n m : Node}
    (hs : shapeOk (.condDeq t a b) n m = true) (ht : HasBoolType (eqFormula n m)) :
    ProvesEq (cmds (.condDeq t a b) n m) n m := by
  simp only [shapeOk, Bool.and_eq_true_iff, beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨rfl, rfl⟩, htne⟩, hclash⟩, hty⟩ := hs
  have htn : t.smtTypeF ≠ .None := fun he => by simp [he] at htne
  let x := eqNode a b
  let prem := eqFormula x mkFalse
  let arg := CArgList.cons t.toEo (.cons a.toEo (.cons b.toEo .nil))
  have hpre : HasBoolType prem := by
    change HasBoolType (eqFormula (eqNode a b) mkFalse)
    rw [← Template.toEo_eq]
    exact (smtTypeF_eq _).symm.trans hty
  have hxa : HasBoolType (eqFormula a b) := by
    have heq : x.smtType = mkFalse.smtType := by
      unfold HasBoolType prem at hpre
      rw [typeof_eqFormula] at hpre
      exact (typeof_eq_eq_bool_iff _ _).mp hpre |>.2
    rw [← Template.toEo_eq]
    change x.smtType = .Bool
    have hf : mkFalse.toEo = .Boolean false := by
      change (Node.const (.boolean false)).toEo = _
      rw [Node.toEo, Const.toEo]
    exact heq.trans (by change termTy mkFalse.toEo = _; rw [hf]; rfl)
  have ha : a.WellTyped := by
    rw [HasBoolType, typeof_eqFormula] at hxa
    exact (typeof_eq_eq_bool_iff _ _).mp hxa |>.1
  have hb : b.WellTyped := by
    rw [HasBoolType, typeof_eqFormula] at hxa
    obtain ⟨hn, he⟩ := (typeof_eq_eq_bool_iff _ _).mp hxa
    show b.smtType ≠ .None
    exact he ▸ hn
  have harg : cArgListTranslationOk arg :=
    ⟨show t.smtType ≠ .None by rwa [← smtTypeF_eq], ha, hb, trivial⟩
  have harg₀ : cArgListTranslationOk (.cons prem .nil) := ⟨by rw [eoHasSmtTranslation, hpre]; simp, trivial⟩
  have hstep₀ : __eo_cmd_step_proven .nil .dt_cons_eq_clash (.cons prem .nil) .nil = prem :=
    consClash_step (show consClashOk x mkFalse = true by simp [consClashOk, x, eqNode, mkNode, hclash])
  let st : CState := .cons (.proven prem) .nil
  have lhsEo : (condDeqLhs t a b).toEo = eoApp2 .eq (eqFormula t a) (eqFormula t b) := by
    simp [condDeqLhs, Template.toEo_eq, eqFormula]
  have notEo (p : Node) : (notNode p).toEo = eoApp1 .not p.toEo :=
    Template.toEo_spine1 rfl p
  have rhsEo : (condDeqRhs t a b).toEo =
      eoRightAssocNil .and (.Boolean true) [eoApp1 .not (eqFormula t a), eoApp1 .not (eqFormula t b)] := by
    rw [condDeqRhs, andNode, mkNode, toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, notEo, Template.toEo_eq]
  have hstep : __eo_cmd_step_proven st .eq_cond_deq arg (.cons 0 .nil) =
      eqFormula (condDeqLhs t a b) (condDeqRhs t a b) := by
    change __eo_prog_eq_cond_deq t.toEo a.toEo b.toEo (.pf prem) = _
    have ht' := Template.toEo_ne_stuck htn
    have ha' := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact ha)
    have hb' := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact hb)
    have hp : prem = .Apply (.Apply (.UOp .eq) (.Apply (.Apply (.UOp .eq) a.toEo) b.toEo))
        (.Boolean false) := by
      simp only [prem, x, eqFormula, Template.toEo_eq, mkFalse, Node.toEo, Const.toEo, eoApp2]
    rw [hp]
    rw [__eo_prog_eq_cond_deq.eq_4 _ _ _ _ _ ht' ha' hb', eo_eq_self ha', eo_eq_self hb']
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true, eqFormula, lhsEo, rhsEo]
    rfl
  have hr : runFromEmpty (cmds (.condDeq t a b) (condDeqLhs t a b) (condDeqRhs t a b)) =
      .cons (.proven (eqFormula (condDeqLhs t a b) (condDeqRhs t a b))) st := by
    change __eo_invoke_cmd_list CState.nil _ = _
    rw [cmds, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep₀, __eo_push_proven, Template.is_bool_type_of (Template.eqFormula_ne_stuck _ _) hpre, __eo_push_proven_check]
    change __eo_invoke_cmd_list st _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, Template.is_bool_type_of (Template.eqFormula_ne_stuck _ _) ht, __eo_push_proven_check]
  refine ⟨.cons _ _ (cmdTranslationOk_of_args harg₀) (.cons _ _ (cmdTranslationOk_of_args harg) .nil), ?_, ?_⟩
  · rw [hr]; rfl
  · rw [hr]; rfl

theorem provesEq [LogosFacts] {r : Rule} {n m : Node} (h : Ok r n m) : ProvesEq (cmds r n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact (smtTypeF_eq _).symm.trans (beq_iff_eq.mp ht)
  have harg : cArgListTranslationOk (.cons (eqFormula n m) .nil) :=
    ⟨by rw [eoHasSmtTranslation, hb]; simp, trivial⟩
  have hn : n.WellTyped := by
    rw [HasBoolType, typeof_eqFormula] at hb
    exact (typeof_eq_eq_bool_iff _ _).mp hb |>.1
  have hm : m.toEo ≠ .Stuck := by
    rw [HasBoolType, typeof_eqFormula] at hb
    obtain ⟨ht, he⟩ := (typeof_eq_eq_bool_iff _ _).mp hb
    exact Template.toEo_ne_stuck (by rw [smtTypeF_eq, ← he]; exact ht)
  cases r
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (consEq_step hs hm) hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (consClash_step hs) hb
  · exact condDeq_provesEq hs hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (collapseSelector_step hs hm) hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (collapseTester_step hs hm) hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (collapseUpdater_step hs hn hm) hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (updaterElim_step hs hm) hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (tupleInst_step hs) hb
  · exact Template.provesEq_one (cmdTranslationOk_of_args harg) (cycle_step hs) hb

end Telos.DtRewrite
