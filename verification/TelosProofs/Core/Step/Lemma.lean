import TelosProofs.Core.Template
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Quantifiers.FreeVars
import Telos.Core.Step.Static

/-!
# Lemmas as rewrites of `true`

A static step that rewrites `true` to a lemma `L` stands for the CPC commands
that prove `L`, then `true_intro` and `symm` (`StaticProc.lemmaCmds`,
`StaticProc.scopedCmds`). `provesEq_lemma`: a step that proves `L` from the
empty state. `provesEq_scoped`: a step that proves `F` from the assumption `h`,
closed by `scope`, so that `L` is `(=> h F)`; `assume-push` asks that `h` be a
closed formula (`QuantFreeVars.closed_sound`).
-/

namespace Telos

open Eo Smtm SmtEval Node Template

/-- `true_intro`, then `symm`, from the state that has proved `L` alone. -/
theorem lemmaTail [LogosFacts] {L : Node} (hty : L.smtType = SmtType.Bool) :
    __eo_invoke_cmd_list (CState.cons (CStateObj.proven L.toEo) CState.nil)
        (.cons (.step .true_intro .nil (.cons 0 .nil)) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)) =
      CState.cons (CStateObj.proven (eqFormula mkTrue L))
        (CState.cons (CStateObj.proven (eqFormula L mkTrue))
          (CState.cons (CStateObj.proven L.toEo) CState.nil)) := by
  have htyt : mkTrue.smtType = SmtType.Bool := smtType_bool true
  have hT0 : mkTrue.toEo = Term.Boolean true := by
    rw [mkTrue, Node.toEo]; rfl
  have hty2 : __smtx_typeof (__eo_to_smt (eqFormula L mkTrue)) = SmtType.Bool := by
    rw [typeof_eqFormula, hty, htyt]; rfl
  have hty3 : __smtx_typeof (__eo_to_smt (eqFormula mkTrue L)) = SmtType.Bool := by
    rw [typeof_eqFormula, hty, htyt]; rfl
  rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
  rw [show __eo_cmd_step_proven (CState.cons (CStateObj.proven L.toEo) CState.nil) CRule.true_intro .nil
      (.cons 0 .nil) = eqFormula L mkTrue by rw [eqFormula, eoApp2, hT0]; rfl]
  rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck L mkTrue) hty2, __eo_push_proven_check]
  rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
  rw [show __eo_cmd_step_proven (CState.cons (CStateObj.proven (eqFormula L mkTrue))
      (CState.cons (CStateObj.proven L.toEo) CState.nil)) CRule.symm .nil
      (.cons 0 .nil) = eqFormula mkTrue L by rw [eqFormula, eqFormula, eoApp2, eoApp2, hT0]; rfl]
  rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck mkTrue L) hty3, __eo_push_proven_check]

/-- A step that proves the formula `L` from the empty state, then `true_intro` and
`symm`: `L` as a rewrite of `true`. -/
theorem provesEq_lemma [LogosFacts] {r : CRule} {args : CArgList} {L : Node}
    (hT : cmdTranslationOk (.step r args .nil))
    (hstep : __eo_cmd_step_proven CState.nil r args .nil = L.toEo)
    (hty : L.smtType = SmtType.Bool) :
    ProvesEq (StaticProc.lemmaCmds (.step r args .nil)) mkTrue L := by
  have hL : L.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hty]; simp)
  have hty1 : __smtx_typeof (__eo_to_smt L.toEo) = SmtType.Bool := hty
  have hrun : runFromEmpty (StaticProc.lemmaCmds (.step r args .nil)) =
      CState.cons (CStateObj.proven (eqFormula mkTrue L))
        (CState.cons (CStateObj.proven (eqFormula L mkTrue))
          (CState.cons (CStateObj.proven L.toEo) CState.nil)) := by
    show __eo_invoke_cmd_list CState.nil (.cons (.step r args .nil) _) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of hL hty1, __eo_push_proven_check]
    exact lemmaTail hty
  refine ⟨CmdListTranslationOk.cons _ _ hT (CmdListTranslationOk.cons _ _ rfl
    (CmdListTranslationOk.cons _ _ rfl CmdListTranslationOk.nil)), ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl

/-- **A lemma proved under an assumption is a CPC step**: assume `h`, a step
that proves `F` from it, `scope`, then `true_intro` and `symm`: `(=> h F)` as a
rewrite of `true`. -/
theorem provesEq_scoped [LogosFacts] {h F : Node} {r : CRule} {args : CArgList}
    (hT : cmdTranslationOk (.step r args (.cons 0 .nil)))
    (hh : h.smtType = SmtType.Bool) (hc : QuantFreeVars.closed h = true)
    (hstep : __eo_cmd_step_proven (CState.cons (CStateObj.assume_push h.toEo) CState.nil) r args
      (.cons 0 .nil) = F.toEo)
    (hF : F.smtType = SmtType.Bool) :
    ProvesEq (StaticProc.scopedCmds h r args) mkTrue (mkNode .IMPLIES #[h, F]) := by
  have hLe : (mkNode .IMPLIES #[h, F]).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.imp) h.toEo) F.toEo :=
    toEo_spine2 rfl _ _
  have hty : (mkNode .IMPLIES #[h, F]).smtType = SmtType.Bool := by
    show termTy _ = _
    rw [hLe, termTy_imp, termTy_toEo, termTy_toEo, hh, hF]; rfl
  have hhs : h.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hh]; simp)
  have hFs : F.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hF]; simp)
  have hh1 : __smtx_typeof (__eo_to_smt h.toEo) = SmtType.Bool := hh
  have hF1 : __smtx_typeof (__eo_to_smt F.toEo) = SmtType.Bool := hF
  have hrun : runFromEmpty (StaticProc.scopedCmds h r args) =
      CState.cons (CStateObj.proven (eqFormula mkTrue (mkNode .IMPLIES #[h, F])))
        (CState.cons (CStateObj.proven (eqFormula (mkNode .IMPLIES #[h, F]) mkTrue))
          (CState.cons (CStateObj.proven (mkNode .IMPLIES #[h, F]).toEo) CState.nil)) := by
    show __eo_invoke_cmd_list CState.nil (.cons (.assume_push h.toEo) _) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [is_bool_type_of hhs hh1, QuantFreeVars.closed_sound hc]
    rw [show __eo_and (Term.Boolean true) (Term.Boolean true) = Term.Boolean true from rfl,
      __eo_push_assume_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of hFs hF1, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [__eo_invoke_cmd_step_pop, __eo_invoke_cmd_step_pop]
    rotate_left
    · intro _ h; cases h
    rw [show __eo_cmd_step_pop_proven (CState.cons (CStateObj.proven F.toEo)
        (CState.cons (CStateObj.assume_push h.toEo) CState.nil)) CRule.scope .nil h.toEo (.cons 0 .nil) =
        (mkNode .IMPLIES #[h, F]).toEo by
      rw [hLe, __eo_cmd_step_pop_proven, __eo_prog_scope] <;> first | rfl | simp [hhs]]
    rw [__eo_push_proven, is_bool_type_of (by rw [hLe]; simp) hty, __eo_push_proven_check]
    exact lemmaTail hty
  have hTh : cmdTranslationOk (.assume_push h.toEo) := by
    show __eo_translatable_smt_type (termTy h.toEo) = true
    rw [termTy_toEo, hh]; rfl
  refine ⟨CmdListTranslationOk.cons _ _ hTh (CmdListTranslationOk.cons _ _ hT
    (CmdListTranslationOk.cons _ _ rfl (CmdListTranslationOk.cons _ _ rfl
      (CmdListTranslationOk.cons _ _ rfl CmdListTranslationOk.nil)))), ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl

/-- Assume `h₁` and `h₂`, the step `r` with the arguments `args` from both,
`scope` twice, then `true_intro` and `symm`: the lemma `(=> h₁ (=> h₂ F))` of
the step, as a rewrite of `true` (the commands of a two-premise static step,
such as `StaticProc.concatUnify`). -/
def StaticProc.scoped2Cmds (h₁ h₂ : Node) (r : CRule) (args : CArgList) : CCmdList :=
  .cons (.assume_push h₁.toEo) <| .cons (.assume_push h₂.toEo) <|
  .cons (.step r args (.cons 1 (.cons 0 .nil))) <|
  .cons (.step_pop .scope .nil (.cons 0 .nil)) <|
  .cons (.step_pop .scope .nil (.cons 0 .nil)) <|
  .cons (.step .true_intro .nil (.cons 0 .nil)) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)

/-- **A lemma proved under two assumptions is a CPC step**: assume `h₁` and
`h₂`, a step that proves `F` from both, `scope` twice, then `true_intro` and
`symm`: `(=> h₁ (=> h₂ F))` as a rewrite of `true`. -/
theorem provesEq_scoped2 [LogosFacts] {h₁ h₂ F : Node} {r : CRule} {args : CArgList}
    (hT : cmdTranslationOk (.step r args (.cons 1 (.cons 0 .nil))))
    (hh₁ : h₁.smtType = SmtType.Bool) (hc₁ : QuantFreeVars.closed h₁ = true)
    (hh₂ : h₂.smtType = SmtType.Bool) (hc₂ : QuantFreeVars.closed h₂ = true)
    (hstep : __eo_cmd_step_proven (CState.cons (CStateObj.assume_push h₂.toEo)
      (CState.cons (CStateObj.assume_push h₁.toEo) CState.nil)) r args (.cons 1 (.cons 0 .nil)) = F.toEo)
    (hF : F.smtType = SmtType.Bool) :
    ProvesEq (StaticProc.scoped2Cmds h₁ h₂ r args) mkTrue
      (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]]) := by
  have hGe : (mkNode .IMPLIES #[h₂, F]).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.imp) h₂.toEo) F.toEo :=
    toEo_spine2 rfl _ _
  have hLe : (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]]).toEo =
      Term.Apply (Term.Apply (Term.UOp UserOp.imp) h₁.toEo) (mkNode .IMPLIES #[h₂, F]).toEo :=
    toEo_spine2 rfl _ _
  have htyG : (mkNode .IMPLIES #[h₂, F]).smtType = SmtType.Bool := by
    show termTy _ = _
    rw [hGe, termTy_imp, termTy_toEo, termTy_toEo, hh₂, hF]; rfl
  have hty : (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]]).smtType = SmtType.Bool := by
    show termTy _ = _
    rw [hLe, termTy_imp, termTy_toEo, termTy_toEo, hh₁, htyG]; rfl
  have hhs₁ : h₁.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hh₁]; simp)
  have hhs₂ : h₂.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hh₂]; simp)
  have hFs : F.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hF]; simp)
  have hh₁' : __smtx_typeof (__eo_to_smt h₁.toEo) = SmtType.Bool := hh₁
  have hh₂' : __smtx_typeof (__eo_to_smt h₂.toEo) = SmtType.Bool := hh₂
  have hF1 : __smtx_typeof (__eo_to_smt F.toEo) = SmtType.Bool := hF
  have hG1 : __smtx_typeof (__eo_to_smt (mkNode .IMPLIES #[h₂, F]).toEo) = SmtType.Bool := htyG
  have hrun : runFromEmpty (StaticProc.scoped2Cmds h₁ h₂ r args) =
      CState.cons (CStateObj.proven (eqFormula mkTrue (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]])))
        (CState.cons (CStateObj.proven (eqFormula (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]]) mkTrue))
          (CState.cons (CStateObj.proven (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]]).toEo)
            CState.nil)) := by
    show __eo_invoke_cmd_list CState.nil (.cons (.assume_push h₁.toEo) _) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [is_bool_type_of hhs₁ hh₁', QuantFreeVars.closed_sound hc₁]
    rw [show __eo_and (Term.Boolean true) (Term.Boolean true) = Term.Boolean true from rfl,
      __eo_push_assume_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [is_bool_type_of hhs₂ hh₂', QuantFreeVars.closed_sound hc₂]
    rw [show __eo_and (Term.Boolean true) (Term.Boolean true) = Term.Boolean true from rfl,
      __eo_push_assume_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of hFs hF1, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [__eo_invoke_cmd_step_pop, __eo_invoke_cmd_step_pop]
    rotate_left
    · intro _ h; cases h
    rw [show __eo_cmd_step_pop_proven (CState.cons (CStateObj.proven F.toEo)
        (CState.cons (CStateObj.assume_push h₂.toEo) (CState.cons (CStateObj.assume_push h₁.toEo) CState.nil)))
        CRule.scope .nil h₂.toEo (.cons 0 .nil) = (mkNode .IMPLIES #[h₂, F]).toEo by
      rw [hGe, __eo_cmd_step_pop_proven, __eo_prog_scope] <;> first | rfl | simp [hhs₂]]
    rw [__eo_push_proven, is_bool_type_of (by rw [hGe]; simp) hG1, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [__eo_invoke_cmd_step_pop, __eo_invoke_cmd_step_pop]
    rotate_left
    · intro _ h; cases h
    rw [show __eo_cmd_step_pop_proven (CState.cons (CStateObj.proven (mkNode .IMPLIES #[h₂, F]).toEo)
        (CState.cons (CStateObj.assume_push h₁.toEo) CState.nil))
        CRule.scope .nil h₁.toEo (.cons 0 .nil) = (mkNode .IMPLIES #[h₁, mkNode .IMPLIES #[h₂, F]]).toEo by
      rw [hLe, __eo_cmd_step_pop_proven, __eo_prog_scope] <;> first | rfl | simp [hhs₁]]
    rw [__eo_push_proven, is_bool_type_of (by rw [hLe]; simp) hty, __eo_push_proven_check]
    exact lemmaTail hty
  have hTh₁ : cmdTranslationOk (.assume_push h₁.toEo) := by
    show __eo_translatable_smt_type (termTy h₁.toEo) = true
    rw [termTy_toEo, hh₁]; rfl
  have hTh₂ : cmdTranslationOk (.assume_push h₂.toEo) := by
    show __eo_translatable_smt_type (termTy h₂.toEo) = true
    rw [termTy_toEo, hh₂]; rfl
  refine ⟨CmdListTranslationOk.cons _ _ hTh₁ (CmdListTranslationOk.cons _ _ hTh₂
    (CmdListTranslationOk.cons _ _ hT (CmdListTranslationOk.cons _ _ rfl
      (CmdListTranslationOk.cons _ _ rfl (CmdListTranslationOk.cons _ _ rfl
        (CmdListTranslationOk.cons _ _ rfl CmdListTranslationOk.nil)))))), ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl

/-! ## Translations and Logos's operators, for the lemmas' proofs -/

namespace ScopedLemma

theorem toEo_spine3 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 3))
    (a b c : Node) :
    (Node.app (.kind k) #[a, b, c]).toEo = Term.Apply (Term.Apply (Term.Apply (Term.UOp op) a.toEo) b.toEo) c.toEo := by
  rw [Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

theorem eq_toEo (a b : Node) :
    (eqNode a b).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.eq) a.toEo) b.toEo :=
  toEo_spine2 rfl _ _

theorem or2_toEo (a b : Node) : (mkNode .OR #[a, b]).toEo =
    .Apply (.Apply (.UOp .or) a.toEo) (.Apply (.Apply (.UOp .or) b.toEo) (.Boolean false)) :=
  AciProof.toEo_chain_const rfl (by simp)

theorem or3_toEo (a b c : Node) : (mkNode .OR #[a, b, c]).toEo =
    .Apply (.Apply (.UOp .or) a.toEo) (.Apply (.Apply (.UOp .or) b.toEo)
      (.Apply (.Apply (.UOp .or) c.toEo) (.Boolean false))) :=
  AciProof.toEo_chain_const rfl (by simp)

theorem and2_toEo (a b : Node) : (andNode a b).toEo =
    .Apply (.Apply (.UOp .and) a.toEo) (.Apply (.Apply (.UOp .and) b.toEo) (.Boolean true)) :=
  AciProof.toEo_chain_const rfl (by simp)

theorem not_toEo (a : Node) : (notNode a).toEo = Term.Apply (Term.UOp UserOp.not) a.toEo :=
  toEo_spine1 rfl _

theorem neStuck {a : Node} (h : a.smtTypeF ≠ .None) : a.toEo ≠ .Stuck := toEo_ne_stuck h

theorem requires_true (x : Term) : __eo_requires (Term.Boolean true) (Term.Boolean true) x = x := by
  simp [__eo_requires, native_ite, native_teq, native_not]

theorem eqSelf {t : Term} (h : t ≠ .Stuck) : __eo_eq t t = .Boolean true := by
  unfold __eo_eq; split <;> simp_all [native_teq]

theorem nth0 (F : Term) :
    __eo_state_proven_nth (CState.cons (CStateObj.assume_push F) CState.nil) 0 = F := rfl

theorem and_true' : __eo_and (Term.Boolean true) (Term.Boolean true) = Term.Boolean true := rfl

theorem mkApp {f x : Term} (hf : f ≠ .Stuck) (hx : x ≠ .Stuck) : __eo_mk_apply f x = .Apply f x := by
  cases f <;> cases x <;> simp_all [__eo_mk_apply]

theorem const_int_toEo (k : Int) : (Node.const (.integer k)).toEo = Term.Numeral k := by
  simp only [Node.toEo, Const.toEo]

end ScopedLemma

end Telos
