import Telos.Core.Theory.Strings.SubstrConcatTail
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Congruence

/-! A substring may skip the first component once its start is past that component. -/

open Eo Smtm SmtEval

namespace Telos.SubstrConcatTail

open Node Template LenConcat AciProof

private theorem types {c : SubstrConcatTail} (h : c.check = true) :
    (LenConcat.check c.first c.second c.rest = true ∧ c.start.smtType = .Int) ∧ c.count.smtType = .Int := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨⟨h.1.1, checkedType_sound h.1.2⟩, checkedType_sound h.2⟩

private theorem premise_toEo (c : SubstrConcatTail) :
    c.premise.toEo = eoApp2 .geq c.start.toEo (lenNode c.first).toEo :=
  toEo_spine2 rfl _ _

private theorem premise_type (c : SubstrConcatTail) {E : SmtType}
    (ha : c.first.smtType = .Seq E) (hn : c.start.smtType = .Int) : c.premise.smtType = .Bool := by
  show termTy c.premise.toEo = _
  rw [premise_toEo, eoApp2, termTy_geq, termTy_toEo, termTy_toEo, hn, ty_len ha]
  rfl

theorem premise_wellTyped {c : SubstrConcatTail} (h : c.check = true) : c.premise.WellTyped := by
  obtain ⟨⟨hs, hn⟩, _⟩ := types h
  obtain ⟨_, ha, _, _⟩ := LenConcat.check_sound hs
  change c.premise.smtType ≠ .None
  rw [premise_type c ha hn]; simp

private theorem offset_toEo (c : SubstrConcatTail) :
    c.offset.toEo = eoApp2 .neg c.start.toEo (lenNode c.first).toEo :=
  toEo_spine2 rfl _ _

private theorem mkTrue_toEo : mkTrue.toEo = .Boolean true := by
  rw [mkTrue, Node.toEo]
  rfl

private theorem substr_toEo (s n m : Node) :
    (mkNode .STRING_SUBSTR #[s, n, m]).toEo =
      .Apply (.Apply (.Apply (.UOp .str_substr) s.toEo) n.toEo) m.toEo :=
  ScopedLemma.toEo_spine3 rfl _ _ _

theorem equiv [LogosFacts] {c : SubstrConcatTail} (h : c.check = true) (hp : c.premise.Equiv mkTrue) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨⟨hs, hn'⟩, hm'⟩ := types h
  obtain ⟨E, ha, hs, hall⟩ := LenConcat.check_sound hs
  let T := SmtType.Seq E
  have hwf := LogosFacts.seq_type_wf c.first.toSmt E (show c.first.smtType ≠ .None by rw [ha]; simp) ha
  have hb := hall c.second (by simp)
  have hrest : ∀ x ∈ c.rest, x.smtType = T := fun x hx => hall x (List.mem_cons_of_mem _ hx)
  have hcat := ty_concat hs hwf (fun x hx => (List.mem_cons.mp hx).elim (fun he => he ▸ ha) (hall x))
  have hcatRest := ty_concatOf hs hwf hall
  let tail := LenConcat.tail c.rest T
  have htail := LenConcat.tail_type hs hwf hrest
  have tr (x : Term) {ty : SmtType} (ht : termTy x = ty) (ht' : ty ≠ .None) :
      eoHasSmtTranslation x := fun he => ht' (ht ▸ he)
  have tNe : T ≠ .None := by simp [T]
  have haS := toEo_ne_stuck (a := c.first) (by rw [smtTypeF_eq, ha]; simp)
  have hbS := toEo_ne_stuck (a := c.second) (by rw [smtTypeF_eq, hb]; simp)
  have hnS := toEo_ne_stuck (a := c.start) (by rw [smtTypeF_eq, hn']; simp)
  have hmS := toEo_ne_stuck (a := c.count) (by rw [smtTypeF_eq, hm']; simp)
  have htS : tail ≠ .Stuck := tail_ne _
  have hRestS := toEo_ne_stuck (a := concatOf c.second c.rest) (by rw [smtTypeF_eq, hcatRest]; simp)
  have hOffsetTy : c.offset.smtType = .Int := by
    show termTy c.offset.toEo = _
    rw [offset_toEo, eoApp2, termTy_neg, termTy_toEo, termTy_toEo, hn', ty_len ha]
    rfl
  have hOffsetS := toEo_ne_stuck (a := c.offset) (by rw [smtTypeF_eq, hOffsetTy]; simp)
  have hl : c.lhs.smtType = T := by
    show termTy c.lhs.toEo = _
    rw [lhs, substr_toEo, termTy_str_substr, termTy_toEo, termTy_toEo,
      termTy_toEo, hn', hm']
    change __smtx_typeof_str_substr (Node.app (.kind .STRING_CONCAT)
      ⟨c.first :: c.second :: c.rest⟩).smtType .Int .Int = T
    rw [hcat]
    rfl
  have hr : c.rhs.smtType = T := by
    show termTy c.rhs.toEo = _
    rw [rhs, substr_toEo, termTy_str_substr, termTy_toEo, termTy_toEo,
      termTy_toEo, hcatRest, hOffsetTy, hm']
    rfl
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff, hl, hr]
    exact ⟨tNe, rfl⟩
  let args := argListT [c.first.toEo, c.second.toEo, tail, c.start.toEo, c.count.toEo]
  let ps := [eqFormula c.premise mkTrue]
  have htrans : cmdTranslationOk (.step .str_substr_concat2 args (idxList 1)) :=
    cmdTranslationOk_of_args ⟨tr _ ha tNe, tr _ hb tNe, tr _ htail tNe,
      tr _ hn' (by simp), tr _ hm' (by simp), trivial⟩
  have hstep : __eo_cmd_step_proven (provenState ps) .str_substr_concat2 args (idxList 1) =
      eqFormula c.lhs c.rhs := by
    show __eo_prog_str_substr_concat2 _ _ _ _ _ (Proof.pf (eqFormula c.premise mkTrue)) = _
    rw [eqFormula, premise_toEo, toEo_len, mkTrue_toEo, eoApp2, eoApp2,
      __eo_prog_str_substr_concat2.eq_6 _ _ _ _ _ _ _ haS hbS htS hnS hmS,
      eo_eq hnS hnS, eo_eq haS haS, decide_eq_true (rfl : c.start.toEo = c.start.toEo),
      decide_eq_true (rfl : c.first.toEo = c.first.toEo)]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [AciProof.requires_true]
    have hsingle :
        __eo_list_singleton_elim (.UOp .str_concat) (eoApp2 .str_concat c.second.toEo tail) =
          (concatOf c.second c.rest).toEo := LenConcat.singleton hb
    change __eo_mk_apply _ (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (.UOp .str_substr)
      (__eo_list_singleton_elim _ (eoApp2 .str_concat c.second.toEo tail)))
      (eoApp2 .neg c.start.toEo (.Apply (.UOp .str_len) c.first.toEo))) _) = _
    rw [← toEo_len, ← offset_toEo]
    rw [hsingle, AciProof.mk_apply (by simp) hRestS, AciProof.mk_apply (by simp) hOffsetS,
      AciProof.mk_apply (by simp) hmS, AciProof.mk_apply (by simp) (by simp)]
    rw [eqFormula, lhs, rhs, substr_toEo, substr_toEo,
      show (mkNode .STRING_CONCAT ⟨c.first :: c.second :: c.rest⟩).toEo =
        LenConcat.tail (c.first :: c.second :: c.rest) T from LenConcat.toEo_concat ha]
    rfl
  have hvalid : ∀ p ∈ ps, Valid p := by
    intro p hm
    rw [List.mem_singleton.mp hm]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htrans (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

end Telos.SubstrConcatTail
