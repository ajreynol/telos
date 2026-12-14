import TelosProofs.Core.Theory.Strings.Ext

/-! The empty word in `string_length_pos` and the disjunction of
`string_code_inj` agree with the solver's nodes. -/

namespace Telos.StringsLemma

open Eo Smtm Node Template ScopedLemma StringsExtProof

private theorem emptyWord [LogosFacts] {s e : Node} (h : emptyOk s e = true) :
    s.smtType ≠ .None ∧ __seq_empty (__eo_typeof s.toEo) = e.toEo ∧ e.toEo ≠ .Stuck := by
  unfold emptyOk at h
  rw [smtTypeF_eq] at h
  split at h
  · rename_i hs
    rw [AciProof.typeof_str (by rw [termTy_toEo]; exact hs), Node.toEo, Const.toEo]
    exact ⟨by rw [hs]; simp, rfl, by simp⟩
  · rename_i E T hs
    have hn : s.smtType ≠ .None := by rw [hs]; simp
    have ht := of_decide_eq_true h
    rw [smtTypeF_eq, ← termTy_toEo, Node.toEo, Const.toEo, termTy_seq_empty] at ht
    have he := AciProof.seqEmpty_inv ht
    have hty : __eo_typeof s.toEo = (TypeNode.sequence T).toEo :=
      LogosFacts.eo_typeof_of_smt _ _ hn (by rw [he]; exact LogosFacts.seq_type_wf _ _ hn hs)
        (by rw [he]; exact hs)
    have hT : T.toEo ≠ .UOp .Char := by cases T <;> simp [TypeNode.toEo]
    rw [hty, Node.toEo, Const.toEo, TypeNode.toEo]
    refine ⟨hn, ?_, by simp⟩
    unfold __seq_empty
    split <;> simp_all
  · contradiction

private theorem gtEo (a b : Node) :
    (mkNode .GT #[a, b]).toEo = .Apply (.Apply (.UOp .gt) a.toEo) b.toEo := toEo_spine2 rfl _ _

theorem lengthPos_provesEq [LogosFacts] {s e n m : Node} (h : (StaticProc.stringLengthPos s e).Ok n m) :
    ProvesEq ((StaticProc.stringLengthPos s e).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok, ht⟩ := h
  obtain ⟨hs, he, hne⟩ := emptyWord hok
  rw [smtTypeF_eq] at ht
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨hs, trivial⟩) ?_ ht
  show __eo_prog_string_length_pos _ = _
  rw [__eo_prog_string_length_pos.eq_2 _ (neStuck (by rw [smtTypeF_eq]; exact hs)), he]
  simp only [lengthPos, orNode, or2_toEo, and2_toEo, eq_toEo, gtEo, len_toEo, const_int_toEo,
    mkApp, ne_eq, reduceCtorEq, hne, not_false_eq_true]

private theorem codeEo (s : Node) : (code s).toEo = .Apply (.UOp .str_to_code) s.toEo :=
  toEo_spine1 rfl _

theorem codeInj_provesEq [LogosFacts] {s t n m : Node} (h : (StaticProc.stringCodeInj s t).Ok n m) :
    ProvesEq ((StaticProc.stringCodeInj s t).cmds n m) n m := by
  obtain ⟨rfl, rfl, hs, ht, hm⟩ := h
  rw [smtTypeF_eq] at hm
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨?_, ?_, trivial⟩) ?_ hm
  · change s.smtType ≠ .None
    rwa [← smtTypeF_eq]
  · change t.smtType ≠ .None
    rwa [← smtTypeF_eq]
  · show __eo_prog_string_code_inj _ _ = _
    rw [__eo_prog_string_code_inj.eq_3 _ _ (neStuck hs) (neStuck ht)]
    simp only [codeInj, or3_toEo, not_toEo, eq_toEo, codeEo, const_int_toEo]

end Telos.StringsLemma
