import TelosProofs.Core.Theory.Strings.Ext

/-! The empty word in `string_length_pos`, the disjunction of
`string_code_inj` and the formulas of `string_eager_reduction` agree with the
solver's nodes. -/

namespace Telos.StringsLemma

open Eo Smtm Node Template ScopedLemma StringsExtProof

theorem emptyOk_eo [LogosFacts] {s e : Node} (h : emptyOk s e = true) :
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
  obtain ⟨hs, he, hne⟩ := emptyOk_eo hok
  rw [smtTypeF_eq] at ht
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨hs, trivial⟩) ?_ ht
  show __eo_prog_string_length_pos _ = _
  rw [__eo_prog_string_length_pos.eq_2 _ (neStuck (by rw [smtTypeF_eq]; exact hs)), he]
  simp only [lengthPos, orNode, or2_toEo, and2_toEo, eq_toEo, gtEo, len_toEo, const_int_toEo,
    mkApp, ne_eq, reduceCtorEq, hne, not_false_eq_true]

/-- **A `string_length_non_empty` step is a CPC step.** -/
theorem nonEmpty_provesEq [LogosFacts] {s t n m : Node}
    (h : (StaticProc.stringLengthNonEmpty s t).Ok n m) :
    ProvesEq ((StaticProc.stringLengthNonEmpty s t).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [nonEmptyOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨ht, hH⟩, hC⟩, hcl⟩ := hok
  rw [smtTypeF_eq] at hH hC
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hH hcl ?_ hC
  show __eo_prog_string_length_non_empty (Proof.pf _) = _
  have he : __str_is_empty t.toEo = .Boolean true := by
    split at ht
    · rw [Node.toEo, Const.toEo]; rfl
    · rw [Node.toEo, Const.toEo, TypeNode.toEo]; rfl
    · cases ht
  simp only [nonEmptyHyp, nonEmpty, not_toEo, eq_toEo, len_toEo, const_int_toEo, nth0]
  rw [__eo_prog_string_length_non_empty.eq_1, he, AciProof.requires_true]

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

private theorem ite_toEo (c a b : Node) : (mkNode .ITE #[c, a, b]).toEo =
    .Apply (.Apply (.Apply (.UOp .ite) c.toEo) a.toEo) b.toEo := toEo_spine3 rfl _ _ _

private theorem geq_toEo (a b : Node) :
    (mkNode .GEQ #[a, b]).toEo = .Apply (.Apply (.UOp .geq) a.toEo) b.toEo := toEo_spine2 rfl _ _

private theorem alphaCard_eo :
    __eo_add (Term.Numeral SmtEval.native_z_max_code_point) (Term.Numeral 1) = Term.Numeral alphaCard := by
  simp [__eo_add, SmtEval.native_zplus, SmtEval.native_z_max_code_point, alphaCard]

theorem purify_toEo (a : Node) :
    (mkPurifySkolem a).toEo = .Apply (.UOp ._at_purify) a.toEo := by
  simp [mkPurifySkolem, Node.toEo, SkolemId.toEo, SkolemId.eoShape, AppShape.toEo, Arity.accepts]

private theorem string_toEo : (Node.const (.string [])).toEo = Term.String [] := by
  simp only [Node.toEo, Const.toEo]

theorem eager_provesEq [LogosFacts] {t n m : Node} (h : (StaticProc.stringEagerReduction t).Ok n m) :
    ProvesEq ((StaticProc.stringEagerReduction t).cmds n m) n m := by
  obtain ⟨rfl, he, ht, hm⟩ := h
  rw [smtTypeF_eq] at hm
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hm
  · change t.smtType ≠ .None
    rwa [← smtTypeF_eq]
  show __eo_prog_string_eager_reduction _ = _
  rw [__eo_prog_string_eager_reduction.eq_2 _ (neStuck ht)]
  unfold eager at he
  split at he <;> (try contradiction) <;> cases he
  · rename_i a
    have hT : (Node.app (.kind .STRING_FROM_CODE) ⟨[a]⟩).toEo = .Apply (.UOp .str_from_code) a.toEo :=
      toEo_spine1 rfl a
    simp only [hT, __mk_str_eager_reduction, alphaCard_eo, ite_toEo, and2_toEo, eq_toEo, leq_toEo, lt_toEo,
      codeEo, purify_toEo, const_int_toEo, string_toEo, mkApp, ne_eq, reduceCtorEq, not_false_eq_true]
  · rename_i a
    have hT : (Node.app (.kind .STRING_TO_CODE) ⟨[a]⟩).toEo = .Apply (.UOp .str_to_code) a.toEo :=
      toEo_spine1 rfl a
    simp only [hT, __mk_str_eager_reduction, alphaCard_eo, ite_toEo, and2_toEo, eq_toEo, geq_toEo, lt_toEo,
      len_toEo, const_int_toEo, mkApp, ne_eq, reduceCtorEq, not_false_eq_true]
  · rename_i x y i
    have hT : (Node.app (.kind .STRING_INDEXOF) ⟨[x, y, i]⟩).toEo =
        .Apply (.Apply (.Apply (.UOp .str_indexof) x.toEo) y.toEo) i.toEo := toEo_spine3 rfl x y i
    simp only [hT, __mk_str_eager_reduction, and2_toEo, orNode, or2_toEo, eq_toEo, geq_toEo, leq_toEo,
      len_toEo, const_int_toEo]
  · rename_i x y i
    have hT : (Node.app (.kind .STRING_INDEXOF_RE) ⟨[x, y, i]⟩).toEo =
        .Apply (.Apply (.Apply (.UOp .str_indexof_re) x.toEo) y.toEo) i.toEo := toEo_spine3 rfl x y i
    simp only [hT, __mk_str_eager_reduction, and2_toEo, orNode, or2_toEo, eq_toEo, geq_toEo, leq_toEo,
      len_toEo, const_int_toEo]
  · rename_i a
    have hT : (Node.app (.kind .STRING_STOI) ⟨[a]⟩).toEo = .Apply (.UOp .str_to_int) a.toEo :=
      toEo_spine1 rfl a
    simp only [hT, __mk_str_eager_reduction, geq_toEo, const_int_toEo]

end Telos.StringsLemma
