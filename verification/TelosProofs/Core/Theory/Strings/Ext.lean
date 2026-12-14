import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Booleans.AciNorm

/-!
# String extensionality is a CPC step

`StaticProc.stringExt` (`Telos/Core/Theory/Strings/Ext.lean`): under its side
conditions, CPC's rule `string_ext`, from the assumption `(not (= s t))`, proves
the lemma's conclusion as built on the nodes. The element access is chosen by
the Eunoia type of `s` (`__str_mk_ext_deq`): `str.substr` for strings,
`seq.nth` for other sequences.
-/

namespace Telos

open Eo Smtm SmtEval Node Template

namespace StringsExtProof

open ScopedLemma

theorem len_toEo (s : Node) :
    (StringsExt.len s).toEo = Term.Apply (Term.UOp UserOp.str_len) s.toEo :=
  toEo_spine1 rfl _

theorem diff_toEo (s t : Node) :
    (StringsExt.diff s t).toEo =
      Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_deq_diff) s.toEo) t.toEo := by
  rw [StringsExt.diff, skolem_toEo]; rfl

theorem or2_toEo (a b : Node) : (mkNode .OR #[a, b]).toEo =
    .Apply (.Apply (.UOp .or) a.toEo) (.Apply (.Apply (.UOp .or) b.toEo) (.Boolean false)) := by
  rw [mkNode, Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, eoRightAssocNil, eoApp2]

theorem and3_toEo (a b c : Node) : (mkNode .AND #[a, b, c]).toEo =
    .Apply (.Apply (.UOp .and) a.toEo)
      (.Apply (.Apply (.UOp .and) b.toEo) (.Apply (.Apply (.UOp .and) c.toEo) (.Boolean true))) := by
  rw [mkNode, Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, eoRightAssocNil, eoApp2]

theorem leq_toEo (a b : Node) :
    (mkNode .LEQ #[a, b]).toEo = .Apply (.Apply (.UOp .leq) a.toEo) b.toEo := toEo_spine2 rfl _ _

theorem lt_toEo (a b : Node) :
    (mkNode .LT #[a, b]).toEo = .Apply (.Apply (.UOp .lt) a.toEo) b.toEo := toEo_spine2 rfl _ _

theorem at_toEo_str (x k : Node) : (StringsExt.at_ true x k).toEo =
    .Apply (.Apply (.Apply (.UOp .str_substr) x.toEo) k.toEo) (.Numeral 1) := by
  show (Node.app (.kind .STRING_SUBSTR) #[x, k, .const (.integer 1)]).toEo = _
  rw [toEo_spine3 rfl, const_int_toEo]

theorem at_toEo_seq (x k : Node) : (StringsExt.at_ false x k).toEo =
    .Apply (.Apply (.UOp .seq_nth) x.toEo) k.toEo := by
  exact toEo_spine2 rfl _ _

/-- The element disequality of `__str_mk_ext_deq`, by the type of `s`. -/
theorem mkExtDeq [LogosFacts] {str : Bool} {s t : Node} (ht : t.toEo ≠ .Stuck)
    (hE : StringsExt.elemOk str s.smtType = true) :
    __str_mk_ext_deq s.toEo t.toEo (StringsExt.diff s t).toEo (__eo_typeof s.toEo) =
      (notNode (eqNode (StringsExt.at_ str s (StringsExt.diff s t))
        (StringsExt.at_ str t (StringsExt.diff s t)))).toEo := by
  have hk : (StringsExt.diff s t).toEo ≠ .Stuck := by rw [diff_toEo]; simp
  unfold StringsExt.elemOk at hE
  split at hE
  · rename_i hT
    subst hE
    have hs : s.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hT]; simp)
    rw [AciProof.typeof_str (by rw [termTy_toEo]; exact hT), not_toEo, eq_toEo, at_toEo_str, at_toEo_str]
    exact __str_mk_ext_deq.eq_4 _ _ _ hs ht hk
  · rename_i E hC hT
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hE
    obtain ⟨rfl, hsimp⟩ := hE
    have hs : s.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hT]; simp)
    have hrt := eoOfSmt_simple hsimp
    rw [AciProof.typeof_seq (by rw [termTy_toEo]; exact hT) hrt, not_toEo, eq_toEo, at_toEo_seq,
      at_toEo_seq]
    obtain ⟨X, hX⟩ := AciProof.eoOfSmt_seq hrt
    rw [hX] at hrt ⊢
    have hXC : X ≠ .UOp .Char := by
      rintro rfl
      simp [__eo_to_smt_type, __smtx_typeof_guard, native_ite, native_Teq] at hrt
      exact hC hrt.symm
    exact __str_mk_ext_deq.eq_5 _ _ _ _ hXC hs ht hk
  · exact absurd hE (by simp)

end StringsExtProof

open ScopedLemma StringsExtProof in
theorem stringExt_provesEq [LogosFacts] {str : Bool} {s t n m : Node}
    (h : (StaticProc.stringExt str s t).Ok n m) :
    ProvesEq ((StaticProc.stringExt str s t).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [StringsExt.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hH, hC⟩, ht⟩, hE⟩, hcl⟩ := hok
  rw [smtTypeF_eq] at hH hC hE
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hH hcl ?_ hC
  show __eo_prog_string_ext (Proof.pf _) = _
  simp only [StringsExt.hyp, not_toEo, eq_toEo, nth0]
  rw [__eo_prog_string_ext.eq_1]
  rw [← diff_toEo, ← len_toEo, mkExtDeq (neStuck ht) hE]
  simp only [StringsExt.conc, or2_toEo, and3_toEo, not_toEo, eq_toEo, leq_toEo, lt_toEo, const_int_toEo]
  simp only [mkApp, ne_eq, reduceCtorEq, not_false_eq_true]
  simp only [len_toEo]

end Telos
