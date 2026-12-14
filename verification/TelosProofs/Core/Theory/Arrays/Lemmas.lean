import TelosProofs.Core.Step.Lemma

/-!
# The lemmas of arrays are CPC steps

`StaticProc.arraysRow`, `arraysExt` and `arraysRow1` (`Telos/Core/Theory/Arrays/Lemmas.lean`):
under their side conditions, CPC's rules `arrays_read_over_write`,
`arrays_read_over_write_contra` and `arrays_ext`, from the assumption of the
lemma's premise, and `arrays_read_over_write_1`, prove the lemma's conclusion
as built on the nodes.
-/

namespace Telos

open Eo Smtm SmtEval Node Template

namespace ArraysLemmaProof

open ScopedLemma

theorem select_toEo (a i : Node) :
    (ArraysLemma.select a i).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.select) a.toEo) i.toEo :=
  toEo_spine2 rfl _ _

theorem store_toEo (a i e : Node) :
    (ArraysLemma.store a i e).toEo =
      Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) a.toEo) i.toEo) e.toEo :=
  toEo_spine3 rfl _ _ _

theorem diff_toEo (a b : Node) :
    (ArraysLemma.diff a b).toEo = Term.Apply (Term.Apply (Term.UOp UserOp._at_array_deq_diff) a.toEo) b.toEo := by
  rw [ArraysLemma.diff, skolem_toEo]; rfl

end ArraysLemmaProof

open ScopedLemma ArraysLemmaProof in
theorem arraysRow_provesEq [LogosFacts] {contra : Bool} {a i e j n m : Node}
    (h : (StaticProc.arraysRow contra a i e j).Ok n m) :
    ProvesEq ((StaticProc.arraysRow contra a i e j).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [ArraysLemma.rowOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hH, hC⟩, ha⟩, hi⟩, hj⟩, hS⟩, hcl⟩ := hok
  rw [smtTypeF_eq] at hH hC
  cases contra
  · refine provesEq_scoped (cmdTranslationOk_of_args ⟨?_, trivial⟩) hH hcl ?_ hC
    · show termTy _ ≠ _
      rw [termTy_toEo, ← smtTypeF_eq]; exact hS
    · show __eo_prog_arrays_read_over_write _ (Proof.pf _) = _
      simp only [ArraysLemma.rowHyp, ArraysLemma.rowConc, Bool.false_eq_true, ite_false,
        not_toEo, eq_toEo, select_toEo, store_toEo, nth0]
      rw [__eo_prog_arrays_read_over_write.eq_1, eqSelf (neStuck hi), eqSelf (neStuck hj),
        and_true', requires_true]
  · refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hH hcl ?_ hC
    show __eo_prog_arrays_read_over_write_contra (Proof.pf _) = _
    simp only [ArraysLemma.rowHyp, ArraysLemma.rowConc, ite_true,
      not_toEo, eq_toEo, select_toEo, store_toEo, nth0]
    rw [__eo_prog_arrays_read_over_write_contra.eq_1, eqSelf (neStuck ha), eqSelf (neStuck hj),
      and_true', requires_true]

open ScopedLemma ArraysLemmaProof in
theorem arraysExt_provesEq [LogosFacts] {a b n m : Node}
    (h : (StaticProc.arraysExt a b).Ok n m) :
    ProvesEq ((StaticProc.arraysExt a b).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [ArraysLemma.extOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hH, hC⟩, hcl⟩ := hok
  rw [smtTypeF_eq] at hH hC
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hH hcl ?_ hC
  show __eo_prog_arrays_ext (Proof.pf _) = _
  simp only [ArraysLemma.extHyp, ArraysLemma.extConc, not_toEo, eq_toEo, select_toEo, diff_toEo, nth0]
  rw [__eo_prog_arrays_ext.eq_1]

open ScopedLemma ArraysLemmaProof in
theorem arraysRow1_provesEq [LogosFacts] {a i e n m : Node}
    (h : (StaticProc.arraysRow1 a i e).Ok n m) :
    ProvesEq ((StaticProc.arraysRow1 a i e).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [ArraysLemma.row1Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hC, hi⟩, hS⟩ := hok
  rw [smtTypeF_eq] at hC
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hC
  · show termTy _ ≠ _
    rw [termTy_toEo, ← smtTypeF_eq]; exact hS
  · show __eo_prog_arrays_read_over_write_1 _ = _
    simp only [ArraysLemma.row1, eq_toEo, select_toEo, store_toEo]
    rw [__eo_prog_arrays_read_over_write_1.eq_1, eqSelf (neStuck hi), requires_true]

end Telos
