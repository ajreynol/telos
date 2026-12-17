import Telos.Core.Theory.Strings.IndexofStrip
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Congruence

/-! The four node certificates supply the premises of `str-indexof-strip-sym-len`. -/

open Eo Smtm SmtEval

namespace Telos.IndexofStrip

open Node Template LenConcat AciProof ArithRedProof

private theorem concatNil [LogosFacts] {a : Node} {E : SmtType}
    (ha : a.smtType = .Seq E) (hs : simpleTy (.Seq E) = true) :
    __eo_nil (.UOp .str_concat) (__eo_typeof a.toEo) = typedNilOfType .str_concat (.Seq E) := by
  by_cases he : E = .Char
  · subst E
    rw [typeof_str ha]; rfl
  · have ht := eoOfSmt_simple hs
    rw [typeof_seq ha ht, nil_str_seq he ht, typedNil_seq he]

theorem equiv [LogosFacts] {c : IndexofStrip} (h : c.check = true)
    (he : c.offset.WellTyped → c.offset.Equiv c.difference)
    (hn : c.nonneg.WellTyped → c.nonneg.Equiv mkTrue)
    (hb : c.bound.WellTyped → c.bound.Equiv mkTrue)
    (hp : c.contains.WellTyped → c.contains.Equiv mkTrue) :
    c.lhs.Equiv c.rhs := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq, smtTypeF_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, ht⟩, hz⟩, hm⟩, hn'⟩, hb'⟩, hp'⟩, hty⟩ := h
  obtain ⟨E, ha, hs, hall⟩ := LenConcat.check_sound hc
  have hd := hall c.second (by simp)
  have ht' := ht.trans ha
  have sa := toEo_ne_stuck (a := c.first) (by simp [smtTypeF_eq, ha])
  have sd := toEo_ne_stuck (a := c.second) (by simp [smtTypeF_eq, hd])
  have st := toEo_ne_stuck (a := c.needle) (by simp [smtTypeF_eq, ht'])
  have sz := toEo_ne_stuck (a := c.start) (by simp [smtTypeF_eq, hz])
  have sm := toEo_ne_stuck (a := c.offset) (by simp [smtTypeF_eq, hm])
  let args := argListT [c.first.toEo, c.second.toEo, c.needle.toEo, c.start.toEo, c.offset.toEo]
  let ps := [eqFormula c.offset c.difference, eqFormula c.nonneg mkTrue,
    eqFormula c.bound mkTrue, eqFormula c.contains mkTrue]
  have hvalid : ∀ p ∈ ps, Valid p := by
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact (Node.equiv_iff_termEquiv _ _).mp (he (by simp [WellTyped, hm]))
    · exact (Node.equiv_iff_termEquiv _ _).mp (hn (by simp [WellTyped, hn']))
    · exact (Node.equiv_iff_termEquiv _ _).mp (hb (by simp [WellTyped, hb']))
    · exact (Node.equiv_iff_termEquiv _ _).mp (hp (by simp [WellTyped, hp']))
  have htrans : cmdTranslationOk (.step .str_indexof_strip_sym_len args (idxList 4)) := by
    refine cmdTranslationOk_of_args ?_
    exact ⟨show c.first.WellTyped by simp [WellTyped, ha], show c.second.WellTyped by simp [WellTyped, hd],
      show c.needle.WellTyped by simp [WellTyped, ht'], show c.start.WellTyped by simp [WellTyped, hz],
      show c.offset.WellTyped by simp [WellTyped, hm], trivial⟩
  have hstep : __eo_cmd_step_proven (provenState ps) .str_indexof_strip_sym_len args (idxList 4) =
      eqFormula c.lhs c.rhs := by
    show __eo_prog_str_indexof_strip_sym_len c.first.toEo c.second.toEo c.needle.toEo
      c.start.toEo c.offset.toEo (.pf (eqFormula c.offset c.difference)) (.pf (eqFormula c.nonneg mkTrue))
      (.pf (eqFormula c.bound mkTrue)) (.pf (eqFormula c.contains mkTrue)) = _
    have htrue : mkTrue.toEo = .Boolean true := by rw [mkTrue, Node.toEo]; rfl
    simp only [eqFormula, eoApp2, difference, nonneg, bound, contains, toEo_geq,
      toEo_k2 (k := .SUB) (op := .neg) rfl, toEo_k2 (k := .STRING_CONTAINS) (op := .str_contains) rfl,
      toEo_k3 (k := .STRING_SUBSTR) (op := .str_substr) rfl, toEo_len, toEo_cint, htrue]
    rw [__eo_prog_str_indexof_strip_sym_len.eq_6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sa sd st sz sm]
    simp only [ScopedLemma.eqSelf sa, ScopedLemma.eqSelf sd, ScopedLemma.eqSelf st,
      ScopedLemma.eqSelf sz, ScopedLemma.eqSelf sm]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [AciProof.requires_true, concatNil ha hs]
    have hnil : typedNilOfType .str_concat (.Seq E) ≠ .Stuck := tail_ne (E := E) []
    simp only [__eo_mk_apply]
    simp only [lhs, rhs, toEo_k3 (k := .STRING_INDEXOF) (op := .str_indexof) rfl,
      toEo_typed2 (k := .STRING_CONCAT) (op := .str_concat) rfl,
      toEo_typed2 (k := .ADD) (op := .plus) rfl, typedNil_eq, termTy_toEo, ty_len ha, ha]
    rw [toEo_len]
    rfl
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by rw [← toEo_eq]; exact hty
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htrans (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

end Telos.IndexofStrip
