import TelosProofs.Core.LogosFacts
import Telos.Core.Node.SmtTypeFast

/-! Sequence terminators shared by templates and ACI normalization. -/

open Eo Smtm SmtEval

namespace Telos.AciProof
open Node

theorem eoOfSmt_seq {E : SmtType} (hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E) :
    ∃ X, TypeNode.eoOfSmt (.Seq E) = .Apply (.UOp .Seq) X := by
  unfold TypeNode.eoOfSmt at hrt ⊢
  split at hrt
  · rename_i T hT
    cases E <;> simp [TypeNode.ofSmt] at hT <;> first
      | (subst hT; exact ⟨_, rfl⟩)
      | (obtain ⟨U, _, rfl⟩ := hT; exact ⟨_, rfl⟩)
  · simp [__eo_to_smt_type] at hrt

theorem nil_str_seq {E : SmtType} (hE : E ≠ .Char)
    (hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E) :
    __eo_nil (.UOp .str_concat) (TypeNode.eoOfSmt (.Seq E)) = .UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq E)) := by
  obtain ⟨X, hX⟩ := eoOfSmt_seq hrt
  rw [hX] at hrt ⊢
  have hC : X ≠ .UOp .Char := by
    rintro rfl
    simp [__eo_to_smt_type, __smtx_typeof_guard, native_ite, native_Teq] at hrt
    exact hE hrt.symm
  show __seq_empty (.Apply (.UOp .Seq) X) = _
  unfold __seq_empty
  split
  · rename_i h; cases h
  · rename_i h; simp at h; exact absurd h hC
  · rfl

theorem typedNil_seq {E : SmtType} (hE : E ≠ .Char) :
    typedNilOfType .str_concat (.Seq E) = .UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq E)) := by
  cases E <;> first | rfl | exact absurd rfl hE

theorem typeof_seq [LogosFacts] {t : Term} {E : SmtType} (h : termTy t = .Seq E)
    (hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E) :
    __eo_typeof t = TypeNode.eoOfSmt (.Seq E) := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  exact LogosFacts.eo_typeof_of_smt _ _ hne (by rw [hrt]; exact LogosFacts.seq_type_wf _ _ hne h)
    (by rw [hrt]; exact h)

theorem typeof_str [LogosFacts] {t : Term} (h : termTy t = .Seq .Char) :
    __eo_typeof t = .Apply (.UOp .Seq) (.UOp .Char) := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  have hT : __eo_to_smt_type (.Apply (.UOp .Seq) (.UOp .Char)) = .Seq .Char := rfl
  exact LogosFacts.eo_typeof_of_smt _ _ hne (by rw [hT]; exact LogosFacts.seq_type_wf _ _ hne h)
    (by rw [hT]; exact h)

theorem concatNil [LogosFacts] {a : Term} {E : SmtType}
    (ha : termTy a = .Seq E) (hs : simpleTy (.Seq E) = true) :
    __eo_nil (.UOp .str_concat) (__eo_typeof a) = typedNilOfType .str_concat (.Seq E) ∧
    typedNilOfType .str_concat (.Seq E) ≠ .Stuck := by
  by_cases he : E = .Char
  · subst E
    rw [typeof_str ha]
    exact ⟨rfl, by decide⟩
  · have ht := eoOfSmt_simple hs
    rw [typeof_seq ha ht, nil_str_seq he ht, typedNil_seq he]
    exact ⟨rfl, by simp⟩

end Telos.AciProof
