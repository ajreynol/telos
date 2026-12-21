import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.SeqMultiset
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! The singleton is a missing element of the empty haystack. -/

open Eo Smtm SmtEval

namespace Telos.SeqMultiset

open Node Template AciProof ArithRedProof QuantBinderProof

private def seqTy (T : Term) : Term := .Apply (.UOp .Seq) T
private def seqEmpty (T : Term) : Term := .UOp1 .seq_empty (seqTy T)
private def seqUnit (e : Term) : Term := eoApp1 .seq_unit e
private def typedNil (T : Term) : Term := .Apply (.UOp ._at__at_TypedList_nil) (seqTy T)

private theorem hasBool {n m : Node} (h : (eqNode n m).checkedBool = true) :
    HasBoolType (eqFormula n m) := by
  rw [← toEo_eq]
  exact checkedBool_sound h

private theorem containsTypes {a b : Term} (h : termTy (eoApp2 .str_contains a b) = .Bool) :
    termTy a ≠ .None ∧ termTy b = termTy a := by
  rw [eoApp2, termTy_str_contains, __smtx_typeof_seq_op_2_ret.eq_def] at h
  split at h
  · rename_i A B hA hB
    by_cases he : A = B
    · simp [hA, hB, he]
    · simp [native_ite, native_Teq, he] at h
  · cases h

private theorem emptyTy {T : SmtType} (h : seqEmptyTy T ≠ .None) :
    seqEmptyTy T = T ∧ __smtx_type_wf T = true := by
  cases T <;> try exact False.elim (h rfl)
  unfold seqEmptyTy __smtx_typeof_guard_wf native_ite at h ⊢
  split at h <;> simp_all

private theorem eoTypes [LogosFacts] {T : Term} {a : Term}
    (h : termTy (eoApp2 .str_contains (seqEmpty T) a) = .Bool) :
    __eo_typeof (seqEmpty T) = seqTy T ∧ __eo_typeof a = seqTy T := by
  obtain ⟨hh, ha⟩ := containsTypes h
  have hy : termTy (seqEmpty T) = seqEmptyTy (__eo_to_smt_type (seqTy T)) := termTy_seq_empty _
  obtain ⟨he, hw⟩ := emptyTy (hy ▸ hh)
  have ht := hy.trans he
  have hb : termTy a ≠ .None := ha ▸ hh
  exact ⟨LogosFacts.eo_typeof_of_smt _ _ hh hw ht,
    LogosFacts.eo_typeof_of_smt _ _ hb hw (ha.trans ht)⟩

private theorem seqNilFacts {T : Term} (ht : __eo_typeof (seqEmpty T) = seqTy T) :
    __eo_is_list (.UOp .str_concat) (__seq_empty (seqTy T)) = .Boolean true ∧
    __str_flatten (__seq_empty (seqTy T)) = __seq_empty (seqTy T) ∧
    __str_is_empty (__seq_empty (seqTy T)) = .Boolean true ∧ __seq_empty (seqTy T) ≠ .Stuck := by
  by_cases hc : T = .UOp .Char
  · subst T; exact ⟨rfl, rfl, rfl, by simp [seqTy, __seq_empty]⟩
  · have he : __seq_empty (seqTy T) = seqEmpty T := by
      unfold seqTy seqEmpty __seq_empty
      split <;> simp_all [seqTy]
    rw [he]
    refine ⟨rfl, ?_, rfl, by simp [seqEmpty]⟩
    rw [__str_flatten.eq_4 _ (by simp [seqEmpty]) (by simp [seqEmpty]), ht, he,
      requires_self (by simp [seqEmpty])]
    all_goals simp [seqEmpty]

private theorem flattenUnit {e T : Term} (ht : __eo_typeof (seqEmpty T) = seqTy T)
    (h : __eo_typeof (seqUnit e) = seqTy T) :
    __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (seqUnit e)) =
      eoApp2 .str_concat (seqUnit e) (__seq_empty (seqTy T)) := by
  obtain ⟨hl, hf, _, hn⟩ := seqNilFacts ht
  rw [__eo_list_singleton_intro, h, show __eo_nil (.UOp .str_concat) (seqTy T) = __seq_empty (seqTy T) from rfl,
    show __eo_is_list (.UOp .str_concat) (seqUnit e) = .Boolean false from rfl,
    eo_ite_false, hl, requires_true, mk_apply (by simp) hn, __str_flatten.eq_3 _ _ (by simp [seqUnit, eoApp1]),
    show __eo_is_str (seqUnit e) = .Boolean false from rfl, eo_ite_false, hf, mk_apply (by simp) hn]
  rfl

private theorem strictUnit {e T : Term} (ht : __eo_typeof (seqEmpty T) = seqTy T)
    (h : __eo_typeof (seqUnit e) = seqTy T) :
    __str_is_multiset_subset_strict (eoApp2 .str_concat (seqUnit e) (__seq_empty (seqTy T)))
      (typedNil T) (typedNil T) = .Boolean true := by
  obtain ⟨_, _, hem, hn⟩ := seqNilFacts ht
  have hErase : __eo_list_erase (.UOp ._at__at_TypedList_cons) (typedNil T) (seqUnit e) = typedNil T := rfl
  rw [eoApp2, __str_is_multiset_subset_strict.eq_4 _ _ _ _ (by simp [typedNil]) (by simp [typedNil]),
    hErase, eo_eq_self (by simp [typedNil]), eo_ite_true,
    __str_is_multiset_subset_strict.eq_5 _ _ _ hn (by
      intro s ss he
      have : __str_is_empty (__seq_empty (seqTy T)) = .Boolean false := he ▸ rfl
      rw [hem] at this
      cases this) (by simp [typedNil]) (by simp), hem, eo_ite_true]
  change __str_is_multiset_subset_strict_done (typedNil T)
    (eoApp2 ._at__at_TypedList_cons (seqUnit e) (typedNil T)) = _
  rw [eoApp2, __str_is_multiset_subset_strict_done.eq_3 _ _ _ (by simp [typedNil]),
    show __str_value_len (seqUnit e) = .Numeral 1 from rfl, h]
  rw [show __are_distinct_terms_list_rec (seqUnit e) (typedNil T) (seqTy T) =
    __eo_requires (__eo_eq (seqTy T) (seqTy T)) (.Boolean true) (.Boolean true) from rfl,
    eo_eq_self (by simp [seqTy]), requires_true]
  rfl

private theorem eval [LogosFacts] {n m : Node} (h : Ok n m) :
    __eo_prog_str_ctn_multiset_subset (eqFormula n m) = eqFormula n m := by
  obtain ⟨hL, hB⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs, hm⟩ := Bool.and_eq_true_iff.mp hL
  obtain rfl := beq_iff_eq.mp hm
  have hb := hasBool hB
  unfold handles at hs
  split at hs
  · rename_i T x
    let a := Node.const (.emptySeq T)
    let b := mkNode .SEQ_UNIT #[x]
    have hp : (mkNode .STRING_CONTAINS #[a, b]).toEo = eoApp2 .str_contains a.toEo b.toEo := toEo_k2 rfl _ _
    have ha : a.toEo = seqEmpty T.toEo := by change (Node.const (.emptySeq T)).toEo = _; rw [toEo]; rfl
    have hu : b.toEo = seqUnit x.toEo := toEo_spine1 rfl _
    have hf : mkFalse.toEo = .Boolean false := by change (Node.const (.boolean false)).toEo = _; rw [toEo]; rfl
    change HasBoolType (eqFormula (mkNode .STRING_CONTAINS #[a, b]) mkFalse) at hb
    rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at hb
    have ht := hb.2
    change termTy (mkNode .STRING_CONTAINS #[a, b]).toEo = termTy mkFalse.toEo at ht
    rw [hp, ha, hu, hf, termTy_boolean] at ht
    obtain ⟨htA, htB⟩ := eoTypes ht
    change __eo_prog_str_ctn_multiset_subset (eqFormula (mkNode .STRING_CONTAINS #[a, b]) mkFalse) =
      eqFormula (mkNode .STRING_CONTAINS #[a, b]) mkFalse
    simp only [eqFormula, hp, ha, hu, hf, eoApp2]
    rw [__eo_prog_str_ctn_multiset_subset.eq_1, flattenUnit htA htB,
      __str_multiset_overapprox.eq_5 _ (by simp [seqEmpty]) (by simp [seqEmpty])
        (by simp [seqEmpty]) (by simp [seqEmpty]), htA,
      show __str_is_empty (seqEmpty T.toEo) = .Boolean true from rfl, eo_ite_true]
    rw [show __eo_mk_apply (.UOp ._at__at_TypedList_nil) (seqTy T.toEo) = typedNil T.toEo from rfl,
      strictUnit htA htB, requires_true]
  · cases hs

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (StrMultiset.cmds n m) n m := by
  have hb := hasBool (Bool.and_eq_true_iff.mp h).2
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval h) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.SeqMultiset
