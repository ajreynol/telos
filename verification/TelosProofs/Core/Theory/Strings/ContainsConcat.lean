import Telos.Core.Theory.Strings.ContainsConcat
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Quantifiers.BinderList
import TelosProofs.Core.Congruence

/-! Containment certificates from a premise about one component. -/

open Eo Smtm SmtEval

namespace Telos.ContainsConcat

open Node Template AciProof QuantBinderProof

private theorem check_sound {c : ContainsConcat} (h : c.check = true) :
    ∃ E, c.piece.smtType = .Seq E ∧ simpleTy (.Seq E) = true ∧
      2 ≤ c.parts.length ∧ ∀ n ∈ c.other :: c.parts, n.smtType = .Seq E := by
  unfold check at h
  split at h
  next E he =>
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, hl⟩, ht⟩ := h
    rw [smtTypeF_eq] at he
    refine ⟨E, he, hs, hl, fun n hn => ?_⟩
    by_cases hn' : n = c.piece
    · rwa [hn']
    · have hm : n ∈ c.other :: c.before ++ c.after := by
        simpa [parts, hn', List.mem_append, or_assoc] using hn
      simpa only [smtTypeF_eq] using ht n hm
  next => cases h

theorem seqListOp (E : SmtType) : ListOp .str_concat (typedNilOfType .str_concat (.Seq E)) := by
  by_cases h : E = .Char
  · subst E
    exact ⟨rfl, fun _ _ _ => rfl, by simp [typedNilOfType], by simp [typedNilOfType]⟩
  · rw [typedNil_seq h]
    exact ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

private theorem tail_type {E : SmtType} {xs : List Node}
    (hs : simpleTy (.Seq E) = true) (hw : __smtx_type_wf (.Seq E) = true)
    (ht : ∀ x ∈ xs, x.smtType = .Seq E) : termTy (LenConcat.tail xs (.Seq E)) = .Seq E := by
  induction xs with
  | nil =>
    change termTy (typedNilOfType .str_concat (.Seq E)) = _
    by_cases h : E = .Char
    · subst E
      exact termTy_string []
    · rw [typedNil_seq h, termTy_seq_empty, eoOfSmt_simple hs]
      simp [seqEmptyTy, __smtx_typeof_guard_wf, hw, native_ite]
  | cons x xs ih =>
    change termTy (eoApp2 .str_concat x.toEo (LenConcat.tail xs (.Seq E))) = _
    rw [eoApp2, termTy_str_concat, termTy_toEo, ht x (by simp), ih (fun y hy => ht y (by simp [hy]))]
    simp [__smtx_typeof_seq_op_2, native_ite, native_Teq]

private theorem concat_toEo (c : ContainsConcat) {E : SmtType} (hlen : 2 ≤ c.parts.length)
    (ht : ∀ x ∈ c.parts, x.smtType = .Seq E) :
    c.concat.toEo = LenConcat.tail c.parts (.Seq E) := by
  rcases hxs : c.parts with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · rw [hxs] at hlen
    simp at hlen
  · rw [hxs] at hlen
    simp at hlen
  · have hx := ht x (by simp [hxs])
    unfold concat mkNode
    rw [hxs, Node.toEo_app]
    change eoRightAssocNil .str_concat (typedNil .str_concat x.toEo) _ = _
    rw [typedNil_eq, termTy_toEo, hx]
    rfl

private theorem append_tail (E : SmtType) (xs ys : List Node) :
    __eo_list_concat (.UOp .str_concat) (LenConcat.tail xs (.Seq E)) (LenConcat.tail ys (.Seq E)) =
      LenConcat.tail (xs ++ ys) (.Seq E) := by
  let h := seqListOp E
  unfold LenConcat.tail
  change __eo_list_concat (.UOp .str_concat) (chain _ _ _) (chain _ _ _) = _
  rw [__eo_list_concat, get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl,
    requires_true, concat_rec h, List.map_append]
  rfl

private theorem contains_toEo (x y : Node) :
    (StrOverlap.contains x y).toEo = eoApp2 .str_contains x.toEo y.toEo := toEo_spine2 rfl _ _

private theorem bool_toEo (b : Bool) : (Node.const (.boolean b)).toEo = .Boolean b := by
  rw [Node.toEo]; rfl

private theorem contains_type {x y : Node} {E : SmtType}
    (hx : x.smtType = .Seq E) (hy : y.smtType = .Seq E) : (StrOverlap.contains x y).smtType = .Bool := by
  show termTy _ = _
  rw [contains_toEo, eoApp2, termTy_str_contains, termTy_toEo, termTy_toEo, hx, hy]
  simp [__smtx_typeof_seq_op_2_ret, native_ite, native_Teq]

theorem premise_wellTyped {c : ContainsConcat} (hc : c.check = true) : c.premise.WellTyped := by
  obtain ⟨E, hz, _, _, ht⟩ := check_sound hc
  have hy := ht c.other (by simp)
  change (c.contains c.piece).smtType ≠ .None
  unfold ContainsConcat.contains
  split
  · rw [contains_type hy hz]; simp
  · rw [contains_type hz hy]; simp

theorem equiv [LogosFacts] {c : ContainsConcat} (hc : c.check = true) (hp : c.premise.Equiv c.rhs) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨E, hz, hs, hl, ht⟩ := check_sound hc
  let T := SmtType.Seq E
  have hy := ht c.other (by simp)
  have hw := LogosFacts.seq_type_wf c.piece.toSmt E (show c.piece.smtType ≠ .None by rw [hz]; simp) hz
  have hparts : ∀ n ∈ c.parts, n.smtType = T := fun n hn => ht n (List.mem_cons_of_mem _ hn)
  have hpre : termTy (LenConcat.tail c.before T) = T :=
    tail_type hs hw (fun n hn => hparts n (List.mem_append_left _ hn))
  have hpost : termTy (LenConcat.tail c.after T) = T :=
    tail_type hs hw (fun n hn => hparts n (List.mem_append_right _ (List.mem_cons_of_mem _ hn)))
  have hcat := concat_toEo c hl hparts
  have hcatTy : c.concat.smtType = T := by
    show termTy _ = _
    rw [hcat]
    exact tail_type hs hw hparts
  have tr (t : Term) (h : termTy t = T) : eoHasSmtTranslation t := by
    show termTy t ≠ .None
    rw [h]; simp [T]
  have ne (t : Term) (h : termTy t = T) : t ≠ .Stuck := by
    intro he
    subst t
    exact tr _ h rfl
  have tz : termTy c.piece.toEo = T := by rwa [termTy_toEo]
  have ty : termTy c.other.toEo = T := by rwa [termTy_toEo]
  have hzN := ne _ tz
  have hyN := ne _ ty
  have hcN : c.concat.toEo ≠ .Stuck := ne _ hcatTy
  have happ : __eo_list_concat (.UOp .str_concat) (LenConcat.tail c.before T)
      (eoApp2 .str_concat c.piece.toEo (LenConcat.tail c.after T)) = c.concat.toEo := by
    rw [hcat]
    exact append_tail E c.before (c.piece :: c.after)
  let args : CArgList := argListT [LenConcat.tail c.before T, c.piece.toEo, c.other.toEo, LenConcat.tail c.after T]
  let ps := [eqFormula c.premise c.rhs]
  have hpv : ∀ p ∈ ps, Valid p := by
    intro p hm
    have he : p = eqFormula c.premise c.rhs := List.mem_singleton.mp hm
    rw [he]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hty : c.lhs.smtType = .Bool := by
    unfold lhs ContainsConcat.contains
    split
    · exact contains_type hy hcatTy
    · exact contains_type hcatTy hy
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [HasBoolType, typeof_eqFormula, hty]
    have hb : c.rhs.smtType = .Bool := by
      show termTy c.rhs.toEo = _
      rw [rhs, bool_toEo, termTy_boolean]
    rw [hb]; rfl
  suffices ∃ r, cmdTranslationOk (.step r args (idxList 1)) ∧
      __eo_cmd_step_proven (provenState ps) r args (idxList 1) = eqFormula c.lhs c.rhs by
    obtain ⟨r, htr, hstep⟩ := this
    have hv := LogosFacts.step_sound _ _ _ _ hpv htr (by rw [hstep]; exact hbool)
    rw [hstep] at hv
    exact (Node.equiv_iff_termEquiv _ _).mpr hv
  cases cb : c.contra with
  | false =>
    refine ⟨.str_contains_concat_find,
      cmdTranslationOk_of_args ⟨tr _ hpre, tr _ tz, tr _ ty, tr _ hpost, trivial⟩, ?_⟩
    show __eo_prog_str_contains_concat_find _ _ _ _ (Proof.pf (eqFormula c.premise c.rhs)) = _
    simp only [eqFormula, premise, lhs, ContainsConcat.contains, cb, Bool.false_eq_true,
      ↓reduceIte, contains_toEo, rhs, bool_toEo]
    change __eo_prog_str_contains_concat_find _ _ _ _
      (Proof.pf (eoApp2 .eq (eoApp2 .str_contains c.piece.toEo c.other.toEo) (.Boolean true))) =
      eoApp2 .eq (eoApp2 .str_contains c.concat.toEo c.other.toEo) (.Boolean true)
    rw [eoApp2, eoApp2, __eo_prog_str_contains_concat_find.eq_5 _ _ _ _ _ _
      (ne _ hpre) hzN hyN (ne _ hpost), eo_eq_self hzN, eo_eq_self hyN]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true]
    change __eo_mk_apply (__eo_mk_apply (.UOp .eq)
      (__eo_mk_apply (__eo_mk_apply (.UOp .str_contains)
        (__eo_list_concat (.UOp .str_concat) _ (eoApp2 .str_concat _ _))) _)) _ = _
    rw [happ, mk_apply (by simp) hcN, mk_apply (by simp) hyN,
      mk_apply (a := .UOp .eq) (by simp) (by simp), mk_apply (by simp) (by simp)]
    rfl
  | true =>
    refine ⟨.str_contains_concat_find_contra,
      cmdTranslationOk_of_args ⟨tr _ hpre, tr _ tz, tr _ ty, tr _ hpost, trivial⟩, ?_⟩
    show __eo_prog_str_contains_concat_find_contra _ _ _ _ (Proof.pf (eqFormula c.premise c.rhs)) = _
    simp only [eqFormula, premise, lhs, ContainsConcat.contains, cb, ↓reduceIte, contains_toEo, rhs, bool_toEo]
    change __eo_prog_str_contains_concat_find_contra _ _ _ _
      (Proof.pf (eoApp2 .eq (eoApp2 .str_contains c.other.toEo c.piece.toEo) (.Boolean false))) =
      eoApp2 .eq (eoApp2 .str_contains c.other.toEo c.concat.toEo) (.Boolean false)
    rw [eoApp2, eoApp2, __eo_prog_str_contains_concat_find_contra.eq_5 _ _ _ _ _ _
      (ne _ hpre) hzN hyN (ne _ hpost), eo_eq_self hyN, eo_eq_self hzN]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true]
    change __eo_mk_apply (__eo_mk_apply (.UOp .eq)
      (__eo_mk_apply (.Apply (.UOp .str_contains) _)
        (__eo_list_concat (.UOp .str_concat) _ (eoApp2 .str_concat _ _)))) _ = _
    rw [happ, mk_apply (by simp) hcN, mk_apply (a := .UOp .eq) (by simp) (by simp),
      mk_apply (by simp) (by simp)]
    rfl

end Telos.ContainsConcat
