import TelosProofs.Core.Theory.Strings.ConcatEq

/-!
# `str-len-concat-rec` steps are CPC steps

`lenConcat_provesEq`: under `LenConcat.Ok`, Logos's checker accepts
`str_len_concat_rec` with the tail ending in the empty sequence of its type.
-/

open Eo Smtm SmtEval

set_option linter.internalConstructors false

namespace Telos

namespace LenConcat

open Node Template

theorem mk_apply {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) : __eo_mk_apply a b = .Apply a b := by
  unfold __eo_mk_apply
  split <;> simp_all

theorem requires_true (a : Term) : __eo_requires (.Boolean true) (.Boolean true) a = a := by
  simp [__eo_requires, native_ite, native_teq, native_not]

theorem seqListOp (E : SmtType) : AciProof.ListOp .str_concat (typedNilOfType .str_concat (.Seq E)) := by
  by_cases h : E = .Char
  · subst E
    exact ⟨rfl, fun _ _ _ => rfl, by simp [typedNilOfType], by simp [typedNilOfType]⟩
  · rw [AciProof.typedNil_seq h]
    exact ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

theorem tail_ne (cs : List Node) {E : SmtType} : tail cs (.Seq E) ≠ .Stuck :=
  AciProof.chain_ne (seqListOp E) _

theorem tail_type_of_nil {E : SmtType} {xs : List Node}
    (hn : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E)
    (ht : ∀ x ∈ xs, x.smtType = .Seq E) : termTy (tail xs (.Seq E)) = .Seq E := by
  induction xs with
  | nil => exact hn
  | cons x xs ih =>
    change termTy (eoApp2 .str_concat x.toEo (tail xs (.Seq E))) = _
    rw [eoApp2, termTy_str_concat, termTy_toEo, ht x (by simp), ih (fun y hy => ht y (by simp [hy]))]
    simp [__smtx_typeof_seq_op_2, native_ite, native_Teq]

theorem tail_type {E : SmtType} {xs : List Node}
    (hs : simpleTy (.Seq E) = true) (hw : __smtx_type_wf (.Seq E) = true)
    (ht : ∀ x ∈ xs, x.smtType = .Seq E) : termTy (tail xs (.Seq E)) = .Seq E := by
  refine tail_type_of_nil ?_ ht
  by_cases h : E = .Char
  · subst E
    exact termTy_string []
  · rw [AciProof.typedNil_seq h, termTy_seq_empty, eoOfSmt_simple hs]
    simp [seqEmptyTy, __smtx_typeof_guard_wf, hw, native_ite]

theorem toEo_concat {a b : Node} {cs : List Node} {E : SmtType} (ha : a.smtType = .Seq E) :
    (Node.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩).toEo = tail (a :: b :: cs) (.Seq E) := by
  rw [Node.toEo_app]
  show eoRightAssocNil .str_concat (typedNil .str_concat a.toEo) _ = _
  rw [typedNil_eq, termTy_toEo, ha]
  rfl

theorem toEo_concat_list {xs : List Node} {E : SmtType} (hlen : 2 ≤ xs.length)
    (ht : ∀ x ∈ xs, x.smtType = .Seq E) :
    (mkNode .STRING_CONCAT xs.toArray).toEo = tail xs (.Seq E) := by
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · simp at hlen
  · simp at hlen
  · exact toEo_concat (ht x (by simp))

theorem append_tail (E : SmtType) (xs ys : List Node) :
    __eo_list_concat (.UOp .str_concat) (tail xs (.Seq E)) (tail ys (.Seq E)) =
      tail (xs ++ ys) (.Seq E) := by
  let h := seqListOp E
  unfold tail
  change __eo_list_concat (.UOp .str_concat) (AciProof.chain _ _ _) (AciProof.chain _ _ _) = _
  rw [__eo_list_concat, AciProof.get_nil h, AciProof.get_nil h, AciProof.eo_eq h.ne h.ne, decide_eq_true rfl,
    AciProof.requires_true, AciProof.concat_rec h, List.map_append]
  rfl

theorem toEo_len (a : Node) : (lenNode a).toEo = .Apply (.UOp .str_len) a.toEo := toEo_spine1 rfl a

theorem ty_len {a : Node} {E : SmtType} (h : a.smtType = .Seq E) : (lenNode a).smtType = .Int := by
  show termTy (lenNode a).toEo = _
  rw [toEo_len, termTy_str_len, termTy_toEo, h]; rfl

theorem ty_concat {a b : Node} {cs : List Node} {E : SmtType}
    (hs : simpleTy (.Seq E) = true) (hw : __smtx_type_wf (.Seq E) = true)
    (h : ∀ c ∈ a :: b :: cs, c.smtType = .Seq E) :
    (Node.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩).smtType = .Seq E := by
  show termTy (Node.toEo _) = _
  rw [toEo_concat (h a (by simp)), tail_type hs hw h]

theorem ty_concatOf {b : Node} {cs : List Node} {E : SmtType}
    (hs : simpleTy (.Seq E) = true) (hw : __smtx_type_wf (.Seq E) = true)
    (h : ∀ c ∈ b :: cs, c.smtType = .Seq E) : (concatOf b cs).smtType = .Seq E := by
  unfold concatOf
  cases cs with
  | nil => exact h b (by simp)
  | cons c cs => exact ty_concat hs hw h

/-- A sum of two integers. -/
theorem toEo_add {a b : Node} (ha : a.smtType = .Int) :
    (Node.app (.kind .ADD) #[a, b]).toEo = .Apply (.Apply (.UOp .plus) a.toEo)
      (.Apply (.Apply (.UOp .plus) b.toEo) (.Numeral 0)) := by
  rw [Node.toEo_app]
  show eoRightAssocNil .plus (typedNil .plus a.toEo) _ = _
  rw [typedNil_eq, termTy_toEo, ha]
  rfl

theorem singleton {b : Node} {cs : List Node} {E : SmtType} (hb : b.smtType = .Seq E) :
    __eo_list_singleton_elim (.UOp .str_concat) (eoApp2 .str_concat b.toEo (tail cs (.Seq E))) =
      (concatOf b cs).toEo := by
  have h := seqListOp E
  rw [__eo_list_singleton_elim, show eoApp2 .str_concat b.toEo (tail cs (.Seq E)) =
    tail (b :: cs) (.Seq E) from rfl]
  change __eo_requires (__eo_is_list _ (AciProof.chain _ _ _)) _ _ = _
  rw [AciProof.is_list h, requires_true]
  cases cs with
  | nil =>
    change __eo_ite (__eo_is_list_nil _ (typedNilOfType .str_concat (.Seq E))) _ _ = _
    rw [h.isNil, AciProof.eo_ite_true]
    rfl
  | cons c cs =>
    change __eo_ite (__eo_is_list_nil _ (eoApp2 .str_concat c.toEo (tail cs (.Seq E)))) _ _ = _
    rw [eoApp2, h.notNil, AciProof.eo_ite_false,
      show concatOf b (c :: cs) = Node.app (.kind .STRING_CONCAT) ⟨b :: c :: cs⟩ from rfl,
      toEo_concat hb]
    rfl

private theorem checked_concat {a b : Node} {cs : List Node} (h : check a b cs = true) :
    ∃ E N, a.smtType = .Seq E ∧ simpleTy (.Seq E) = true ∧
      ConcatEq.nilOf (.Seq E) = some N ∧ N.smtType = .Seq E ∧
        ∀ c ∈ b :: cs, c.smtType = .Seq E := by
  unfold check at h
  split at h
  · rename_i T N ht
    obtain ⟨ha, he⟩ := ConcatEq.typedEmpty_sound ht
    obtain ⟨⟨E, hE⟩, hs, hn, hN⟩ := ConcatEq.emptyOf_sound he
    have hall := Node.allCheckedAs_sound h
    simp only [Node.smtTypeF_eq, hE] at ha hs hn hN hall
    exact ⟨E, N, ha, hs, hn, hN, hall⟩
  · contradiction

theorem check_sound {a b : Node} {cs : List Node} (h : check a b cs = true) :
    ∃ E, a.smtType = .Seq E ∧ simpleTy (.Seq E) = true ∧
      ∀ c ∈ b :: cs, c.smtType = .Seq E := by
  obtain ⟨E, _, ha, hs, _, _, hall⟩ := checked_concat h
  exact ⟨E, ha, hs, hall⟩

theorem checkTyped_sound {a z : Node} {cs : List Node} (h : LenConcat.check a z cs = true) :
    ∃ E N, a.smtType = .Seq E ∧ ConcatEq.nilOf (.Seq E) = some N ∧ N.smtType = .Seq E ∧
      z.smtType = .Seq E ∧ ∀ x ∈ cs, x.smtType = .Seq E := by
  obtain ⟨E, N, ha, _, hn, hN, hall⟩ := checked_concat h
  exact ⟨E, N, ha, hn, hN, List.forall_mem_cons.mp hall⟩

end LenConcat

open LenConcat Node Template

/-- **A `str-len-concat-rec` step on matching sequences is a CPC step.** -/
theorem lenConcat_provesEq [LogosFacts] {a b : Node} {cs : List Node} {n m : Node} (h : LenConcat.Ok a b cs n m) :
    ProvesEq (LenConcat.cmds a b cs) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  obtain ⟨E, N, ha, hn, hN, hb, hcs⟩ := LenConcat.checkTyped_sound hok
  let T := SmtType.Seq E
  have hnil : termTy (typedNilOfType .str_concat T) = T := by
    rw [← (ConcatEq.nilFacts hn hN).toEo, termTy_toEo, hN]
  have htail : ∀ x ∈ b :: cs, x.smtType = .Seq E := List.forall_mem_cons.mpr ⟨hb, hcs⟩
  have ht : ∀ x ∈ a :: b :: cs, x.smtType = .Seq E := List.forall_mem_cons.mpr ⟨ha, htail⟩
  have haS := toEo_ne_stuck (a := a) (by rw [smtTypeF_eq, ha]; simp)
  have hbS := toEo_ne_stuck (a := b) (by rw [smtTypeF_eq, hb]; simp)
  have hc : (concatOf b cs).smtType = T := by
    cases cs with
    | nil => exact hb
    | cons c cs =>
      change termTy (Node.app (.kind .STRING_CONCAT) ⟨b :: c :: cs⟩).toEo = T
      rw [toEo_concat hb]
      exact tail_type_of_nil hnil htail
  have hcS := toEo_ne_stuck (a := concatOf b cs) (by rw [smtTypeF_eq, hc]; simp)
  have hsum : (rhs a b cs).toEo = .Apply (.Apply (.UOp .plus) (.Apply (.UOp .str_len) a.toEo))
      (.Apply (.Apply (.UOp .plus) (.Apply (.UOp .str_len) (concatOf b cs).toEo)) (.Numeral 0)) := by
    rw [rhs, toEo_add (ty_len ha), toEo_len, toEo_len]
  have hlhs : (lhs a b cs).toEo = .Apply (.UOp .str_len) (.Apply (.Apply (.UOp .str_concat) a.toEo)
      (.Apply (.Apply (.UOp .str_concat) b.toEo) (tail cs T))) := by
    rw [lhs, toEo_len, toEo_concat ha]; rfl
  have hlT : (lhs a b cs).smtType = .Int := by
    apply ty_len (E := E)
    rw [← termTy_toEo, toEo_concat ha]
    exact tail_type_of_nil hnil ht
  have hrT : (rhs a b cs).smtType = .Int := by
    show termTy (rhs a b cs).toEo = _
    rw [hsum]
    rw [termTy_plus, termTy_plus, termTy_str_len, termTy_str_len, termTy_toEo, termTy_toEo, ha, hc]
    rw [show termTy (.Numeral 0) = .Int from (by unfold Node.termTy; rw [show __eo_to_smt (Term.Numeral 0) = SmtTerm.Numeral 0 from rfl, __smtx_typeof.eq_def])]
    rfl
  have hty : __smtx_typeof (__eo_to_smt (eqFormula (lhs a b cs) (rhs a b cs))) = SmtType.Bool := by
    rw [typeof_eqFormula, hlT, hrT]; rfl
  have tr : ∀ t : Term, termTy t = T → eoHasSmtTranslation t := fun t ht => by
    show termTy t ≠ .None
    rw [ht]; simp [T]
  unfold LenConcat.cmds
  rw [smtTypeF_eq, ha]
  refine provesEq_one (Telos.cmdTranslationOk_of_args ⟨tr _ ha, tr _ hb, tr _ (tail_type_of_nil hnil hcs), trivial⟩) ?_ hty
  show __eo_prog_str_len_concat_rec a.toEo b.toEo (tail cs T) = _
  have hT := tail_ne cs (E := E)
  have hrw : __eo_prog_str_len_concat_rec a.toEo b.toEo (tail cs T) =
      __eo_mk_apply (.Apply (.UOp .eq) (.Apply (.UOp .str_len) (.Apply (.Apply (.UOp .str_concat) a.toEo)
        (.Apply (.Apply (.UOp .str_concat) b.toEo) (tail cs T)))))
      (__eo_mk_apply (.Apply (.UOp .plus) (.Apply (.UOp .str_len) a.toEo))
        (__eo_mk_apply (__eo_mk_apply (.UOp .plus) (__eo_mk_apply (.UOp .str_len)
          (__eo_list_singleton_elim (.UOp .str_concat) (eoApp2 .str_concat b.toEo (tail cs T)))))
          (.Numeral 0))) := by
    rw [__eo_prog_str_len_concat_rec] <;> first | assumption | rfl
  rw [hrw, singleton hb, mk_apply (a := .UOp .str_len) (by simp) hcS, eqFormula, hlhs, hsum]
  rfl

end Telos
