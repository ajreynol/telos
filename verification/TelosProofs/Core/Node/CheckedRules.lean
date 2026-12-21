import TelosProofs.Core.Node.CheckedDatatype

/-!
# Soundness of application typing

Each group of operators uses the same argument check. It suffices to
evaluate the specification at the signatures accepted by each check.
-/

open Smtm SmtEval

namespace Telos.Node

private def Agrees (check : List TypeNode → Option TypeNode)
    (rule : List SmtType → Option SmtType) : Prop :=
  ∀ ts t, check ts = some t → rule (ts.map TypeNode.asTy) = some t.asTy

private theorem fixed_sound {args : List TypeNode} {res : TypeNode} {rule}
    (ok : rule (args.map TypeNode.asTy) = some res.asTy) : Agrees (fixedArgs args res) rule := by
  intro ts t h
  simp [fixedArgs] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ok

private theorem arith_sound {res : Option TypeNode} {rule}
    (hi : rule [.Int, .Int] = some (res.getD .integer).asTy)
    (hr : rule [.Real, .Real] = some (res.getD .real).asTy) :
    Agrees (checkArith res) rule := by
  intro ts t h
  unfold checkArith at h
  split at h <;> simp at h
  · subst t; exact hi
  · subst t; exact hr

private theorem bvUnary_sound {res : Option TypeNode} {rule}
    (ok : ∀ w : Int, rule [.BitVec w.toNat] = some (res.getD (.bitVector w)).asTy) :
    Agrees (checkBvUnary res) rule := by
  intro ts t h
  unfold checkBvUnary at h
  split at h <;> simp at h
  subst t
  apply ok

private theorem bvBinary_sound {res : Option TypeNode} {rule}
    (ok : ∀ w : Int, rule [.BitVec w.toNat, .BitVec w.toNat] =
      some (res.getD (.bitVector w)).asTy) :
    Agrees (checkBvBinary res) rule := by
  intro ts t h
  unfold checkBvBinary at h
  split at h <;> try contradiction
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  apply ok

private theorem seq_sound {res : TypeNode → TypeNode} {args : TypeNode → List TypeNode}
    {rule}
    (hs : rule (.Seq .Char :: (args .string).map TypeNode.asTy) = some (res .string).asTy)
    (he : ∀ e : TypeNode, rule (.Seq e.asTy :: (args (.sequence e)).map TypeNode.asTy) =
      some (res (.sequence e)).asTy) : Agrees (checkSeqArgs res args) rule := by
  intro ts t h
  unfold checkSeqArgs at h
  split at h <;> try contradiction
  · simp [fixedArgs] at h; obtain ⟨rfl, rfl⟩ := h; exact hs
  · simp [fixedArgs] at h; obtain ⟨rfl, rfl⟩ := h; apply he

private theorem fold_same {xs : List TypeNode} {t : TypeNode} {f : SmtType → SmtType → SmtType}
    (h : ∀ x ∈ xs, x = t) (hf : f t.asTy t.asTy = t.asTy) :
    (xs.map TypeNode.asTy).foldr f t.asTy = t.asTy := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.map_cons, List.foldr_cons, h.1, ih h.2, hf]

private theorem same_sound {a b t r res : TypeNode} {ts : List TypeNode}
    (h : sameArgs t res (a :: b :: ts) = some r) :
    a = t ∧ b = t ∧ (∀ x ∈ ts, x = t) ∧ res = r := by
  simp [sameArgs, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem folded_sound {t : TypeNode} {rule : List SmtType → Option SmtType}
    (f : SmtType → SmtType → SmtType)
    (hf : f t.asTy t.asTy = t.asTy)
    (hr : ∀ xs, rule (t.asTy :: t.asTy :: xs) =
      some ((t.asTy :: t.asTy :: xs).foldr f t.asTy)) :
    Agrees (sameArgs t t) rule := by
  rintro (_ | ⟨_, _ | ⟨_, xs⟩⟩) res h <;> try contradiction
  obtain ⟨rfl, rfl, hxs, rfl⟩ := same_sound h
  rw [List.map_cons, List.map_cons, hr, List.foldr_cons, List.foldr_cons, fold_same hxs hf, hf, hf]

private theorem bv_fold_sound {rule : List SmtType → Option SmtType}
    (hr : ∀ w xs, rule (.BitVec w :: .BitVec w :: xs) =
      some ((.BitVec w :: .BitVec w :: xs).foldr __smtx_typeof_bv_op_2 (.BitVec w))) :
    Agrees (fun
      | (t@(.bitVector _) :: ts) => sameArgs t t (t :: ts)
      | _ => none) rule := by
  intro ts t h
  dsimp only at h
  split at h <;> try contradiction
  apply folded_sound __smtx_typeof_bv_op_2 _ (fun xs => hr _ xs) _ _ h
  simp [TypeNode.asTy, __smtx_typeof_bv_op_2, native_ite, native_nateq]

private theorem arith_fold_sound {rule : List SmtType → Option SmtType}
    (hi : ∀ xs, rule (.Int :: .Int :: xs) =
      some ((.Int :: .Int :: xs).foldr __smtx_typeof_arith_overload_op_2 .Int))
    (hr : ∀ xs, rule (.Real :: .Real :: xs) =
      some ((.Real :: .Real :: xs).foldr __smtx_typeof_arith_overload_op_2 .Real)) :
    Agrees (fun
      | .integer :: ts => sameArgs .integer .integer (.integer :: ts)
      | .real :: ts => sameArgs .real .real (.real :: ts)
      | _ => none) rule := by
  intro ts t h
  dsimp only at h
  split at h <;> try contradiction
  · exact folded_sound __smtx_typeof_arith_overload_op_2 rfl hi _ _ h
  · exact folded_sound __smtx_typeof_arith_overload_op_2 rfl hr _ _ h

-- Reducing kindTy over the full enumeration of operators exceeds the default.
set_option maxHeartbeats 5000000

private theorem distinct_sound : Agrees (checkKind .DISTINCT) (kindTy .DISTINCT) := by
  rintro (_ | ⟨a, _ | ⟨b, xs⟩⟩) res h <;> simp only [checkKind.eq_def] at h <;> try contradiction
  · simp [sameArgs] at h
  split at h <;> try contradiction
  rename_i hv
  have ha := a.valid_sound hv
  obtain ⟨_, hb, hxs, rfl⟩ := same_sound h
  subst b
  let f : SmtType → SmtType → SmtType := fun t u => native_ite (native_Teq t u) t .None
  have hf : f a.asTy a.asTy = a.asTy := by simp [f, native_ite, native_Teq]
  have he : listElemTy ((a :: a :: xs).map TypeNode.asTy) a.asTy = a.asTy := by
    apply fold_same _ hf
    simpa using hxs
  rw [List.map_cons, List.map_cons] at he
  change distinctTy (a.asTy :: a.asTy :: xs.map TypeNode.asTy) = some .Bool
  simp [distinctTy, ha.simple, ha.wf, native_ite, he, native_Teq, TypeNode.asTy_ne]

private theorem seq_concat_sound : Agrees (checkKind .STRING_CONCAT) (kindTy .STRING_CONCAT) := by
  intro ts t h
  simp only [checkKind.eq_def] at h
  split at h <;> try contradiction
  · exact folded_sound __smtx_typeof_seq_op_2 rfl (fun xs => rfl) _ _ h
  · split at h <;> try contradiction
    rename_i e ts hv
    have ha := (TypeNode.sequence e).valid_sound hv
    refine folded_sound __smtx_typeof_seq_op_2 ?_ ?_ _ _ h
    · simp [TypeNode.asTy, __smtx_typeof_seq_op_2, native_ite, native_Teq]
    · intro xs
      have hw : __smtx_type_wf (.Seq e.asTy) = true := ha.wf
      have hs : simpleTy (.Seq e.asTy) = true := ha.simple
      have eq : ∀ e : SmtType, e ≠ .Char →
          kindTy .STRING_CONCAT (.Seq e :: .Seq e :: xs) =
            seqCatTy e (.Seq e :: .Seq e :: xs) := by
        intro E hn
        cases E <;> first | contradiction | rfl
      rw [TypeNode.asTy, eq _ e.asTy_ne_char]
      simp [seqCatTy, hs, e.asTy_ne_char, seqEmptyTy, __smtx_typeof_guard_wf, hw, native_ite]

private theorem width_fold (ts : List TypeNode) (acc w : Nat)
    (h : ts.foldlM (fun acc t => match t with
      | .bitVector i => some (acc + i.toNat)
      | _ => none) acc = some w) :
    ∃ k, w = acc + k ∧
      (ts.map TypeNode.asTy).foldr __smtx_typeof_concat (.BitVec 0) = .BitVec k := by
  induction ts generalizing acc with
  | nil =>
    simp at h
    exact ⟨0, h.symm, rfl⟩
  | cons a ts ih =>
    cases a <;> simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_some,
      Option.bind_none, reduceCtorEq] at h
    rename_i i
    obtain ⟨k, rfl, hk⟩ := ih _ h
    refine ⟨i.toNat + k, Nat.add_assoc .., ?_⟩
    rw [List.map_cons, List.foldr_cons, hk, TypeNode.asTy, __smtx_typeof_concat]
    change SmtType.BitVec (↑i.toNat + (↑k : Int)).toNat = _
    rw [← Int.natCast_add, Int.toNat_natCast]

private theorem bv_concat_sound : Agrees (checkKind .BITVECTOR_CONCAT) (kindTy .BITVECTOR_CONCAT) := by
  rintro (_ | ⟨a, _ | ⟨b, xs⟩⟩) res h
  · contradiction
  · contradiction
  simp only [checkKind.eq_def] at h
  cases hw : concatWidth (a :: b :: xs) with
  | none => rw [hw] at h; contradiction
  | some w =>
    rw [hw] at h
    have hr : TypeNode.bitVector w = res := Option.some.inj h
    subst res
    obtain ⟨k, rfl, hk⟩ := width_fold (a :: b :: xs) 0 w hw
    cases a <;> try contradiction
    rename_i i
    change some (((TypeNode.bitVector i :: b :: xs).map TypeNode.asTy).foldr
      __smtx_typeof_concat (.BitVec 0)) = _
    rw [hk, TypeNode.asTy]
    simp

private theorem guard_wf {t : TypeNode} (h : t.valid = true) :
    __smtx_typeof_guard_wf t.asTy t.asTy = t.asTy := by
  simp [__smtx_typeof_guard_wf, (t.valid_sound h).wf, native_ite]

private theorem empty_set {t : TypeNode} (h : t.set.valid = true) :
    emptyOfTy (.Set t.asTy) = .Set t.asTy := by
  rw [emptyOfTy, __eo_to_smt_set_elem_type]
  exact guard_wf h

private theorem none_sound {rule} : Agrees (fun _ => none) rule := by
  intro ts t h
  contradiction

private theorem checkKind_agrees (k : Kind) :
    Agrees (checkKind k) (kindTy k) := by
  cases k
  case TUPLE_UNIT => exact fixed_sound tuple_unit_ty
  case TUPLE =>
    intro ts t h
    simp only [checkKind.eq_def] at h
    split at h <;> simp at h
    obtain ⟨hv, rfl⟩ := h
    exact congrArg some (tuple_cons_ty hv)
  case DISTINCT => exact distinct_sound
  case STRING_CONCAT => exact seq_concat_sound
  case BITVECTOR_CONCAT => exact bv_concat_sound
  case ADD | MULT => exact arith_fold_sound (fun _ => rfl) (fun _ => rfl)
  case BITVECTOR_ADD | BITVECTOR_MULT | BITVECTOR_AND | BITVECTOR_OR | BITVECTOR_XOR =>
    exact bv_fold_sound (fun _ _ => rfl)
  case AND | OR => exact folded_sound boolTy2 rfl (fun _ => rfl)
  case REGEXP_CONCAT | REGEXP_INTER | REGEXP_UNION => exact folded_sound reTy2 rfl (fun _ => rfl)
  all_goals try exact none_sound
  all_goals simp only [checkKind.eq_def]
  all_goals try exact fixed_sound rfl
  all_goals try exact arith_sound rfl rfl
  all_goals try exact bvUnary_sound (fun _ => rfl)
  all_goals try
    apply bvBinary_sound
    intro w
    simp only [Option.getD, TypeNode.asTy]
    first
    | change some (__smtx_typeof_bv_op_2 (.BitVec w.toNat) (.BitVec w.toNat)) = _
      simp [__smtx_typeof_bv_op_2, native_nateq, native_ite]
    | change some (__smtx_typeof_bv_op_2_ret (.BitVec w.toNat) (.BitVec w.toNat) _) = _
      simp [__smtx_typeof_bv_op_2_ret, native_nateq, native_ite]
  case BITVECTOR_ULTBV | BITVECTOR_SLTBV =>
    apply bvBinary_sound
    intro w
    change some (__smtx_typeof_ite
      (__smtx_typeof_bv_op_2_ret (.BitVec w.toNat) (.BitVec w.toNat) .Bool)
      (.BitVec 1) (.BitVec 1)) = some (.BitVec 1)
    simp [__smtx_typeof_ite, __smtx_typeof_bv_op_2_ret, native_ite, native_nateq, native_Teq]
  all_goals try exact seq_sound rfl (fun _ => rfl)
  case STRING_UPDATE | STRING_CONTAINS | STRING_PREFIX | STRING_SUFFIX | STRING_INDEXOF
      | STRING_REPLACE | STRING_REPLACE_ALL =>
    apply seq_sound rfl
    intro e
    first
    | change some (native_ite (native_Teq e.asTy e.asTy)
        (native_ite (native_Teq e.asTy e.asTy) (SmtType.Seq e.asTy) SmtType.None) SmtType.None) = some (SmtType.Seq e.asTy)
    | change some (native_ite (native_Teq e.asTy e.asTy) _ SmtType.None) = _
    simp [native_ite, native_Teq]
    try rfl
  all_goals
    intro ts t h
    dsimp only at h
  case ABS | NEG => split at h <;> simp at h <;> subst t <;> rfl
  case EQUAL =>
    split at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    change some (__smtx_typeof_eq _ _) = some .Bool
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, TypeNode.asTy_ne]
  case ITE | BITVECTOR_ITE =>
    split at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    change some (__smtx_typeof_ite .Bool _ _) = _
    simp [__smtx_typeof_ite, native_ite, native_Teq]
  case SEQ_UNIT | SEQ_NTH | SET_SINGLETON =>
    split at h <;> simp at h
    obtain ⟨hv, rfl⟩ := h
    exact congrArg some (guard_wf hv)
  case SELECT | SET_MEMBER | SET_UNION | SET_MINUS | SET_INTER | SET_SUBSET =>
    split at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    change some (native_ite (native_Teq _ _) _ SmtType.None) = _
    simp [native_ite, native_Teq]
    try rfl
  case STORE =>
    split at h <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    change some (native_ite (native_Teq _ _) (native_ite (native_Teq _ _) _ SmtType.None) SmtType.None) = _
    simp [native_ite, native_Teq]
    try rfl
  case SET_CHOOSE | SET_IS_EMPTY | SET_IS_SINGLETON =>
    split at h <;> simp at h
    obtain ⟨hv, rfl⟩ := h
    rename_i a
    have hg : __smtx_typeof_guard_wf (.Set a.asTy) (.Set a.asTy) = .Set a.asTy := guard_wf hv
    first
    | change some (setChooseTy (.Set a.asTy)) = _
      simp [setChooseTy, empty_set hv, __smtx_typeof_map_diff, native_Teq, native_ite]
    | change some (setIsEmptyTy (.Set a.asTy)) = some .Bool
      simp [setIsEmptyTy, empty_set hv, __smtx_typeof_eq, __smtx_typeof_guard, native_Teq, native_ite]
    | change some (setIsSingletonTy (.Set a.asTy)) = some .Bool
      simp [setIsSingletonTy, setChooseTy, empty_set hv, __smtx_typeof_map_diff, hg,
        __smtx_typeof_eq, __smtx_typeof_guard, native_Teq, native_ite]
  case SET_INSERT =>
    split at h <;> simp at h
    obtain ⟨⟨rfl, hv⟩, rfl⟩ := h
    rename_i a
    have hg : __smtx_typeof_guard_wf (.Set a.asTy) (.Set a.asTy) = .Set a.asTy := guard_wf hv
    change some (__smtx_typeof_sets_op_2 (__smtx_typeof_guard_wf _ _) _) = some (.Set a.asTy)
    simp [hg, __smtx_typeof_sets_op_2, native_Teq, native_ite, TypeNode.asTy]


theorem checkKind_sound {k : Kind} {ts : List TypeNode} {t : TypeNode}
    (h : checkKind k ts = some t) : kindTy k (ts.map TypeNode.asTy) = some t.asTy :=
  checkKind_agrees k ts t h

end Telos.Node
