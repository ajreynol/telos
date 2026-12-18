import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Strings.ConcatEq

/-! The list arguments reconstructed at proof output give the same equations
as the node rewrites, including when CPC removes a singleton list. -/

open Eo Smtm SmtEval

namespace Telos

open Node Template AciProof

namespace ReSplit

private def op (inter : Bool) : UserOp := if inter then .re_inter else .re_union
private def unit (inter : Bool) : Term := .UOp (if inter then .re_all else .re_none)

private theorem listOp (i : Bool) : ListOp (op i) (unit i) := by
  cases i <;> exact ⟨rfl, fun _ _ _ => rfl, by simp [unit], by simp [unit]⟩

private def tail (i : Bool) (xs : List Node) := chain (op i) (unit i) (xs.map Node.toEo)

private theorem tail_type (i : Bool) {xs : List Node} (h : ∀ x ∈ xs, x.smtType = .RegLan) :
    termTy (tail i xs) = .RegLan := by
  induction xs with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    change termTy (.Apply (.Apply (.UOp (op i)) x.toEo) (tail i xs)) = _
    cases i
    · rw [show op false = .re_union from rfl, termTy_re_union, termTy_toEo, h x (by simp), ht]
      rfl
    · rw [show op true = .re_inter from rfl, termTy_re_inter, termTy_toEo, h x (by simp), ht]
      rfl

private theorem toEo_op (i : Bool) (a b : Node) (cs : List Node) :
    (mkNode (kind i) ⟨a :: b :: cs⟩).toEo = tail i (a :: b :: cs) := by
  apply toEo_chain_const (cs := ⟨a :: b :: cs⟩)
  · cases i <;> rfl
  · simp

private theorem memEo (s r : Node) :
    (ReSigma.membership s r).toEo = eoApp2 .str_in_re s.toEo r.toEo :=
  toEo_spine2 rfl _ _

theorem provesEq [LogosFacts] {i : Bool} {s a b : Node} {cs : List Node} {n m : Node}
    (h : Ok i s a b cs n m) : ProvesEq (StaticProc.cmds (.reSplit i s a b cs) n m) n m := by
  obtain ⟨rfl, rfl, hs, hr⟩ := h
  simp only [smtTypeF_eq] at hs hr
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  have ht := tail_type i (xs := cs) fun x hx => hr x (by simp [hx])
  let rest := if cs.isEmpty then b else mkNode (kind i) ⟨b :: cs⟩
  have hrest : rest.toEo = form (op i) (unit i) ((b :: cs).map Node.toEo) := by
    cases cs with
    | nil => rfl
    | cons c cs => exact toEo_op i b c cs
  have hsingle : __eo_list_singleton_elim (.UOp (op i))
      (.Apply (.Apply (.UOp (op i)) b.toEo) (tail i cs)) = rest.toEo := by
    rw [hrest]
    exact singleton_elim (listOp i) ((b :: cs).map Node.toEo)
  have hrt : termTy rest.toEo = .RegLan := by
    rw [hrest]
    cases cs with
    | nil => exact hb
    | cons c cs => exact tail_type i (xs := b :: c :: cs) fun x hx => hr x (List.mem_cons_of_mem _ hx)
  have hl : (lhs i s a b cs).toEo = eoApp2 .str_in_re s.toEo (tail i (a :: b :: cs)) := by
    rw [lhs, memEo, toEo_op]
  have hm : (rhs i s a b cs).toEo = eoApp2 (DeMorgan.op i) (eoApp2 .str_in_re s.toEo a.toEo)
      (eoApp2 (DeMorgan.op i) (eoApp2 .str_in_re s.toEo rest.toEo) (.Boolean i)) := by
    have he := toEo_chain_const (k := if i then .AND else .OR) (op := DeMorgan.op i)
      (e := .Boolean i) (by cases i <;> rfl)
      (cs := #[ReSigma.membership s a, ReSigma.membership s rest]) (by simp)
    rw [rhs, mkNode, he]
    change chain _ _ [(ReSigma.membership s a).toEo, (ReSigma.membership s rest).toEo] = _
    rw [memEo, memEo]
    rfl
  have hty : termTy (eqFormula (lhs i s a b cs) (rhs i s a b cs)) = .Bool := by
    have ho : DeMorgan.op i = .and ∨ DeMorgan.op i = .or := by cases i <;> decide
    rw [eqFormula, hl, hm]
    simp only [eoApp2, termTy_eq, ty_op ho, termTy_str_in_re, termTy_boolean,
      tail_type i hr, hrt, termTy_toEo, hs, ha]
    rfl
  have hsS := toEo_ne_stuck (a := s) (by simp [smtTypeF_eq, hs])
  have haS := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hbS := toEo_ne_stuck (a := b) (by simp [smtTypeF_eq, hb])
  have htS : tail i cs ≠ .Stuck := chain_ne (listOp i) _
  have hrS : rest.toEo ≠ .Stuck := ne_of_ty (by rw [hrt]; simp)
  rw [StaticProc.cmds]
  refine provesEq_one ?_ ?_ hty
  · exact cmdTranslationOk_of_args ⟨show s.WellTyped by simp [WellTyped, hs],
      show a.WellTyped by simp [WellTyped, ha], show b.WellTyped by simp [WellTyped, hb],
      show termTy (tail i cs) ≠ .None by rw [ht]; simp, trivial⟩ (by cases i <;> rfl)
  · rw [eqFormula, hl, hm]
    cases i
    · change __eo_prog_str_in_re_union_elim s.toEo a.toEo b.toEo (tail false cs) = _
      rw [__eo_prog_str_in_re_union_elim.eq_5 _ _ _ _ hsS haS hbS htS]
      rw [show op false = .re_union from rfl] at hsingle
      rw [hsingle, mk_apply (by simp) hrS]
      rfl
    · change __eo_prog_str_in_re_inter_elim s.toEo a.toEo b.toEo (tail true cs) = _
      rw [__eo_prog_str_in_re_inter_elim.eq_5 _ _ _ _ hsS haS hbS htS]
      rw [show op true = .re_inter from rfl] at hsingle
      rw [hsingle, mk_apply (by simp) hrS]
      rfl

end ReSplit

namespace RevConcat

open LenConcat

private theorem revEo (x : Node) : (rev x).toEo = .Apply (.UOp .str_rev) x.toEo :=
  toEo_spine1 rfl _

private theorem concatEo {a : Node} (cs : List Node) (z : Node) {E : SmtType} (ha : a.smtType = .Seq E) :
    (mkNode .STRING_CONCAT ⟨a :: (cs ++ [z])⟩).toEo = tail (a :: (cs ++ [z])) (.Seq E) := by
  cases cs <;> exact toEo_concat ha

private theorem appendLast (cs : List Node) (z : Node) (E : SmtType) :
    __eo_list_concat (.UOp .str_concat) (tail cs (.Seq E)) (tail [z] (.Seq E)) =
      tail (cs ++ [z]) (.Seq E) := by
  have h := seqListOp E
  unfold tail
  change __eo_list_concat _ (chain _ _ _) (chain _ _ _) = _
  rw [__eo_list_concat, get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl,
    AciProof.requires_true, concat_rec h, List.map_append]
  rfl

private theorem check_sound {a z : Node} {cs : List Node} (h : check a cs z = true) :
    ∃ E N, a.smtType = .Seq E ∧ ConcatEq.nilOf (.Seq E) = some N ∧ N.smtType = .Seq E ∧
      z.smtType = .Seq E ∧ ∀ x ∈ cs, x.smtType = .Seq E := by
  unfold check at h
  split at h
  next E he =>
    cases hn : ConcatEq.nilOf (.Seq E) with
    | none => simp [hn] at h
    | some N =>
      simp only [hn, Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.forall_mem_cons, smtTypeF_eq] at h
      exact ⟨E, N, (smtTypeF_eq _).symm.trans he, hn, h⟩
  next => contradiction

theorem provesEq [LogosFacts] {a z n m : Node} {cs : List Node}
    (h : Ok a cs z n m) : ProvesEq (StaticProc.cmds (.revConcat a cs z) n m) n m := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨E, N, ha, hn, hN, hz, hc⟩ := check_sound h
  have F := ConcatEq.nilFacts hn hN
  have hnT : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by
    rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnT hc
  have hp : (concatOf a cs).smtType = .Seq E := by
    cases cs with
    | nil => exact ha
    | cons b cs =>
      change termTy (Node.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩).toEo = _
      rw [toEo_concat ha]
      exact tail_type_of_nil hnT (List.forall_mem_cons.mpr ⟨ha, hc⟩)
  have revTy {x : Node} (hx : x.smtType = .Seq E) : (rev x).smtType = .Seq E := by
    show termTy (rev x).toEo = _
    rw [revEo, termTy_str_rev, termTy_toEo, hx]
    rfl
  have hl : (lhs a cs z).toEo = .Apply (.UOp .str_rev) (tail (a :: (cs ++ [z])) (.Seq E)) := by
    rw [lhs, revEo, concatEo cs z ha]
  have hr : (rhs a cs z).toEo = tail [rev z, rev (concatOf a cs)] (.Seq E) :=
    toEo_concat (revTy hz)
  have hty : termTy (eqFormula (lhs a cs z) (rhs a cs z)) = .Bool := by
    have hlT := tail_type_of_nil (xs := a :: (cs ++ [z])) hnT
      (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_append.mpr ⟨hc, by simp [hz]⟩⟩)
    have hrT := tail_type_of_nil (xs := [rev z, rev (concatOf a cs)]) hnT
      (by simp [revTy hz, revTy hp])
    rw [eqFormula, eoApp2, hl, hr, termTy_eq, termTy_str_rev, hlT, hrT]
    simp [__smtx_typeof_seq_op_1, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]
  have haS := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hzS := toEo_ne_stuck (a := z) (by simp [smtTypeF_eq, hz])
  have hpS := toEo_ne_stuck (a := concatOf a cs) (by simp [smtTypeF_eq, hp])
  have hv : termTy (.Apply (.UOp .str_rev) z.toEo) = .Seq E := by
    rw [termTy_str_rev, termTy_toEo, hz]; rfl
  rw [StaticProc.cmds, smtTypeF_eq, ha]
  refine provesEq_one (cmdTranslationOk_of_args ⟨show a.WellTyped by simp [WellTyped, ha],
    show termTy (tail cs (.Seq E)) ≠ .None by rw [ht]; simp,
    show z.WellTyped by simp [WellTyped, hz], trivial⟩) ?_ hty
  change __eo_prog_seq_rev_concat a.toEo (tail cs (.Seq E)) z.toEo = _
  have hsingle : __eo_list_singleton_elim (.UOp .str_concat)
      (.Apply (.Apply (.UOp .str_concat) a.toEo) (tail cs (.Seq E))) = (concatOf a cs).toEo :=
    singleton ha
  rw [__eo_prog_seq_rev_concat.eq_4 _ _ _ haS (tail_ne _) hzS, F.nil _ ha, F.nil _ hv,
    hsingle, AciProof.mk_apply (by simp) F.list.ne, AciProof.mk_apply (by simp) hpS]
  have happ := appendLast cs z E
  change __eo_list_concat _ _ (.Apply (.Apply (.UOp .str_concat) z.toEo)
    (typedNilOfType .str_concat (.Seq E))) = _ at happ
  rw [happ, AciProof.mk_apply (by simp) (tail_ne _), eqFormula, hl, hr]
  simp (disch := solve | exact F.list.ne | simp) only [AciProof.mk_apply, tail, List.map_cons,
    List.map_nil, eoRightAssocNil, revEo, eoApp2]

end RevConcat

end Telos
