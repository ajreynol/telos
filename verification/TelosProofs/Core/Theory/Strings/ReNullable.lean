import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReNullable
import TelosProofs.Core.Theory.Strings.ReSigma

/-! Logos's membership test for the empty string uses only regex nullability. -/

open Eo Smtm SmtEval

namespace Telos.ReNullable

open Node Template AciProof ArithRedProof QuantBinderProof

private def nilOf : UserOp → Term
  | .re_concat => .Apply (.UOp .str_to_re) (.String [])
  | .re_union => .UOp .re_none
  | _ => .UOp .re_all

private theorem stringNullable (s : List Nat) :
    __re_nullable (.Apply (.UOp .str_to_re) (.String s)) = .Boolean s.isEmpty := by
  rw [__re_nullable.eq_4]
  have hs : __eo_is_str (.String s) = .Boolean true := rfl
  rw [hs, requires_self (by simp), eo_eq (by simp) (by simp)]
  cases s <;> rfl

private theorem nullableChain (op : UserOp) (ho : op = .re_concat ∨ op = .re_union ∨ op = .re_inter)
    {xs : List Node} {bs : List Bool} (h : xs.mapM nullable? = some bs)
    (ih : ∀ x ∈ xs, ∀ b, nullable? x = some b → __re_nullable x.toEo = .Boolean b) :
    __re_nullable (chain op (nilOf op) (xs.map Node.toEo)) =
      .Boolean (if op = .re_union then bs.any id else bs.all id) := by
  induction xs generalizing bs with
  | nil =>
    cases h
    rcases ho with rfl | rfl | rfl
    · exact stringNullable []
    · rfl
    · rfl
  | cons x xs next =>
    cases hx : nullable? x with
    | none => simp [List.mapM_cons, hx] at h
    | some b =>
      cases hs : xs.mapM nullable? with
      | none => simp [List.mapM_cons, hx, hs] at h
      | some cs =>
        have he : some (b :: cs) = some bs := by simpa [List.mapM_cons, hx, hs] using h
        cases he
        have hb := ih x (by simp) b hx
        have hc := next hs (fun y hy => ih y (by simp [hy]))
        rw [List.map_cons, chain_cons]
        rcases ho with rfl | rfl | rfl
        · rw [__re_nullable.eq_9, hb, hc]; rfl
        · rw [__re_nullable.eq_7, hb, hc]; rfl
        · rw [__re_nullable.eq_8, hb, hc]; rfl

theorem nullable_sound (r : Node) (b : Bool) (h : nullable? r = some b) :
    __re_nullable r.toEo = .Boolean b := by
  revert b
  apply (measure sizeOf).wf.induction r
  intro current ih b h
  rw [nullable?.eq_def] at h
  split at h
  · cases h
    simp [toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, __re_nullable]
  · cases h
    simp [toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, __re_nullable]
  · cases h
    simp [toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, __re_nullable]
  · rename_i s
    cases h
    change __re_nullable (mkNode .STRING_TO_REGEXP #[.const (.string s)]).toEo = _
    rw [toEo_k1 (op := .str_to_re) rfl, toEo, Const.toEo]
    exact stringNullable s
  · rename_i a c
    cases h
    change __re_nullable (mkNode .REGEXP_RANGE #[a, c]).toEo = _
    rw [toEo_k2 (op := .re_range) rfl]
    rfl
  · rename_i a
    cases h
    change __re_nullable (ReSigma.star a).toEo = _
    rw [show (ReSigma.star a).toEo = _ from toEo_k1 (op := .re_mult) rfl a]
    rfl
  · rename_i a
    cases ha : nullable? a with
    | none => simp [ha] at h
    | some c =>
      have he : (!c) = b := by
        rw [ha] at h
        exact Option.some.inj h
      have hc := ih a (by change sizeOf a < sizeOf (mkNode .REGEXP_COMPLEMENT #[a]); simp [mkNode]; omega) c ha
      change __re_nullable (mkNode .REGEXP_COMPLEMENT #[a]).toEo = _
      rw [toEo_k1 (op := .re_comp) rfl, __re_nullable.eq_10, hc, ← he]
      rfl
  · rename_i k cs _ _ _ _ _ _ _
    split at h
    next hs =>
      have hmap : (cs.attach.toList.mapM fun c => nullable? c.1) = cs.toList.mapM nullable? := by
        calc
          _ = cs.attach.toList.unattach.mapM nullable? := (List.mapM_unattach (f := nullable?)).symm
          _ = _ := by simp [Array.toList_attach]
      rw [hmap] at h
      cases hn : cs.toList.mapM nullable? with
      | none => simp [hn] at h
      | some bs =>
        have hchild (c : Node) (hc : c ∈ cs.toList) (v : Bool) (hv : nullable? c = some v) :=
          ih c (by
            have hmem : c ∈ cs := by simpa using hc
            have hsz := Array.sizeOf_lt_of_mem hmem
            change sizeOf c < sizeOf (Node.app (.kind k) cs)
            simp [Node.app.sizeOf_spec]
            omega) v hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hs
        obtain ⟨hsz, hkind⟩ := hs
        change ((cs.toList.mapM nullable?).bind fun bs =>
          if k == .REGEXP_UNION then some (bs.any id) else some (bs.all id)) = some b at h
        rw [hn] at h
        rcases hkind with (rfl | rfl) | rfl
        · have hb : bs.all id = b := Option.some.inj h
          rw [toEo_chain_const (op := .re_concat) (e := nilOf .re_concat) rfl hsz, ← hb]
          exact nullableChain .re_concat (by simp) hn hchild
        · have hb : bs.any id = b := Option.some.inj h
          rw [toEo_chain_const (op := .re_union) (e := nilOf .re_union) rfl hsz, ← hb]
          exact nullableChain .re_union (by simp) hn hchild
        · have hb : bs.all id = b := Option.some.inj h
          rw [toEo_chain_const (op := .re_inter) (e := nilOf .re_inter) rfl hsz, ← hb]
          exact nullableChain .re_inter (by simp) hn hchild
    next => cases h
  · cases h

private theorem emptyMembership (r : Term) :
    __str_eval_str_in_re_rec (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String []))) r =
      __re_nullable r := by
  change __str_eval_str_in_re_rec (.String []) r = _
  cases r <;> rfl

private theorem eval {n m : Node} (h : rhs? n = some m) :
    __eo_prog_str_in_re_eval (eqFormula n m) = eqFormula n m := by
  unfold rhs? at h
  split at h
  · rename_i r
    cases hr : nullable? r with
    | none => simp [hr] at h
    | some b =>
      have he : mkBool b = m := by simpa [hr] using h
      subst m
      change __eo_prog_str_in_re_eval (eqFormula (ReSigma.membership (.const (.string [])) r) (mkBool b)) = _
      rw [eqFormula, ReSigma.membership, toEo_k2 (op := .str_in_re) rfl, mkBool, toEo, Const.toEo,
        toEo, Const.toEo, eoApp2, __eo_prog_str_in_re_eval.eq_1]
      rw [show __eo_is_str (.String []) = .Boolean true from rfl, requires_self (by simp),
        emptyMembership, nullable_sound _ _ hr, requires_self (by simp)]
      change _ = eqFormula (ReSigma.membership (.const (.string [])) r) (mkBool b)
      rw [eqFormula, ReSigma.membership, toEo_k2 (op := .str_in_re) rfl, mkBool, toEo, Const.toEo,
        toEo, Const.toEo, eoApp2]
  · cases h

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (cmds n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval (beq_iff_eq.mp hs)) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReNullable
