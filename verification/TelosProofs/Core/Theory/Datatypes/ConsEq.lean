import TelosProofs.Core.Theory.Datatypes.Shape

/-! Logos accepts fieldwise constructor equality. -/

open Eo Smtm

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

private abbrev andChain := chain .and (.Boolean true)
private abbrev eqs (as bs : List Node) := List.zipWith eqFormula as bs

private theorem mkAndEo (xs : List Node) :
    (mkAndOf xs).toEo = form .and (.Boolean true) (xs.map Node.toEo) := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp [mkAndOf, mkTrue, Node.toEo, Const.toEo, form, chain, eoRightAssocNil]
  · rfl
  · simp [mkAndOf, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval,
      form, chain]

private theorem fieldEo (as bs : List Node) :
    (fieldEqualities as bs).toEo = form .and (.Boolean true) (eqs as bs) := by
  rw [fieldEqualities, mkAndEo]
  congr 1
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [List.zipWith, Template.toEo_eq, ih]

private theorem baseEq {f : Term} (hf : f ≠ .Stuck) (ha : ∀ a b, f ≠ .Apply a b)
    (hc : ctorOk f = .Boolean true) : __mk_dt_cons_eq f f = .Boolean true := by
  rw [__mk_dt_cons_eq.eq_5 _ _ hf hf (fun a b _ _ he _ => ha _ _ he)
    (fun a b _ _ he _ => ha _ _ he), eo_eq_self hf, requires_true]
  change __eo_requires (ctorOk f) (.Boolean true) (.Boolean true) = _
  rw [hc, requires_true]

private theorem appendEq {f g : Term} (hh : appHead f ≠ .UOp .tuple) {es : List Term}
    (h : __mk_dt_cons_eq f g = andChain es) (a b : Node) :
    __mk_dt_cons_eq (.Apply f a.toEo) (.Apply g b.toEo) = andChain (es ++ [eqFormula a b]) := by
  have hnot (x y : Term) (he : f = .Apply (.UOp .tuple) x) (_ : g = .Apply (.UOp .tuple) y) : False :=
    hh (by rw [he]; rfl)
  rw [__mk_dt_cons_eq.eq_4 _ _ _ _ hnot, h]
  change __eo_list_concat (.UOp .and) (andChain es) (andChain [eqFormula a b]) = _
  rw [__eo_list_concat, get_nil isOp_and.list, get_nil isOp_and.list, eo_eq_self (by simp), requires_true,
    concat_rec isOp_and.list]

private theorem consEqFold {f g : Term} {es : List Term} (h : __mk_dt_cons_eq f g = andChain es)
    (hh : appHead f ≠ .UOp .tuple) (as bs : List Node) (hl : as.length = bs.length) :
    __mk_dt_cons_eq ((as.map Node.toEo).foldl Term.Apply f) ((bs.map Node.toEo).foldl Term.Apply g) =
      andChain (es ++ eqs as bs) := by
  induction as generalizing bs f g es with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      change __mk_dt_cons_eq ((as.map Node.toEo).foldl Term.Apply (.Apply f a.toEo))
        ((bs.map Node.toEo).foldl Term.Apply (.Apply g b.toEo)) = andChain (es ++ eqFormula a b :: eqs as bs)
      rw [ih (appendEq hh h a b) hh bs (by simpa using hl), List.append_assoc]
      rfl

private theorem tupleEq (as bs : List Node) (h : as.length = bs.length) :
    __mk_dt_cons_eq (mkTupleNode as).toEo (mkTupleNode bs).toEo = andChain (eqs as bs) := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil =>
      change __mk_dt_cons_eq (mkNode .TUPLE_UNIT #[]).toEo (mkNode .TUPLE_UNIT #[]).toEo = _
      rw [unitEo, baseEq (by simp) (by simp) unitCtorOk]
      rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      change __mk_dt_cons_eq (mkNode .TUPLE #[a, mkTupleNode as]).toEo
        (mkNode .TUPLE #[b, mkTupleNode bs]).toEo = _
      rw [tupleEo, tupleEo, eoApp2, eoApp2, __mk_dt_cons_eq.eq_3, ih bs (by simpa using h),
        mk_apply (by simp) (chain_ne isOp_and.list _)]
      rfl

private theorem consEqRhs {a b m : Node} (h : consEqRhs? a b = some m) :
    __eo_list_singleton_elim (.UOp .and) (__mk_dt_cons_eq a.toEo b.toEo) = m.toEo := by
  unfold consEqRhs? at h
  split at h
  · rename_i T i as U j bs
    split at h
    next hs =>
      cases h
      simp only [Bool.and_eq_true_iff, beq_iff_eq] at hs
      obtain ⟨⟨⟨rfl, rfl⟩, hlen⟩, hd⟩ := hs
      cases T <;> try cases hd
      rename_i s d
      rw [consEo, consEo, consEqFold (es := []) (baseEq (by simp [ctorTerm]) (by simp [ctorTerm]) (ctorTermOk hd))
        (by simp [ctorTerm, appHead]) _ _ (by simpa using hlen), singleton_elim isOp_and.list, fieldEo]
      rfl
    next => cases h
  · cases ha : tupleElems? a with
    | none => simp [ha, bind, Option.bind] at h
    | some as =>
      cases hb : tupleElems? b with
      | none => simp [ha, hb, bind, Option.bind] at h
      | some bs =>
        simp only [ha, hb, bind, Option.bind, beq_iff_eq] at h
        split at h
        next hl =>
          cases h
          rw [tupleElems_spec ha, tupleElems_spec hb, tupleEq as bs hl, singleton_elim isOp_and.list, fieldEo]
        next => cases h

theorem consEq_step {n m : Node} (h : shapeOk .consEq n m = true) (hm : m.toEo ≠ .Stuck) :
    __eo_prog_dt_cons_eq (eqFormula n m) = eqFormula n m := by
  change consEqOk n m = true at h
  unfold consEqOk at h
  split at h
  · rename_i a b
    have hr := consEqRhs (beq_iff_eq.mp h)
    change __eo_prog_dt_cons_eq (eqFormula (eqNode a b) m) = _
    rw [eqFormula, Template.toEo_eq, eqFormula]
    simp only [eoApp2]
    rw [__eo_prog_dt_cons_eq.eq_1, hr, requires_self hm]
    rw [eqFormula, show (app (.kind .EQUAL) ⟨[a, b]⟩ : Node) = eqNode a b from rfl, Template.toEo_eq]
    rfl
  · cases h

end Telos.DtRewrite
