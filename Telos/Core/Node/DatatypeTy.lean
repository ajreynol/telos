import Telos.Core.Node.TermTyDefs

/-! The types of datatype and tuple operations agree with the types of
their SMT translations. The proofs for both kinds of updates use the same
reconstruction of a constructor from the types of its fields. -/

open Eo Smtm SmtEval

namespace Telos.Node

theorem typeof_none : __smtx_typeof SmtTerm.None = .None := by
  rw [__smtx_typeof.eq_def]

theorem termTy_dtcons (s : native_String) (dd : DatatypeDecl) (i : native_Nat) :
    termTy (Term.DtCons s dd i) = dtConsTy s dd i := by
  unfold termTy dtConsTy
  rw [show __eo_to_smt (Term.DtCons s dd i) = native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
      (SmtTerm.DtCons s (__eo_to_smt_datatype_decl dd) i) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte] <;> rw [__smtx_typeof.eq_def]

theorem termTy_dtsel (s : native_String) (dd : DatatypeDecl) (i j : native_Nat) :
    termTy (Term.DtSel s dd i j) = .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.DtSel s dd i j) = native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
      (SmtTerm.DtSel s (__eo_to_smt_datatype_decl dd) i j) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte] <;> rw [__smtx_typeof.eq_def]

theorem termTy_sel (s : native_String) (dd : DatatypeDecl) (i j : native_Nat) (x : Term) :
    termTy (Term.Apply (Term.DtSel s dd i j) x) = selTy s dd i j (termTy x) := by
  unfold termTy selTy
  rw [show __eo_to_smt (Term.Apply (Term.DtSel s dd i j) x) = SmtTerm.Apply (native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
      (SmtTerm.DtSel s (__eo_to_smt_datatype_decl dd) i j)) (__eo_to_smt x) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte]
  · rw [__smtx_typeof.eq_def]
  · rw [__smtx_typeof.eq_def]; simp only [typeof_none]

theorem termTy_tester (s : native_String) (dd : DatatypeDecl) (i : native_Nat) (x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.is (Term.DtCons s dd i)) x) = testerTy s dd i (termTy x) := by
  unfold termTy testerTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.is (Term.DtCons s dd i)) x) =
      SmtTerm.Apply (__eo_to_smt_tester (native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
        (SmtTerm.DtCons s (__eo_to_smt_datatype_decl dd) i))) (__eo_to_smt x) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte, __eo_to_smt_tester]
  · rw [__smtx_typeof.eq_def]
  · rw [__smtx_typeof.eq_def]; simp only [typeof_none]

theorem typeof_prep (dd : SmtDatatypeDecl) (d : SmtDatatype) (tail : SmtTerm) :
    ∀ (n : Nat) (acc : SmtTerm), (∃ f x, acc = SmtTerm.Apply f x) →
      __smtx_typeof (__eo_to_smt_tuple_prepend_rec dd d tail n acc) =
        prepTy dd (__smtx_typeof tail) n (__smtx_typeof acc)
  | 0, acc, _ => by simp [__eo_to_smt_tuple_prepend_rec, prepTy]
  | n + 1, acc, hacc => by
    have ih := typeof_prep dd d tail n acc hacc
    rw [show __eo_to_smt_tuple_prepend_rec dd d tail (n + 1) acc =
      SmtTerm.Apply (__eo_to_smt_tuple_prepend_rec dd d tail n acc)
        (SmtTerm.Apply (SmtTerm.DtSel (native_string_lit "@Tuple") dd native_nat_zero n) tail) from rfl]
    have hf : ∃ f x, __eo_to_smt_tuple_prepend_rec dd d tail n acc = SmtTerm.Apply f x := by
      cases n with
      | zero => exact hacc
      | succ m => exact ⟨_, _, rfl⟩
    obtain ⟨f, x, hfx⟩ := hf
    rw [__smtx_typeof.eq_def]
    simp only [hfx]
    rw [← hfx, ih]
    rw [__smtx_typeof.eq_def (SmtTerm.Apply (SmtTerm.DtSel _ _ _ _) _)]
    rfl

theorem termTy_tuple (x1 x2 : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.tuple) x1) x2) = tupleTy (termTy x1) (termTy x2) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.tuple) x1) x2) =
    __eo_to_smt_tuple_prepend_of_type (__smtx_typeof (__eo_to_smt x2)) (__eo_to_smt x1)
      (__smtx_typeof (__eo_to_smt x1)) (__eo_to_smt x2) from rfl]
  generalize hT : __smtx_typeof (__eo_to_smt x2) = TT
  rw [__eo_to_smt_tuple_prepend_of_type.eq_def]
  split
  · simp only [tupleTy, native_ite]
    split
    · rw [typeof_prep _ _ _ _ _ ⟨_, _, rfl⟩, hT]
      congr 1
    · exact typeof_none
  · rename_i hne
    rw [typeof_none]
    unfold tupleTy; split
    · exact (hne _ _ _ rfl).elim
    · rfl

/-- The partial reconstruction is always headed by the constructor. In
particular, applying it never uses the special selector or tester cases. -/
private theorem typeof_updateFields (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat)
    (x y : SmtTerm) (n : Nat) :
    __smtx_typeof (__eo_to_smt_updater_rec (.DtSel s dd i j) n x y (.DtCons s dd i)) =
      updateFieldsTy s dd i j (__smtx_typeof x) (__smtx_typeof y) n (__smtx_typeof (.DtCons s dd i)) := by
  induction n with
  | zero => simp [__eo_to_smt_updater_rec, updateFieldsTy]
  | succ n ih =>
    rw [__eo_to_smt_updater_rec, updateFieldsTy]
    have app : ∀ a, __smtx_typeof (.Apply (__eo_to_smt_updater_rec (.DtSel s dd i j) n x y (.DtCons s dd i)) a) =
        __smtx_typeof_apply (__smtx_typeof (__eo_to_smt_updater_rec (.DtSel s dd i j) n x y (.DtCons s dd i)))
          (__smtx_typeof a) := by
      intro a
      cases n <;> rw [__eo_to_smt_updater_rec, __smtx_typeof.eq_def]
    rw [app, ih]
    cases native_nateq j n <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte]
    rw [__smtx_typeof.eq_def (.Apply (.DtSel _ _ _ _) _)]; rfl

private theorem typeof_update (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat) (x y : SmtTerm) :
    __smtx_typeof (__eo_to_smt_updater (.DtSel s dd i j) x y) =
      updateTy s dd i j (__smtx_typeof x) (__smtx_typeof y) := by
  rw [__eo_to_smt_updater]
  simp only [updateTy, native_ite]
  split
  · have ite (a b c : SmtTerm) : __smtx_typeof (.ite a b c) =
        __smtx_typeof_ite (__smtx_typeof a) (__smtx_typeof b) (__smtx_typeof c) := by rw [__smtx_typeof.eq_def]
    rw [ite, typeof_updateFields, __smtx_typeof.eq_def (.DtCons _ _ _),
      __smtx_typeof.eq_def (.Apply (.DtTester _ _ _) _)]
  · exact typeof_none

theorem termTy_update (s : String) (d : DtDecl) (i j : Nat) (x y : Term) :
    termTy (.Apply (.Apply (.UOp1 .update (.DtSel (native_string_lit s) d.toEo i j)) x) y) =
      updaterTy s d i j (termTy x) (termTy y) := by
  let name := native_string_lit s
  unfold termTy updaterTy
  rw [TypeNode.smtBlock_translation]
  change __smtx_typeof (__eo_to_smt_updater (native_ite (__eo_to_smt_reserved_datatype_name name)
    SmtTerm.None (.DtSel name (__eo_to_smt_datatype_decl d.toEo) i j)) (__eo_to_smt x) (__eo_to_smt y)) = _
  dsimp only [name, native_ite]
  split
  · exact typeof_none
  · exact typeof_update _ _ _ _ _ _

theorem termTy_tuple_update (i : Int) (x y : Term) :
    termTy (.Apply (.Apply (.UOp1 .tuple_update (.Numeral i)) x) y) =
      tupleUpdateTy i (termTy x) (termTy y) := by
  change __smtx_typeof (__eo_to_smt_tuple_update (termTy x) (.Numeral i) (__eo_to_smt x)
    (__eo_to_smt y)) = _
  generalize hx : termTy x = X
  unfold tupleUpdateTy
  split
  · rw [__eo_to_smt_tuple_update]
    unfold native_ite
    split
    · rw [typeof_update]
      change updateTy _ _ _ _ (termTy x) (termTy y) = _
      rw [hx]
    · exact typeof_none
  · rename_i h
    rw [__eo_to_smt_tuple_update.eq_def]
    split
    · exact (h _ _ _ rfl).elim
    · exact typeof_none

theorem tupleSelTy_eq (X : SmtType) (I t : SmtTerm) (ht : __smtx_typeof t = X) :
    __smtx_typeof (__eo_to_smt_tuple_select X I t) = tupleSelTy X I := by
  unfold __eo_to_smt_tuple_select
  split
  · rename_i s s2 d n
    simp only [tupleSelTy, tupleIndexTy]
    cases native_and (native_and (native_streq s (native_string_lit "@Tuple"))
        (native_streq s2 (native_string_lit "@Tuple"))) (native_zleq 0 n) <;>
      simp only [native_ite, Bool.false_eq_true, ↓reduceIte, typeof_none]
    rw [__smtx_typeof.eq_def]; simp only [ht]; rfl
  · rename_i h
    rw [typeof_none]; unfold tupleSelTy; split
    · rename_i n
      unfold tupleIndexTy
      split
      · rename_i s s2 d; exact (h s s2 d n rfl rfl).elim
      · rfl
    · rfl

theorem termTy_tuple_select (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.tuple_select i) x) = tupleSelTy (termTy x) (__eo_to_smt i) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.tuple_select i) x) =
      __eo_to_smt_tuple_select (__smtx_typeof (__eo_to_smt x)) (__eo_to_smt i) (__eo_to_smt x) from rfl]
  exact tupleSelTy_eq _ _ _ rfl

end Telos.Node
