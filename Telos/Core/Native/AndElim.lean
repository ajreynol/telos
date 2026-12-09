import Cpc.Logos
import Telos.Core.Node.TermMemo

open Eo SmtEval

namespace Telos.NativeAndElim

private def conjuncts : Term → Option (List Term)
  | .Boolean true => some []
  | .Apply (.Apply (.UOp .and) a) b => (conjuncts b).map (a :: ·)
  | _ => none

private theorem requires_and (t : Term) :
    __eo_requires (.UOp .and) (.UOp .and) t = t := rfl

private theorem requires_ne {a b : Term} (h : a ≠ b) (t : Term) :
    __eo_requires a b t = .Stuck := by
  simp [__eo_requires, native_ite, native_teq, h]

private theorem isListNil (t : Term) :
    __eo_is_list_nil (.UOp .and) t = .Boolean true ↔ t = .Boolean true := by
  rw [__eo_is_list_nil.eq_def]
  split <;> simp_all

private theorem getNil_eq (t : Term) :
    __eo_get_nil_rec (.UOp .and) t = if (conjuncts t).isSome then .Boolean true else .Stuck := by
  fun_induction conjuncts t
  · rfl
  · rw [__eo_get_nil_rec.eq_def]
    simp_all [requires_and]
  · rw [__eo_get_nil_rec.eq_def]
    split <;> simp_all
    · apply requires_ne
      intro h
      subst_vars
      simp_all
    · apply requires_ne
      simp_all [isListNil]

private theorem nth_eq (t : Term) (xs : List Term) (i : Nat) (h : conjuncts t = some xs) :
    __eo_list_nth_rec t (.Numeral (Int.ofNat i)) = xs[i]?.getD .Stuck := by
  fun_induction conjuncts t generalizing xs i
  · simp at h
    subst xs
    rw [__eo_list_nth_rec.eq_def]
    split <;> simp_all
  · rename_i a b ih
    cases hb : conjuncts b with
    | none => simp [hb] at h
    | some ys =>
      simp [hb] at h
      subst xs
      cases i with
      | zero => rfl
      | succ i =>
        have hpos : (Term.Numeral (Int.ofNat (i + 1))) ≠ .Numeral 0 := by
          intro h
          exact Nat.succ_ne_zero i (Int.ofNat_eq_zero.mp (Term.Numeral.inj h))
        rw [__eo_list_nth_rec.eq_3 _ _ _ _ (by simp) hpos]
        have hadd : __eo_add (.Numeral (Int.ofNat (i + 1))) (.Numeral (-1)) =
            .Numeral (Int.ofNat i) := by
          simp [__eo_add, native_zplus, Int.add_neg_cancel_right]
        rw [hadd]
        exact ih ys i hb
  · simp_all

private def view (t : Term) : Option (Array Term) := (conjuncts t).map List.toArray

private def atIndex (v : Option (Array Term)) (i : Nat) : Term :=
  (v.bind fun cs => cs[i]?).getD .Stuck

private theorem atIndex_eq (t : Term) (i : Nat) :
    atIndex (view t) i = __eo_prog_and_elim (.Numeral (Int.ofNat i)) (.pf t) := by
  have valid : __eo_is_list (.UOp .and) t = .Boolean true ↔ (conjuncts t).isSome := by
    rw [__eo_is_list.eq_def]
    split <;> simp_all [conjuncts, getNil_eq, __eo_is_ok, native_teq, native_not, Option.isSome_iff_ne_none]
  rw [__eo_prog_and_elim.eq_2 _ _ (by simp), __eo_list_nth]
  cases h : conjuncts t with
  | none =>
    rw [requires_ne (by simp [valid, h])]
    simp [atIndex, view, h]
  | some xs =>
    have hv := valid.mpr (by simp [h])
    rw [hv, nth_eq t xs i h]
    simpa [atIndex, view, h] using
      (show xs[i]?.getD .Stuck = __eo_requires (.Boolean true) (.Boolean true) (xs[i]?.getD .Stuck) from rfl)

/-- Conjunction views live only as long as the checker run that uses them. -/
abbrev Cache := Node.TermMemo view

/-- Use CPC's list semantics, validating a conjunction once before indexing it. -/
def get (t : Term) (i : Nat) : StateM Cache
    { result : Term // result = __eo_prog_and_elim (.Numeral (Int.ofNat i)) (.pf t) } := do
  let key := Node.termAddr t
  let v ← match Node.TermMemo.find? (← MonadState.get) key t with
    | some v => pure v
    | none =>
      let v := view t
      modify (·.insert key ⟨t, v, rfl⟩)
      pure ⟨v, rfl⟩
  return ⟨atIndex v.1 i, by rw [v.2, atIndex_eq]⟩

end Telos.NativeAndElim
