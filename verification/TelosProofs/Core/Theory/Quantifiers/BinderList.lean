import TelosProofs.Core.Theory.Booleans.AciNorm

/-! Logos list operations on quantifier binders. -/

open Eo SmtEval

namespace Telos.QuantBinderProof

open AciProof

theorem requires_self {a : Term} (ha : a ≠ .Stuck) (b : Term) :
    __eo_requires a a b = b := by
  simp [__eo_requires, native_ite, native_teq, native_not, ha]

theorem eo_eq_self {a : Term} (ha : a ≠ .Stuck) :
    __eo_eq a a = .Boolean true := by rw [eo_eq ha ha, decide_eq_true rfl]

theorem listNil (xs : List Term) :
    __eo_get_nil_rec .__eo_List_cons (eoList xs) = .__eo_List_nil := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change __eo_requires .__eo_List_cons .__eo_List_cons
      (__eo_get_nil_rec .__eo_List_cons (eoList xs)) = _
    rw [requires_self (by simp), ih]

theorem isList (xs : List Term) :
    __eo_is_list .__eo_List_cons (eoList xs) = .Boolean true := by
  have h : __eo_is_list .__eo_List_cons (eoList xs) =
      __eo_is_ok (__eo_get_nil_rec .__eo_List_cons (eoList xs)) := by
    unfold __eo_is_list
    split <;> simp_all [eoList_ne]
  rw [h, listNil]
  rfl

theorem listElements (xs : List Term) : __eo_get_elements_rec (eoList xs) = eoList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change __eo_mk_apply (.Apply .__eo_List_cons x) (__eo_get_elements_rec (eoList xs)) = _
    rw [ih, mk_apply (by simp) (eoList_ne xs)]
    rfl

theorem listMeq {xs ys : List Term} (h : xs.Perm ys) (hx : ∀ x ∈ xs, x ≠ .Stuck) :
    __eo_list_meq .__eo_List_cons (eoList xs) (eoList ys) = .Boolean true := by
  have hy : ∀ y ∈ ys, y ≠ .Stuck := fun y hm => hx y (h.mem_iff.mpr hm)
  rw [__eo_list_meq, isList, isList, requires_true, requires_true, listElements, listElements,
    listNil, listNil, eo_eq_self (by simp), minclude ys xs hx h.symm.subperm,
    minclude xs ys hy h.subperm]
  rfl

theorem concatBinders (xs ys : List Term) :
    __eo_list_concat .__eo_List_cons (eoList xs) (eoList ys) = eoList (xs ++ ys) := by
  rw [__eo_list_concat, listNil, listNil, eo_eq_self (by simp), requires_true]
  induction xs with
  | nil => exact __eo_list_concat_rec.eq_4 _ _ (by simp [eoList]) (by simp [eoList]) (eoList_ne _)
  | cons x xs ih =>
    rw [eoList, __eo_list_concat_rec.eq_3 _ _ _ _ (eoList_ne _), ih,
      mk_apply (by simp) (eoList_ne _)]
    rfl

theorem includeBinders {xs ys : List Term} (h : ys.Subperm xs) (hx : ∀ x ∈ xs, x ≠ .Stuck) :
    __eo_list_minclude .__eo_List_cons (eoList xs) (eoList ys) = .Boolean true := by
  rw [__eo_list_minclude, listNil, listNil, eo_eq_self (by simp), requires_true,
    isList, isList, requires_true, requires_true, listElements, listElements]
  exact minclude ys xs hx h

private theorem prependBinder (b : Bool) {x : Term} (hx : x ≠ .Stuck) (xs : List Term) :
    __eo_prepend_if (.Boolean b) .__eo_List_cons x (eoList xs) =
      if b then eoList (x :: xs) else eoList xs := by
  unfold __eo_prepend_if
  split <;> simp_all [eoList_ne] <;> rfl

private theorem eraseAllBinders {x : Term} (hx : x ≠ .Stuck) (xs : List Term)
    (hs : ∀ t ∈ xs, t ≠ .Stuck) :
    __eo_list_erase_all_rec (eoList xs) x = eoList (xs.filter fun t => decide (t ≠ x)) := by
  induction xs with
  | nil => exact __eo_list_erase_all_rec.eq_4 _ _ (by simp [eoList]) (by simp [eoList]) hx
  | cons t xs ih =>
    have ht := hs t (by simp)
    rw [eoList, __eo_list_erase_all_rec.eq_3 _ _ _ _ hx, ih (fun u hu => hs u (by simp [hu])),
      eo_eq hx ht]
    by_cases he : t = x
    · rw [decide_eq_true he, show __eo_not (.Boolean true) = .Boolean false from rfl,
        prependBinder false ht, List.filter_cons_of_neg (by simp [he])]
      rfl
    · rw [decide_eq_false he, show __eo_not (.Boolean false) = .Boolean true from rfl,
        prependBinder true ht, List.filter_cons_of_pos (by simp [he])]
      rfl

theorem setofBinders (xs : List Term) (h : ∀ t ∈ xs, t ≠ .Stuck) :
    __eo_list_setof .__eo_List_cons (eoList xs) = eoList (setofL xs) := by
  rw [__eo_list_setof, isList, requires_true]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [eoList, __eo_list_setof_rec.eq_2, ih (fun t ht => h t (by simp [ht])),
      eraseAllBinders (h x (by simp)) _ (fun t ht => h t (by simp [mem_setofL.mp ht])),
      mk_apply (by simp) (eoList_ne _)]
    rfl

theorem diffBinders (xs ys : List Term) (hn : xs.Nodup) (h : ∀ t ∈ xs, t ≠ .Stuck)
    (hy : ∀ t ∈ ys, t ≠ .Stuck) :
    __eo_list_diff .__eo_List_cons (eoList xs) (eoList ys) =
      eoList (xs.filter fun t => decide (t ∉ ys)) := by
  rw [__eo_list_diff, listNil, listNil, eo_eq_self (by simp), requires_true]
  induction xs generalizing ys with
  | nil => exact __eo_list_diff_rec.eq_4 _ _ (by simp [eoList]) (by simp [eoList]) (eoList_ne _)
  | cons x xs ih =>
    have hx := h x (by simp)
    obtain ⟨hne, hd⟩ := List.nodup_cons.mp hn
    rw [eoList, __eo_list_diff_rec.eq_3 _ _ _ _ (eoList_ne _), erase_rec hx _ hy, eraseL_eq,
      eo_eq (eoList_ne _) (eoList_ne _),
      ih _ hd (fun t ht => h t (by simp [ht])) (fun t ht => hy t (List.mem_of_mem_erase ht))]
    by_cases hm : x ∈ ys
    · have he : eoList ys ≠ eoList (ys.erase x) := by
        intro he
        exact (List.erase_eq_self_iff.mp (eoList_inj he).symm) hm
      have hf : (xs.filter fun t => decide (t ∉ ys.erase x)) = xs.filter fun t => decide (t ∉ ys) := by
        apply List.filter_congr
        intro t ht
        simp [List.mem_erase_of_ne (show t ≠ x from fun he => hne (he ▸ ht))]
      rw [decide_eq_false he, prependBinder false hx, List.filter_cons_of_neg (by simp [hm]), hf]
      rfl
    · rw [List.erase_eq_self_iff.mpr hm, decide_eq_true rfl, prependBinder true hx,
        List.filter_cons_of_pos (by simp [hm])]
      rfl

theorem listNth {vs : List Term} {x : Term} {i : Nat} (h : vs[i]? = some x) :
    __assoc_nil_nth .__eo_List_cons (eoList vs) (.Numeral (i : Int)) = x := by
  induction vs generalizing i with
  | nil => simp at h
  | cons v vs ih =>
    rw [eoList]
    cases i with
    | zero =>
      rw [Int.natCast_zero, __assoc_nil_nth.eq_4 _ _ _ _ (by simp), eo_eq_self (by simp), eo_ite_true]
      exact Option.some.inj h
    | succ i =>
      have hn : (↑(i + 1) : Int) ≠ 0 := by omega
      rw [__assoc_nil_nth.eq_5 _ _ _ (by simp) (by simp) (by simp)
        (fun _ _ _ _ he => hn (Term.Numeral.inj he)),
        __eo_l_1___assoc_nil_nth.eq_3 _ _ _ _ _ (by simp) (by simp), eo_eq_self (by simp), requires_true]
      change __assoc_nil_nth .__eo_List_cons (eoList vs) (.Numeral ((i + 1 : Nat) - 1 : Int)) = _
      rw [show ((i + 1 : Nat) - 1 : Int) = (i : Int) by omega, ih h]

end Telos.QuantBinderProof
