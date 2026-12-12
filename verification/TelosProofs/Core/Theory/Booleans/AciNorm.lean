import TelosProofs.Core.Template
import Telos.Core.Step.Static

/-!
# `aci_norm` steps are CPC steps

`aci_provesEq`: under `Aci.Ok`, Logos's checker accepts `[aci_norm (= n m)]`.

Logos's normal form of an application of an associative operator `op` with nil
`e` is read as a list of terms: its operands, flattened, without `e` (`A`), and
also without repetition for an idempotent operator (`N`). `chain l` is the
Eunoia list of `l`; the normal form is that list, its only element, or `e`
(`form`), marked `@@aci_sorted` for a commutative operator (`wrap`). Logos
compares two marked normal forms as multisets (`__eo_list_meq`).

The proof follows the program. Logos's list programs compute on lists
(`ListOp`, the facts about the nil they need); the normal form of a term whose
operands are not stuck is that of its operands (`nf_eq`); the program accepts
two terms whose operands are related as the operator's mode says, either way
round (`prog`); each operator meets these hypotheses on well-typed terms
(`inst`); and the operands of a node's translation are those of its leaves
(`A_leaves`).
-/

open Eo Smtm SmtEval

-- (the proofs are about Logos's own list constructors)
set_option linter.internalConstructors false

namespace Telos

namespace AciProof

/-! ## Logos's list programs -/

/-- The Eunoia list `(op x₁ (op x₂ … e))`. -/
def chain (op : UserOp) (e : Term) (l : List Term) : Term := eoRightAssocNil op e l

/-- `e` is the nil of the list operator `op`, as Logos's list programs see it. -/
structure ListOp (op : UserOp) (e : Term) : Prop where
  isNil : __eo_is_list_nil (.UOp op) e = .Boolean true
  notNil : ∀ g x y, __eo_is_list_nil (.UOp op) (.Apply (.Apply g x) y) = .Boolean false
  ne : e ≠ .Stuck
  notApp : ∀ g x y, e ≠ .Apply (.Apply g x) y

/-- `op` is `and` or `or`, with its unit. -/
structure IsOp (op : UserOp) (u : Bool) : Prop where
  isNil : __eo_is_list_nil (.UOp op) (.Boolean u) = .Boolean true
  notNil : ∀ g x y, __eo_is_list_nil (.UOp op) (.Apply (.Apply g x) y) = .Boolean false
  nil : ∀ T, T ≠ .Stuck → __eo_nil (.UOp op) T = .Boolean u

theorem IsOp.list {op : UserOp} {u : Bool} (h : IsOp op u) : ListOp op (.Boolean u) :=
  ⟨h.isNil, h.notNil, by simp, fun _ _ _ => by simp⟩

theorem isOp_and : IsOp .and true := by
  refine ⟨rfl, fun _ _ _ => rfl, fun T hT => ?_⟩
  cases T <;> first | rfl | exact absurd rfl hT

theorem isOp_or : IsOp .or false := by
  refine ⟨rfl, fun _ _ _ => rfl, fun T hT => ?_⟩
  cases T <;> first | rfl | exact absurd rfl hT

/-- `l` without repetition, as `__eo_list_setof`. -/
def setofL : List Term → List Term
  | [] => []
  | x :: l => x :: (setofL l).filter fun y => decide (y ≠ x)

/-- `l` without the first `z`, as `__eo_list_erase`. -/
def eraseL : List Term → Term → List Term
  | [], _ => []
  | x :: l, z => if x = z then l else x :: eraseL l z

theorem mem_setofL {l : List Term} {y : Term} : y ∈ setofL l ↔ y ∈ l := by
  induction l with
  | nil => simp [setofL]
  | cons x l ih =>
    simp only [setofL, List.mem_cons, List.mem_filter, ih, decide_eq_true_eq]
    by_cases h : y = x <;> simp [h]

theorem nodup_setofL (l : List Term) : (setofL l).Nodup := by
  induction l with
  | nil => simp [setofL]
  | cons x l ih =>
    simp only [setofL, List.nodup_cons, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2 rfl, ih.filter _⟩

theorem mk_apply {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) : __eo_mk_apply a b = .Apply a b := by
  unfold __eo_mk_apply
  split <;> simp_all

theorem eo_eq {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) : __eo_eq a b = .Boolean (decide (b = a)) := by
  unfold __eo_eq
  split <;> simp_all [native_teq]

theorem eo_ite_true (a b : Term) : __eo_ite (.Boolean true) a b = a := by simp [native_ite, native_teq]
theorem eo_ite_false (a b : Term) : __eo_ite (.Boolean false) a b = b := by simp [native_ite, native_teq]

theorem requires_true (a : Term) : __eo_requires (.Boolean true) (.Boolean true) a = a := by
  simp [__eo_requires, native_ite, native_teq, native_not]

variable {op : UserOp} {e : Term}

theorem chain_cons (x : Term) (l : List Term) :
    chain op e (x :: l) = .Apply (.Apply (.UOp op) x) (chain op e l) := rfl

theorem chain_ne (h : ListOp op e) (l : List Term) : chain op e l ≠ .Stuck := by
  cases l
  · exact h.ne
  · simp [chain, eoRightAssocNil, eoApp2]

theorem get_nil (h : ListOp op e) (l : List Term) : __eo_get_nil_rec (.UOp op) (chain op e l) = e := by
  induction l with
  | nil =>
    show __eo_get_nil_rec (.UOp op) e = e
    rw [__eo_get_nil_rec.eq_4 _ _ (by simp) h.ne (fun g x y he => h.notApp g x y he), h.isNil,
      requires_true]
  | cons x l ih =>
    show __eo_requires (.UOp op) (.UOp op) (__eo_get_nil_rec (.UOp op) (chain op e l)) = _
    rw [ih]; simp [__eo_requires, native_ite, native_teq, native_not]

theorem is_list (h : ListOp op e) (l : List Term) : __eo_is_list (.UOp op) (chain op e l) = .Boolean true := by
  have : __eo_is_list (.UOp op) (chain op e l) = __eo_is_ok (__eo_get_nil_rec (.UOp op) (chain op e l)) := by
    have hc := chain_ne h l
    unfold __eo_is_list
    split <;> simp_all
  rw [this, get_nil h]
  simp [__eo_is_ok, native_teq, native_not, h.ne]

theorem concat_rec (h : ListOp op e) (l r : List Term) :
    __eo_list_concat_rec (chain op e l) (chain op e r) = chain op e (l ++ r) := by
  induction l with
  | nil =>
    show __eo_list_concat_rec e (chain op e r) = chain op e r
    exact __eo_list_concat_rec.eq_4 _ _ h.ne (fun f x y he => h.notApp f x y he) (chain_ne h r)
  | cons x l ih =>
    have hr := chain_ne h r
    rw [chain_cons, List.cons_append, chain_cons, ← ih]
    have : __eo_list_concat_rec (.Apply (.Apply (.UOp op) x) (chain op e l)) (chain op e r) =
        __eo_mk_apply (.Apply (.UOp op) x) (__eo_list_concat_rec (chain op e l) (chain op e r)) := by
      rw [__eo_list_concat_rec]; exact hr
    rw [this, ih, mk_apply (by simp) (chain_ne h _)]

theorem erase_all_rec (h : ListOp op e) {z : Term} (hz : z ≠ .Stuck) (l : List Term)
    (hl : ∀ x ∈ l, x ≠ .Stuck) :
    __eo_list_erase_all_rec (chain op e l) z = chain op e (l.filter fun y => decide (y ≠ z)) := by
  induction l with
  | nil =>
    show __eo_list_erase_all_rec e z = e
    exact __eo_list_erase_all_rec.eq_4 _ _ h.ne (fun f x y he => h.notApp f x y he) hz
  | cons x l ih =>
    have hx := hl x (by simp)
    have : __eo_list_erase_all_rec (.Apply (.Apply (.UOp op) x) (chain op e l)) z =
        __eo_prepend_if (__eo_not (__eo_eq z x)) (.UOp op) x (__eo_list_erase_all_rec (chain op e l) z) := by
      rw [__eo_list_erase_all_rec]; exact hz
    rw [chain_cons, this, ih (fun y hy => hl y (by simp [hy])), eo_eq hz hx]
    have hc := chain_ne h (l.filter fun y => decide (y ≠ z))
    by_cases e' : x = z
    · subst e'
      rw [show __eo_not (.Boolean (decide (x = x))) = .Boolean false by simp [__eo_not, native_not],
        List.filter_cons_of_neg (by simp)]
      unfold __eo_prepend_if
      split <;> simp_all
    · rw [show __eo_not (.Boolean (decide (x = z))) = .Boolean true by simp [__eo_not, native_not, e'],
        List.filter_cons_of_pos (by simp [e']), chain_cons]
      unfold __eo_prepend_if
      split <;> simp_all

theorem setof_rec (h : ListOp op e) (l : List Term) (hl : ∀ x ∈ l, x ≠ .Stuck) :
    __eo_list_setof_rec (chain op e l) = chain op e (setofL l) := by
  induction l with
  | nil =>
    exact __eo_list_setof_rec.eq_3 _ h.ne (fun f x y he => h.notApp f x y he)
  | cons x l ih =>
    show __eo_mk_apply (.Apply (.UOp op) x) (__eo_list_erase_all_rec (__eo_list_setof_rec (chain op e l)) x) = _
    rw [ih (fun y hy => hl y (by simp [hy])), erase_all_rec h (hl x (by simp)) _
      (fun y hy => hl y (by simp [mem_setofL.mp hy])), mk_apply (by simp) (chain_ne h _)]
    rfl

theorem setof (h : ListOp op e) (l : List Term) (hl : ∀ x ∈ l, x ≠ .Stuck) :
    __eo_list_setof (.UOp op) (chain op e l) = chain op e (setofL l) := by
  rw [__eo_list_setof, is_list h, requires_true, setof_rec h l hl]

/-! ## Normal forms -/

/-- The operands of `t` for `op` with nil `e`, as `__get_ai_norm_rec`: those of
an application of `op`, flattened, without `e`, without repetition. -/
def N (op : UserOp) (e : Term) : Term → List Term
  | .Apply (.Apply g x) y =>
    if g = .UOp op then setofL (N op e x ++ N op e y)
    else [.Apply (.Apply g x) y]
  | t => if t = e then [] else [t]

/-- The operands of `t` for `op` with nil `e`, in order, as `__get_a_norm_rec`. -/
def A (op : UserOp) (e : Term) : Term → List Term
  | .Apply (.Apply g x) y =>
    if g = .UOp op then A op e x ++ A op e y
    else [.Apply (.Apply g x) y]
  | t => if t = e then [] else [t]

/-- No operand is stuck. -/
def Good (op : UserOp) : Term → Prop
  | .Apply (.Apply g x) y => g ≠ .Stuck ∧ (g = .UOp op → Good op x ∧ Good op y)
  | t => t ≠ .Stuck

theorem mem_N_A {z : Term} : ∀ t : Term, z ∈ N op e t ↔ z ∈ A op e t := by
  intro t
  fun_induction A op e t with
  | case1 x y ihx ihy => rw [N, ite_eq_left rfl, mem_setofL, List.mem_append, List.mem_append, ihx, ihy]
  | case2 g x y hg => rw [N, ite_eq_right hg]
  | case3 hn => rw [N.eq_2 _ _ _ hn]; simp
  | case4 t hn he => rw [N.eq_2 _ _ _ hn]; simp [he]

/-- An operand, as `__get_ai_norm_rec` makes it. -/
theorem leaf_ai (h : ListOp op e) {t : Term} (ht : t ≠ .Stuck) (he : t ≠ e) :
    __eo_l_1___get_ai_norm_rec (.UOp op) e t = chain op e [t] := by
  rw [__eo_l_1___get_ai_norm_rec.eq_4 _ _ _ (by simp) h.ne ht, eo_eq h.ne ht, decide_eq_false he,
    eo_ite_false, __eo_l_2___get_ai_norm_rec.eq_4 _ _ _ (by simp) h.ne ht]
  rfl

/-- An operand, as `__get_a_norm_rec` makes it. -/
theorem leaf_a (h : ListOp op e) {t : Term} (ht : t ≠ .Stuck) (he : t ≠ e) :
    __eo_l_1___get_a_norm_rec (.UOp op) e t = chain op e [t] := by
  rw [__eo_l_1___get_a_norm_rec.eq_4 _ _ _ (by simp) h.ne ht, eo_eq h.ne ht, decide_eq_false he,
    eo_ite_false, __eo_l_2___get_a_norm_rec.eq_4 _ _ _ (by simp) h.ne ht]
  rfl

/-- **Logos's normal form for an idempotent operator is the list of the operands.** -/
theorem rec_eq_ai (h : ListOp op e) : ∀ {t : Term}, Good op t →
    __get_ai_norm_rec (.UOp op) e t = chain op e (N op e t) ∧ ∀ x ∈ N op e t, x ≠ .Stuck := by
  intro t
  fun_induction N op e t with
  | case1 x y ihx ihy =>
    intro hg
    obtain ⟨hx, hy⟩ := hg.2 rfl
    obtain ⟨ex, nx⟩ := ihx hx
    obtain ⟨ey, ny⟩ := ihy hy
    have hs : ∀ z ∈ N op e x ++ N op e y, z ≠ Term.Stuck := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact nx z hz
      · exact ny z hz
    refine ⟨?_, fun z hz => hs z (mem_setofL.mp hz)⟩
    rw [__get_ai_norm_rec.eq_4 _ _ _ _ _ (by simp) h.ne, eo_eq (by simp) (by simp), decide_eq_true rfl,
      eo_ite_true, ex, ey, __eo_list_concat, get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl,
      requires_true, concat_rec h, setof h _ hs]
  | case2 g x y hne =>
    intro hg
    refine ⟨?_, by simp⟩
    rw [__get_ai_norm_rec.eq_4 _ _ _ _ _ (by simp) h.ne, eo_eq (by simp) hg.1, decide_eq_false hne,
      eo_ite_false]
    exact leaf_ai h (by simp) (fun he => h.notApp g x y he.symm)
  | case3 hn =>
    intro _
    rw [__get_ai_norm_rec.eq_5 _ _ _ (by simp) h.ne h.ne (fun g x y he => hn g x y he)]
    refine ⟨?_, by simp⟩
    rw [__eo_l_1___get_ai_norm_rec.eq_4 _ _ _ (by simp) h.ne h.ne, eo_eq h.ne h.ne, decide_eq_true rfl,
      eo_ite_true]
    rfl
  | case4 t hn he =>
    intro hg
    have hs : t ≠ .Stuck := by
      unfold Good at hg
      split at hg
      · rename_i g x y; exact absurd rfl (hn g x y)
      · exact hg
    rw [__get_ai_norm_rec.eq_5 _ _ _ (by simp) h.ne hs (fun g x y he => hn g x y he)]
    exact ⟨leaf_ai h hs he, by simpa using hs⟩

/-- **Logos's normal form for an associative operator is the list of the operands.** -/
theorem rec_eq_a (h : ListOp op e) : ∀ {t : Term}, Good op t →
    __get_a_norm_rec (.UOp op) e t = chain op e (A op e t) ∧ ∀ x ∈ A op e t, x ≠ .Stuck := by
  intro t
  fun_induction A op e t with
  | case1 x y ihx ihy =>
    intro hg
    obtain ⟨hx, hy⟩ := hg.2 rfl
    obtain ⟨ex, nx⟩ := ihx hx
    obtain ⟨ey, ny⟩ := ihy hy
    refine ⟨?_, fun z hz => ?_⟩
    · rw [__get_a_norm_rec.eq_4 _ _ _ _ _ (by simp) h.ne, eo_eq (by simp) (by simp), decide_eq_true rfl,
        eo_ite_true, ex, ey, __eo_list_concat, get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl,
        requires_true, concat_rec h]
    · rcases List.mem_append.mp hz with hz | hz
      · exact nx z hz
      · exact ny z hz
  | case2 g x y hne =>
    intro hg
    refine ⟨?_, by simp⟩
    rw [__get_a_norm_rec.eq_4 _ _ _ _ _ (by simp) h.ne, eo_eq (by simp) hg.1, decide_eq_false hne,
      eo_ite_false]
    exact leaf_a h (by simp) (fun he => h.notApp g x y he.symm)
  | case3 hn =>
    intro _
    rw [__get_a_norm_rec.eq_5 _ _ _ (by simp) h.ne h.ne (fun g x y he => hn g x y he)]
    refine ⟨?_, by simp⟩
    rw [__eo_l_1___get_a_norm_rec.eq_4 _ _ _ (by simp) h.ne h.ne, eo_eq h.ne h.ne, decide_eq_true rfl,
      eo_ite_true]
    rfl
  | case4 t hn he =>
    intro hg
    have hs : t ≠ .Stuck := by
      unfold Good at hg
      split at hg
      · rename_i g x y; exact absurd rfl (hn g x y)
      · exact hg
    rw [__get_a_norm_rec.eq_5 _ _ _ (by simp) h.ne hs (fun g x y he => hn g x y he)]
    exact ⟨leaf_a h hs he, by simpa using hs⟩

/-- The normal form of an operand list: the nil, the operand, or the list. -/
def form (op : UserOp) (e : Term) : List Term → Term
  | [x] => x
  | l => chain op e l

theorem form_ne (h : ListOp op e) {l : List Term} (hl : ∀ x ∈ l, x ≠ .Stuck) : form op e l ≠ .Stuck := by
  unfold form
  split
  · exact hl _ (by simp)
  · exact chain_ne h _

theorem singleton_elim (h : ListOp op e) (l : List Term) :
    __eo_list_singleton_elim (.UOp op) (chain op e l) = form op e l := by
  rw [__eo_list_singleton_elim, is_list h, requires_true]
  match l with
  | [] => exact __eo_list_singleton_elim_2.eq_3 _ h.ne (fun f x y he => h.notApp f x y he)
  | [x] =>
    show __eo_ite (__eo_is_list_nil (.UOp op) e) x _ = _
    rw [h.isNil, eo_ite_true]; rfl
  | x :: y :: l =>
    show __eo_ite (__eo_is_list_nil (.UOp op) (.Apply (.Apply (.UOp op) y) (chain op e l))) x _ = _
    rw [h.notNil, eo_ite_false]; rfl

theorem get_ai (h : ListOp op e) {x y : Term} (hg : Good op (.Apply (.Apply (.UOp op) x) y))
    (ht : __eo_nil (.UOp op) (__eo_typeof (.Apply (.Apply (.UOp op) x) y)) = e) :
    __get_ai_norm (.Apply (.Apply (.UOp op) x) y) = form op e (N op e (.Apply (.Apply (.UOp op) x) y)) := by
  rw [__get_ai_norm, ht, (rec_eq_ai h hg).1, singleton_elim h]

theorem get_a (h : ListOp op e) {x y : Term} (hg : Good op (.Apply (.Apply (.UOp op) x) y))
    (ht : __eo_nil (.UOp op) (__eo_typeof (.Apply (.Apply (.UOp op) x) y)) = e) :
    __get_a_norm (.Apply (.Apply (.UOp op) x) y) = form op e (A op e (.Apply (.Apply (.UOp op) x) y)) := by
  rw [__get_a_norm, ht, (rec_eq_a h hg).1, singleton_elim h]

/-! ## Comparing normal forms -/

theorem eoList_ne (l : List Term) : eoList l ≠ .Stuck := by cases l <;> simp [eoList]

theorem get_elements (h : ListOp op e) (l : List Term) (hl : ∀ x ∈ l, x ≠ .Stuck) :
    __eo_get_elements_rec (chain op e l) = eoList l := by
  induction l with
  | nil => exact __eo_get_elements_rec.eq_3 _ h.ne (fun f x y he => h.notApp f x y he)
  | cons x l ih =>
    show __eo_mk_apply (.Apply .__eo_List_cons x) (__eo_get_elements_rec (chain op e l)) = _
    rw [ih (fun y hy => hl y (by simp [hy])), mk_apply (by simp) (eoList_ne l)]
    rfl

theorem eoList_inj : ∀ {l r : List Term}, eoList l = eoList r → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eoList] at h
  | _ :: _, [], h => by simp [eoList] at h
  | a :: l, b :: r, h => by
    simp only [eoList, Term.Apply.injEq, true_and] at h
    rw [h.1, eoList_inj h.2]

theorem erase_rec {z : Term} (hz : z ≠ .Stuck) (l : List Term) (hl : ∀ x ∈ l, x ≠ .Stuck) :
    __eo_list_erase_rec (eoList l) z = eoList (eraseL l z) := by
  induction l with
  | nil =>
    show __eo_list_erase_rec .__eo_List_nil z = _
    unfold __eo_list_erase_rec
    split <;> simp_all [eraseL, eoList]
  | cons x l ih =>
    have : __eo_list_erase_rec (.Apply (.Apply .__eo_List_cons x) (eoList l)) z =
        __eo_ite (__eo_eq x z) (eoList l) (__eo_mk_apply (.Apply .__eo_List_cons x) (__eo_list_erase_rec (eoList l) z)) := by
      rw [__eo_list_erase_rec]; exact hz
    rw [eoList, this, eo_eq (hl x (by simp)) hz, ih (fun y hy => hl y (by simp [hy])), eraseL]
    by_cases e : x = z
    · rw [decide_eq_true e.symm, eo_ite_true, ite_eq_left e]
    · rw [decide_eq_false (Ne.symm e), eo_ite_false, ite_eq_right e, mk_apply (by simp) (eoList_ne _)]
      rfl

theorem eraseL_eq (l : List Term) (z : Term) : eraseL l z = l.erase z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [eraseL, List.erase_cons, ih]
    by_cases e : x = z <;> simp [e]

theorem length_eraseL {l : List Term} {z : Term} (h : z ∈ l) : (eraseL l z).length + 1 = l.length := by
  rw [eraseL_eq, List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

theorem of_mem_eraseL {l : List Term} {y z : Term} (h : y ∈ eraseL l z) : y ∈ l := by
  rw [eraseL_eq] at h
  exact List.mem_of_mem_erase h

/-- `__eo_list_minclude_rec` holds when `ys` is a sub-multiset of `xs`. -/
theorem minclude (ys : List Term) : ∀ xs : List Term, (∀ x ∈ xs, x ≠ .Stuck) → ys.Subperm xs →
    __eo_list_minclude_rec (eoList xs) (eoList ys) (.Boolean true) = .Boolean true := by
  induction ys with
  | nil =>
    intro xs _ _
    have := eoList_ne xs
    show __eo_list_minclude_rec (eoList xs) .__eo_List_nil (.Boolean true) = _
    rw [__eo_list_minclude_rec]; exact this
  | cons y ys ih =>
    intro xs hx hs
    have hy : y ∈ xs := hs.subset (by simp)
    have hyS := hx y hy
    have hrw : __eo_list_minclude_rec (eoList xs) (.Apply (.Apply .__eo_List_cons y) (eoList ys)) (.Boolean true) =
        __eo_list_minclude_rec (__eo_list_erase_rec (eoList xs) y) (eoList ys)
          (__eo_not (__eo_eq (__eo_list_erase_rec (eoList xs) y) (eoList xs))) := by
      rw [__eo_list_minclude_rec]; exact eoList_ne xs
    rw [eoList, hrw, erase_rec hyS xs hx, eo_eq (eoList_ne _) (eoList_ne _)]
    have hne : eoList xs ≠ eoList (eraseL xs y) := by
      intro e
      have e := congrArg List.length (eoList_inj e)
      have := length_eraseL hy
      omega
    rw [decide_eq_false hne, show __eo_not (.Boolean false) = .Boolean true from rfl]
    refine ih _ (fun x h => hx x (of_mem_eraseL h)) ?_
    rw [eraseL_eq]
    simpa using hs.erase y

theorem meq (h : ListOp op e) {l r : List Term} (hl : ∀ x ∈ l, x ≠ .Stuck) (hp : l.Perm r) :
    __eo_list_meq (.UOp op) (chain op e l) (chain op e r) = .Boolean true := by
  have hr : ∀ x ∈ r, x ≠ Term.Stuck := fun x hx => hl x (hp.mem_iff.mpr hx)
  simp only [__eo_list_meq]
  rw [is_list h, is_list h, requires_true, requires_true, get_elements h l hl, get_elements h r hr,
    minclude r l hl hp.symm.subperm, minclude l r hr hp.subperm,
    get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl, requires_true]
  rfl

/-- `@@aci_sorted f t`. -/
def sorted (op : UserOp) (t : Term) : Term := .Apply (.Apply (.UOp ._at__at_aci_sorted) (.UOp op)) t

/-- A term not marked `@@aci_sorted`. -/
def NotSorted (b : Term) : Prop := ∀ f t, b ≠ .Apply (.Apply (.UOp ._at__at_aci_sorted) f) t

/-- A normal form that `__aci_norm_eq` compares without getting stuck: it is
not stuck, nor is the term it marks. -/
def OkNF (X : Term) : Prop :=
  X ≠ .Stuck ∧ ∀ f t, X = .Apply (.Apply (.UOp ._at__at_aci_sorted) f) t → t ≠ .Stuck

theorem norm_eq_self {X : Term} (hX : X ≠ .Stuck) : __aci_norm_eq X X = .Boolean true := by
  rw [__aci_norm_eq.eq_3 _ _ hX hX, eo_eq hX hX, decide_eq_true rfl, eo_ite_true]

/-- The comparison of `@@aci_sorted f t` with `b`, which is `true` if `t` is
`b`, and not stuck. -/
theorem norm_eq_val {t b : Term} (ht : t ≠ .Stuck) (hb : b ≠ .Stuck) :
    __aci_norm_eq (sorted op t) b =
      if b = sorted op t ∨ b = t then .Boolean true else __eo_l_2___aci_norm_eq (sorted op t) b := by
  rw [__aci_norm_eq.eq_3 _ _ (by simp [sorted]) hb, eo_eq (by simp [sorted]) hb,
    sorted, __eo_l_1___aci_norm_eq.eq_3 _ _ _ hb, eo_eq ht hb, ← sorted]
  by_cases e₁ : b = sorted op t
  · rw [decide_eq_true e₁, eo_ite_true, ite_eq_left (.inl e₁)]
  · rw [decide_eq_false e₁, eo_ite_false]
    by_cases e₂ : b = t
    · rw [decide_eq_true e₂, eo_ite_true, ite_eq_left (.inr e₂)]
    · rw [decide_eq_false e₂, eo_ite_false, ite_eq_right (by simp [e₁, e₂])]

/-- Against a term that is not marked, the comparison is `true` or `false`. -/
theorem norm_eq_bool {X b : Term} (hX : OkNF X) (hb : b ≠ .Stuck) (hn : NotSorted b) :
    ∃ c, __aci_norm_eq X b = .Boolean c := by
  have h2 : ∀ Y, Y ≠ .Stuck → __eo_l_2___aci_norm_eq Y b = .Boolean false := fun Y hY => by
    rw [__eo_l_2___aci_norm_eq.eq_4 _ _ hY hb (fun _ _ f s _ hs => hn f s hs),
      __eo_l_3___aci_norm_eq.eq_3 _ _ hY hb]
  rw [__aci_norm_eq.eq_3 _ _ hX.1 hb, eo_eq hX.1 hb]
  by_cases e₁ : b = X
  · exact ⟨true, by rw [decide_eq_true e₁, eo_ite_true]⟩
  rw [decide_eq_false e₁, eo_ite_false]
  by_cases hs : ∃ f t, X = .Apply (.Apply (.UOp ._at__at_aci_sorted) f) t
  · obtain ⟨f, t, rfl⟩ := hs
    have ht := hX.2 f t rfl
    rw [__eo_l_1___aci_norm_eq.eq_3 _ _ _ hb, eo_eq ht hb]
    by_cases e₂ : b = t
    · exact ⟨true, by rw [decide_eq_true e₂, eo_ite_true]⟩
    · exact ⟨false, by rw [decide_eq_false e₂, eo_ite_false, h2 _ hX.1]⟩
  · refine ⟨false, ?_⟩
    rw [__eo_l_1___aci_norm_eq.eq_4 _ _ hX.1 (fun f t he => hs ⟨f, t, he⟩) hb, h2 _ hX.1]

/-- The comparison of the normal forms of two terms whose operands are the same
multiset. -/
theorem norm_eq_sorted (h : ListOp op e) {l r : List Term} (hl : ∀ x ∈ l, x ≠ .Stuck) (hp : l.Perm r) :
    __aci_norm_eq (sorted op (form op e l)) (sorted op (form op e r)) = .Boolean true := by
  rw [norm_eq_val (form_ne h hl) (by simp [sorted])]
  split
  · rfl
  rename_i hne
  -- lists of at most one operand are equal
  have hform : form op e l = chain op e l ∧ form op e r = chain op e r := by
    match l, r, hp with
    | [], r, hp =>
      rw [List.nil_perm] at hp; subst hp; exact ⟨rfl, rfl⟩
    | [x], r, hp =>
      rw [List.singleton_perm] at hp; subst hp
      exact absurd (Or.inl rfl) hne
    | x :: y :: l, r, hp =>
      have := hp.length_eq
      match r, this with
      | x' :: y' :: r, _ => exact ⟨rfl, rfl⟩
  rw [hform.1, hform.2]
  simp only [sorted]
  rw [__eo_l_2___aci_norm_eq.eq_3, eo_eq (by simp) (by simp), decide_eq_true rfl,
    eo_ite_true, meq h hl hp]

/-! ## The program -/

open Aci (Mode)

/-- The operands Logos compares in the mode `md`. -/
def P (op : UserOp) (e : Term) : Mode → Term → List Term
  | .set => N op e
  | .bag | .list => A op e

/-- The normal form of the operands, marked for a commutative operator. -/
def wrap (op : UserOp) : Mode → Term → Term
  | .set | .bag => sorted op
  | .list => id

/-- Operands that Logos finds the same, in the mode `md`. -/
def Rel : Mode → List Term → List Term → Prop
  | .set, l, r => ∀ z, z ∈ l ↔ z ∈ r
  | .bag, l, r => l.Perm r
  | .list, l, r => l = r

/-- Logos's normal form of `t` is that of its operands, none of which is stuck
or marked. -/
structure NF (op : UserOp) (e : Term) (md : Mode) (t : Term) : Prop where
  form : __get_aci_normal_form t = wrap op md (form op e (P op e md t))
  ne : ∀ z ∈ P op e md t, z ≠ .Stuck
  ns : ∀ z ∈ P op e md t, NotSorted z

theorem nodup_P {md : Mode} (hmd : md = .set) (x y : Term) :
    (P op e md (.Apply (.Apply (.UOp op) x) y)).Nodup := by
  subst hmd
  show (N op e _).Nodup
  rw [N, ite_eq_left rfl]; exact nodup_setofL _

theorem P_other (h : ListOp op e) (md : Mode) {b : Term} (hb : ∀ x y, b ≠ .Apply (.Apply (.UOp op) x) y) :
    P op e md b = if b = e then [] else [b] := by
  have : N op e b = (if b = e then [] else [b]) ∧ A op e b = (if b = e then [] else [b]) := by
    by_cases happ : ∃ g x y, b = .Apply (.Apply g x) y
    · obtain ⟨g, x, y, rfl⟩ := happ
      have hg : g ≠ .UOp op := by rintro rfl; exact hb x y rfl
      rw [N, A, ite_eq_right hg, ite_eq_right hg, ite_eq_right (fun he => h.notApp g x y he.symm)]
      exact ⟨rfl, rfl⟩
    · have hn : ∀ g x y, b = .Apply (.Apply g x) y → False := fun g x y he => happ ⟨g, x, y, he⟩
      exact ⟨N.eq_2 _ _ _ hn, A.eq_2 _ _ _ hn⟩
  cases md <;> simp [P, this]

theorem form_notSorted (h : ListOp op e) (hop : op ≠ ._at__at_aci_sorted) {l : List Term}
    (hs : ∀ z ∈ l, NotSorted z) : NotSorted (form op e l) := by
  intro f t he
  match l, hs, he with
  | [x], hs, he => exact hs x (by simp) f t he
  | [], _, he => exact h.notApp _ _ _ he
  | x :: y :: l, _, he =>
    simp only [form, chain, eoRightAssocNil, eoApp2, Term.Apply.injEq, Term.UOp.injEq] at he
    exact hop he.1.1

theorem okNF_wrap (h : ListOp op e) (hop : op ≠ ._at__at_aci_sorted) (md : Mode) {l : List Term}
    (hl : ∀ z ∈ l, z ≠ .Stuck) (hs : ∀ z ∈ l, NotSorted z) : OkNF (wrap op md (form op e l)) := by
  cases md
  all_goals first
    | exact ⟨by simp [wrap, sorted], fun f t he => by
        simp only [wrap, sorted, Term.Apply.injEq] at he; rw [← he.2]; exact form_ne h hl⟩
    | exact ⟨form_ne h hl, fun f t he => absurd he (form_notSorted h hop hs f t)⟩

theorem rel_symm {md : Mode} {l r : List Term} (h : Rel md l r) : Rel md r l := by
  cases md
  · exact fun z => (h z).symm
  · exact List.Perm.symm h
  · exact Eq.symm h

/-- Two applications of `op` with related operands have normal forms that
`__aci_norm_eq` finds equal. -/
theorem norm_eq_rel (h : ListOp op e) {md : Mode} {x y x' y' : Term}
    (ha : NF op e md (.Apply (.Apply (.UOp op) x) y)) (hb : NF op e md (.Apply (.Apply (.UOp op) x') y'))
    (hrel : Rel md (P op e md (.Apply (.Apply (.UOp op) x) y)) (P op e md (.Apply (.Apply (.UOp op) x') y'))) :
    __aci_norm_eq (wrap op md (form op e (P op e md (.Apply (.Apply (.UOp op) x) y))))
      (wrap op md (form op e (P op e md (.Apply (.Apply (.UOp op) x') y')))) = .Boolean true := by
  cases md with
  | set =>
    exact norm_eq_sorted h ha.ne ((List.perm_ext_iff_of_nodup (nodup_P rfl x y) (nodup_P rfl x' y')).mpr hrel)
  | bag => exact norm_eq_sorted h ha.ne hrel
  | list =>
    show __aci_norm_eq (form op e _) (form op e _) = _
    have hrel : A op e _ = A op e _ := hrel
    simp only [P] at hrel ⊢
    rw [hrel]; exact norm_eq_self (form_ne h (hrel ▸ ha.ne))

/-- The operands of a term related to those of an application of `op` when the
term is not one: it is its only operand, or the nil. -/
theorem form_other (h : ListOp op e) {md : Mode} {x y b : Term}
    (hbo : ∀ x' y', b ≠ .Apply (.Apply (.UOp op) x') y')
    (hrel : Rel md (P op e md (.Apply (.Apply (.UOp op) x) y)) (P op e md b)) :
    form op e (P op e md (.Apply (.Apply (.UOp op) x) y)) = b := by
  rw [P_other h md hbo] at hrel
  generalize hl : P op e md (.Apply (.Apply (.UOp op) x) y) = l at hrel
  have hl' : l = if b = e then [] else [b] := by
    cases md with
    | set =>
      have hn : l.Nodup := hl ▸ nodup_P rfl x y
      have hp := (List.perm_ext_iff_of_nodup hn (by split <;> simp)).mpr hrel
      split at hp
      · exact (List.perm_nil.mp hp).trans (by simp_all)
      · rw [List.perm_singleton] at hp; simp_all
    | bag =>
      have hrel : l.Perm (if b = e then [] else [b]) := hrel
      split at hrel
      · exact (List.perm_nil.mp hrel).trans (by simp_all)
      · rw [List.perm_singleton] at hrel; simp_all
    | list => exact hrel
  rw [hl']
  split
  · rename_i he; rw [he]; rfl
  · rfl

/-- **`aci_norm` accepts an application of `op` and a term with related
operands, either way round.** The other way round, Logos also computes the
normal form of the term first, which must not be stuck. -/
theorem prog (h : ListOp op e) (hop : op ≠ ._at__at_aci_sorted) {md : Mode} {x y b : Term}
    (ha : NF op e md (.Apply (.Apply (.UOp op) x) y)) (hb : b ≠ .Stuck) (hbs : NotSorted b)
    (hbn : ∀ x' y', b = .Apply (.Apply (.UOp op) x') y' → NF op e md b)
    (hrel : Rel md (P op e md (.Apply (.Apply (.UOp op) x) y)) (P op e md b)) :
    __eo_prog_aci_norm (eoApp2 UserOp.eq (.Apply (.Apply (.UOp op) x) y) b) =
        eoApp2 UserOp.eq (.Apply (.Apply (.UOp op) x) y) b ∧
      (OkNF (__get_aci_normal_form b) →
        __eo_prog_aci_norm (eoApp2 UserOp.eq b (.Apply (.Apply (.UOp op) x) y)) =
          eoApp2 UserOp.eq b (.Apply (.Apply (.UOp op) x) y)) := by
  generalize ha' : Term.Apply (.Apply (.UOp op) x) y = a at *
  have hsA : NotSorted a := by
    intro f t he; rw [← ha'] at he; simp only [Term.Apply.injEq, Term.UOp.injEq] at he; exact hop he.1.1
  have haS : a ≠ .Stuck := by rw [← ha']; simp
  have hokA : OkNF (wrap op md (form op e (P op e md a))) := okNF_wrap h hop md ha.ne ha.ns
  have unfold_prog : ∀ s t : Term, __eo_prog_aci_norm (eoApp2 UserOp.eq s t) =
      __eo_requires (__eo_ite (__aci_norm_eq (__get_aci_normal_form s) t) (.Boolean true)
        (__eo_ite (__aci_norm_eq (__get_aci_normal_form t) s) (.Boolean true)
          (__aci_norm_eq (__get_aci_normal_form s) (__get_aci_normal_form t)))) (.Boolean true)
        (eoApp2 UserOp.eq s t) := fun _ _ => rfl
  rw [unfold_prog, unfold_prog, ha.form]
  by_cases hbo : ∃ x' y', b = .Apply (.Apply (.UOp op) x') y'
  · obtain ⟨x', y', rfl⟩ := hbo
    have hbN := hbn x' y' rfl
    have hokB : OkNF (wrap op md (form op e (P op e md _))) := okNF_wrap h hop md hbN.ne hbN.ns
    subst ha'
    rw [hbN.form]
    obtain ⟨c₁, e₁⟩ := norm_eq_bool hokA hb hbs
    obtain ⟨c₂, e₂⟩ := norm_eq_bool hokB haS hsA
    rw [e₁, e₂, norm_eq_rel h ha hbN hrel, norm_eq_rel h hbN ha (rel_symm hrel)]
    refine ⟨?_, fun _ => ?_⟩ <;> cases c₁ <;> cases c₂ <;>
      simp only [eo_ite_true, eo_ite_false, requires_true]
  · have hbo' : ∀ x' y', b ≠ .Apply (.Apply (.UOp op) x') y' := fun x' y' he => hbo ⟨x', y', he⟩
    subst ha'
    rw [form_other h hbo' hrel]
    have h₁ : __aci_norm_eq (wrap op md b) b = .Boolean true := by
      cases md
      · rw [wrap, norm_eq_val hb hb, ite_eq_left (.inr rfl)]
      · rw [wrap, norm_eq_val hb hb, ite_eq_left (.inr rfl)]
      · exact norm_eq_self hb
    refine ⟨by rw [h₁, eo_ite_true, requires_true], fun hokB => ?_⟩
    obtain ⟨c, ec⟩ := norm_eq_bool hokB haS hsA
    rw [ec, h₁]
    cases c <;> simp only [eo_ite_true, eo_ite_false, requires_true]

/-! ## Typing -/

open Node (termTy)

theorem ty_stuck : termTy .Stuck = .None := by
  unfold Node.termTy
  rw [show __eo_to_smt Term.Stuck = SmtTerm.None from rfl, __smtx_typeof.eq_def]

theorem ty_stuck_app (x y : Term) : termTy (.Apply (.Apply .Stuck x) y) = .None := by
  unfold Node.termTy
  rw [show __eo_to_smt (.Apply (.Apply .Stuck x) y) =
    SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt x)) (__eo_to_smt y) from rfl]
  rw [__smtx_typeof.eq_def]
  dsimp only
  rw [__smtx_typeof.eq_def (SmtTerm.Apply SmtTerm.None _)]
  dsimp only
  rw [__smtx_typeof.eq_def SmtTerm.None]
  rfl

theorem ty_sorted (g x : Term) : termTy (.Apply (.Apply (.UOp ._at__at_aci_sorted) g) x) = .None := by
  unfold Node.termTy
  rw [show __eo_to_smt (.Apply (.Apply (.UOp ._at__at_aci_sorted) g) x) =
    SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt g)) (__eo_to_smt x) from rfl]
  rw [__smtx_typeof.eq_def]
  dsimp only
  rw [__smtx_typeof.eq_def (SmtTerm.Apply SmtTerm.None _)]
  dsimp only
  rw [__smtx_typeof.eq_def SmtTerm.None]
  rfl

theorem ne_of_ty {t : Term} (h : termTy t ≠ .None) : t ≠ .Stuck := by
  rintro rfl; exact h ty_stuck

theorem notSorted_of_ty {t : Term} (h : termTy t ≠ .None) : NotSorted t := by
  rintro f x rfl; exact h (ty_sorted f x)

/-! ## The operators -/

/-- The operators that `aci_norm` normalizes. -/
def aciOps : List UserOp :=
  [.and, .or, .re_union, .re_inter, .bvand, .bvor, .bvxor, .str_concat, .re_concat, .concat]

/-- How `aci_norm` compares the operands of `op`. -/
def modeOf : UserOp → Mode
  | .bvxor => .bag
  | .str_concat | .re_concat | .concat => .list
  | _ => .set

/-- The nil of `op` for operands of type `T`. -/
def eOf : UserOp → SmtType → Term
  | .and, _ => .Boolean true
  | .or, _ => .Boolean false
  | .re_union, _ => .UOp .re_none
  | .re_inter, _ => .UOp .re_all
  | .re_concat, _ => .Apply (.UOp .str_to_re) (.String [])
  | op, T => typedNilOfType op T

/-- The operands of `op` for terms of type `T`: those of type `T`, or of any
width for `concat`. -/
def ROf : UserOp → SmtType → Term → Prop
  | .concat, _, t => ∃ v, termTy t = .BitVec v
  | _, T, t => termTy t = T

/-- The types on which Logos's normal forms are not stuck: bit-vectors of fewer
than `2^32` bits, and sequences whose type translates back. -/
def GoodTy (T : SmtType) : Prop :=
  (∀ w, T = .BitVec w → w < 4294967296) ∧
    ∀ E, T = .Seq E → E ≠ .Char → __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E

/-- Logos's normal form of an application of `op`. -/
def nfOf (op : UserOp) : Mode → Term → Term
  | .set, t => __eo_mk_apply (.Apply (.UOp ._at__at_aci_sorted) (.UOp op)) (__get_ai_norm t)
  | .bag, t => __eo_mk_apply (.Apply (.UOp ._at__at_aci_sorted) (.UOp op)) (__get_a_norm t)
  | .list, t => __get_a_norm t

/-- What the proof needs of an operator `op` with nil `e` on operands `R`. -/
structure Inst (op : UserOp) (md : Mode) (e : Term) (R : Term → Prop) : Prop where
  list : ListOp op e
  hop : op ≠ ._at__at_aci_sorted
  inv : ∀ x y, R (.Apply (.Apply (.UOp op) x) y) → R x ∧ R y
  ty : ∀ t, R t → termTy t ≠ .None
  nil : ∀ t, R t → __eo_nil (.UOp op) (__eo_typeof t) = e
  nf : ∀ x y, __get_aci_normal_form (.Apply (.Apply (.UOp op) x) y) = nfOf op md (.Apply (.Apply (.UOp op) x) y)

section
variable {op : UserOp} {md : Mode} {e : Term} {R : Term → Prop}

theorem Inst.good (I : Inst op md e R) : ∀ t, R t → Good op t := by
  intro t
  fun_induction Good op t with
  | case1 g x y ihx ihy =>
    intro h
    refine ⟨?_, ?_⟩
    · rintro rfl; exact I.ty _ h (ty_stuck_app x y)
    · rintro rfl
      obtain ⟨hx, hy⟩ := I.inv x y h
      exact ⟨ihx hx, ihy hy⟩
  | case2 t _ => intro h; exact ne_of_ty (I.ty t h)

theorem Inst.typed (I : Inst op md e R) : ∀ t, R t → ∀ z ∈ A op e t, termTy z ≠ .None := by
  intro t
  fun_induction A op e t with
  | case1 x y ihx ihy =>
    intro h z hz
    obtain ⟨hx, hy⟩ := I.inv x y h
    rcases List.mem_append.mp hz with hz | hz
    · exact ihx hx z hz
    · exact ihy hy z hz
  | case2 g x y _ =>
    intro h z hz
    rw [List.mem_singleton] at hz; subst hz; exact I.ty _ h
  | case3 _ => intro _ z hz; simp at hz
  | case4 t _ _ =>
    intro h z hz
    rw [List.mem_singleton] at hz; subst hz; exact I.ty _ h

/-- **The normal form of a well-typed application.** -/
theorem Inst.nfOk (I : Inst op md e R) {x y : Term} (h : R (.Apply (.Apply (.UOp op) x) y)) :
    NF op e md (.Apply (.Apply (.UOp op) x) y) := by
  have hg := I.good _ h
  have hty := I.typed _ h
  have hA := (rec_eq_a I.list hg).2
  have hN := (rec_eq_ai I.list hg).2
  have ne : ∀ z ∈ P op e md (.Apply (.Apply (.UOp op) x) y), z ≠ .Stuck := by
    cases md
    · exact hN
    · exact hA
    · exact hA
  have hP : ∀ z ∈ P op e md (.Apply (.Apply (.UOp op) x) y), termTy z ≠ .None := by
    intro z hz
    cases md
    · exact hty z ((mem_N_A _).mp hz)
    · exact hty z hz
    · exact hty z hz
  refine ⟨?_, ne, fun z hz => notSorted_of_ty (hP z hz)⟩
  rw [I.nf]
  cases md
  · rw [nfOf, get_ai I.list hg (I.nil _ h), mk_apply (by simp) (form_ne I.list hN)]; rfl
  · rw [nfOf, get_a I.list hg (I.nil _ h), mk_apply (by simp) (form_ne I.list hA)]; rfl
  · rw [nfOf, get_a I.list hg (I.nil _ h)]; rfl

theorem Inst.okNF (I : Inst op md e R) {x y : Term} (h : R (.Apply (.Apply (.UOp op) x) y)) :
    OkNF (__get_aci_normal_form (.Apply (.Apply (.UOp op) x) y)) := by
  have N := I.nfOk h
  rw [N.form]
  exact okNF_wrap I.list I.hop md N.ne N.ns

end

/-! ### Types of applications -/

theorem boolTy2_inv {T U : SmtType} (h : boolTy2 T U ≠ .None) : T = .Bool ∧ U = .Bool := by
  unfold boolTy2 at h
  by_cases h1 : T = .Bool <;> by_cases h2 : U = .Bool <;> simp_all [native_ite, native_Teq]

theorem reTy2_inv {T U : SmtType} (h : reTy2 T U ≠ .None) : T = .RegLan ∧ U = .RegLan := by
  unfold reTy2 at h
  by_cases h1 : T = .RegLan <;> by_cases h2 : U = .RegLan <;> simp_all [native_ite, native_Teq]

theorem bvTy2_inv {T U : SmtType} (h : __smtx_typeof_bv_op_2 T U ≠ .None) :
    ∃ w, T = .BitVec w ∧ U = .BitVec w ∧ __smtx_typeof_bv_op_2 T U = .BitVec w := by
  unfold __smtx_typeof_bv_op_2 at h ⊢
  split at h
  · rename_i a b
    by_cases e : a = b
    · subst e; exact ⟨a, rfl, rfl, by simp [native_ite, native_nateq]⟩
    · simp [native_ite, native_nateq, e] at h
  · exact absurd rfl h

theorem concatTy_inv {T U : SmtType} (h : __smtx_typeof_concat T U ≠ .None) :
    (∃ a, T = .BitVec a) ∧ (∃ b, U = .BitVec b) := by
  unfold __smtx_typeof_concat at h
  split at h
  · exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · exact absurd rfl h

theorem seqTy2_inv {T U : SmtType} (h : __smtx_typeof_seq_op_2 T U ≠ .None) :
    ∃ E, T = .Seq E ∧ U = .Seq E ∧ __smtx_typeof_seq_op_2 T U = .Seq E := by
  unfold __smtx_typeof_seq_op_2 at h ⊢
  split at h
  · rename_i a b
    by_cases e : a = b
    · subst e; exact ⟨a, rfl, rfl, by simp [native_ite, native_Teq]⟩
    · simp [native_ite, native_Teq, e] at h
  · exact absurd rfl h

/-- A type rule whose operands have the type of the result. -/
def Same (f : SmtType → SmtType → SmtType) : Prop := ∀ T U, f T U ≠ .None → T = f T U ∧ U = f T U

theorem same_bool : Same boolTy2 := fun _ _ h => by
  obtain ⟨rfl, rfl⟩ := boolTy2_inv h; exact ⟨rfl, rfl⟩

theorem same_re : Same reTy2 := fun _ _ h => by
  obtain ⟨rfl, rfl⟩ := reTy2_inv h; exact ⟨rfl, rfl⟩

theorem same_bv : Same __smtx_typeof_bv_op_2 := fun _ _ h => by
  obtain ⟨w, rfl, rfl, e⟩ := bvTy2_inv h; rw [e]; exact ⟨rfl, rfl⟩

theorem same_seq : Same __smtx_typeof_seq_op_2 := fun _ _ h => by
  obtain ⟨E, rfl, rfl, e⟩ := seqTy2_inv h; rw [e]; exact ⟨rfl, rfl⟩

theorem same_inv {f : SmtType → SmtType → SmtType} (hf : Same f) {op : UserOp} {T : SmtType}
    (hop : ∀ x y, termTy (.Apply (.Apply (.UOp op) x) y) = f (termTy x) (termTy y)) (hT : T ≠ .None)
    {x y : Term} (h : termTy (.Apply (.Apply (.UOp op) x) y) = T) : termTy x = T ∧ termTy y = T := by
  rw [hop] at h; subst h; exact hf _ _ hT

/-- The operands of a well-typed application have the operator's types. -/
theorem invOf {op : UserOp} {T : SmtType} (hop : op ∈ aciOps) (hT : T ≠ .None) (x y : Term)
    (h : ROf op T (.Apply (.Apply (.UOp op) x) y)) : ROf op T x ∧ ROf op T y := by
  simp only [aciOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same_inv same_bool Node.termTy_and hT h
  · exact same_inv same_bool Node.termTy_or hT h
  · exact same_inv same_re Node.termTy_re_union hT h
  · exact same_inv same_re Node.termTy_re_inter hT h
  · exact same_inv same_bv Node.termTyG_bvand hT h
  · exact same_inv same_bv Node.termTyG_bvor hT h
  · exact same_inv same_bv Node.termTyG_bvxor hT h
  · exact same_inv same_seq Node.termTy_str_concat hT h
  · exact same_inv same_re Node.termTy_re_concat hT h
  · obtain ⟨v, hv⟩ := h
    rw [Node.termTyG_concat] at hv
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := concatTy_inv (by rw [hv]; simp)
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem tyOf {op : UserOp} {T : SmtType} (hT : T ≠ .None) {t : Term} (h : ROf op T t) : termTy t ≠ .None := by
  unfold ROf at h
  split at h
  · obtain ⟨v, hv⟩ := h; rw [hv]; simp
  · rw [h]; exact hT

theorem rOf_of_ty {op : UserOp} {T : SmtType} (hT : ∀ w, op = .concat → T ≠ .BitVec w → False) {t : Term}
    (h : termTy t = T) : ROf op T t := by
  unfold ROf
  split
  · by_cases e : ∃ w, T = .BitVec w
    · obtain ⟨w, rfl⟩ := e; exact ⟨w, h⟩
    · exact (hT 0 rfl (fun he => e ⟨0, he⟩)).elim
  · exact h

/-! ### Logos's nils -/

theorem eoOfSmt_seq {E : SmtType} (hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E) :
    ∃ X, TypeNode.eoOfSmt (.Seq E) = .Apply (.UOp .Seq) X := by
  unfold TypeNode.eoOfSmt at hrt ⊢
  split at hrt
  · rename_i T hT
    cases E <;> simp [TypeNode.ofSmt] at hT <;> first
      | (subst hT; exact ⟨_, rfl⟩)
      | (obtain ⟨U, _, rfl⟩ := hT; exact ⟨_, rfl⟩)
  · simp [__eo_to_smt_type] at hrt

theorem nil_str_seq {E : SmtType} (hE : E ≠ .Char)
    (hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E) :
    __eo_nil (.UOp .str_concat) (TypeNode.eoOfSmt (.Seq E)) = .UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq E)) := by
  obtain ⟨X, hX⟩ := eoOfSmt_seq hrt
  rw [hX] at hrt ⊢
  have hC : X ≠ .UOp .Char := by
    rintro rfl
    simp [__eo_to_smt_type, __smtx_typeof_guard, native_ite, native_Teq] at hrt
    exact hE hrt.symm
  show __seq_empty (.Apply (.UOp .Seq) X) = _
  unfold __seq_empty
  split
  · rename_i h; cases h
  · rename_i h; simp at h; exact absurd h hC
  · rfl

theorem typedNil_seq {E : SmtType} (hE : E ≠ .Char) :
    typedNilOfType .str_concat (.Seq E) = .UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq E)) := by
  cases E <;> first | rfl | exact absurd rfl hE

theorem pow2_pos (w : Nat) : (0 : Int) < 2 ^ w := by positivity

theorem pow2_eq (w : Nat) : native_int_pow2 (w : Int) = 2 ^ w := by
  simp [native_int_pow2, native_zexp_total]

theorem bv_not0 (w : Nat) : __eo_not (.Binary w 0) = .Binary w (2 ^ w - 1) := by
  have hp := pow2_pos w
  simp only [__eo_not, native_mod_total, native_binary_not, pow2_eq, native_zplus, native_zneg]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1

theorem bv_notMax (w : Nat) : __eo_not (.Binary w (2 ^ w - 1)) = .Binary w 0 := by
  simp only [__eo_not, native_mod_total, native_binary_not, pow2_eq, native_zplus, native_zneg]
  rw [show (2 : Int) ^ w + -(2 ^ w - 1 + 1) = 0 by omega]; simp

theorem bv_zero' {v : Int} (h0 : 0 ≤ v) (hw : v < 4294967296) :
    __eo_to_bin (.Numeral v) (.Numeral 0) = .Binary v 0 := by
  simp [__eo_to_bin, __eo_mk_binary, native_ite, native_and, native_zleq, native_zlt, native_mod_total, h0, hw]

theorem bv_zero {w : Nat} (hw : w < 4294967296) :
    __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = .Binary w 0 :=
  bv_zero' (by omega) (by omega)

theorem bvand_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvand) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w (2 ^ w - 1) := by
  show __eo_not (__eo_to_bin (.Numeral (w : Int)) (.Numeral 0)) = _
  rw [bv_zero hw, bv_not0]

theorem bvor_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvor) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w 0 := by
  show __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = _
  rw [bv_zero hw]

theorem bvxor_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvxor) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w 0 := by
  show __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = _
  rw [bv_zero hw]

theorem bvand_isNil (w : Nat) : __eo_is_list_nil (.UOp .bvand) (.Binary w (2 ^ w - 1)) = .Boolean true := by
  show __eo_is_eq (__eo_to_z (__eo_not (.Binary w (2 ^ w - 1)))) (.Numeral 0) = _
  rw [bv_notMax]; rfl

theorem bvor_isNil (w : Nat) : __eo_is_list_nil (.UOp .bvor) (.Binary w 0) = .Boolean true := rfl
theorem bvxor_isNil (w : Nat) : __eo_is_list_nil (.UOp .bvxor) (.Binary w 0) = .Boolean true := rfl

theorem typeof_seq [LogosFacts] {t : Term} {E : SmtType} (h : termTy t = .Seq E)
    (hrt : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E) :
    __eo_typeof t = TypeNode.eoOfSmt (.Seq E) := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  exact LogosFacts.eo_typeof_of_smt _ _ hne (by rw [hrt]; exact LogosFacts.seq_type_wf _ _ hne h)
    (by rw [hrt]; exact h)

theorem typeof_str [LogosFacts] {t : Term} (h : termTy t = .Seq .Char) :
    __eo_typeof t = .Apply (.UOp .Seq) (.UOp .Char) := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  have hT : __eo_to_smt_type (.Apply (.UOp .Seq) (.UOp .Char)) = .Seq .Char := rfl
  exact LogosFacts.eo_typeof_of_smt _ _ hne (by rw [hT]; exact LogosFacts.seq_type_wf _ _ hne h)
    (by rw [hT]; exact h)

theorem typeof_reglan [LogosFacts] {t : Term} (h : termTy t = .RegLan) : __eo_typeof t = .UOp .RegLan := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  exact LogosFacts.eo_typeof_of_smt _ _ hne (by decide) h

theorem typeof_bv [LogosFacts] {t : Term} {w : Nat} (h : termTy t = .BitVec w) :
    __eo_typeof t = .Apply (.UOp .BitVec) (.Numeral (w : Int)) := by
  have hne : __smtx_typeof (__eo_to_smt t) ≠ .None := by change termTy t ≠ _; rw [h]; simp
  have hwidth : __eo_to_smt_type (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .BitVec w := by
    simp [__eo_to_smt_type, native_zleq, SmtEval.native_zleq, native_ite, native_int_to_nat]
  exact LogosFacts.eo_typeof_of_smt _ _ hne
    (by rw [hwidth]; simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, SmtEval.native_and])
    (by rw [hwidth]; exact h)

/-! ### The operators meet the hypotheses -/

theorem bool_of {op : UserOp} {T : SmtType} (hT : T ≠ .None)
    (hop : ∀ x y, termTy (.Apply (.Apply (.UOp op) x) y) = boolTy2 (termTy x) (termTy y))
    {x y : Term} (h : termTy (.Apply (.Apply (.UOp op) x) y) = T) : T = .Bool := by
  rw [hop] at h; subst h; obtain ⟨h1, h2⟩ := boolTy2_inv hT; rw [h1, h2]; rfl

theorem re_of {op : UserOp} {T : SmtType} (hT : T ≠ .None)
    (hop : ∀ x y, termTy (.Apply (.Apply (.UOp op) x) y) = reTy2 (termTy x) (termTy y))
    {x y : Term} (h : termTy (.Apply (.Apply (.UOp op) x) y) = T) : T = .RegLan := by
  rw [hop] at h; subst h; obtain ⟨h1, h2⟩ := reTy2_inv hT; rw [h1, h2]; rfl

theorem bv_of {op : UserOp} {T : SmtType} (hT : T ≠ .None)
    (hop : ∀ x y, termTy (.Apply (.Apply (.UOp op) x) y) = __smtx_typeof_bv_op_2 (termTy x) (termTy y))
    {x y : Term} (h : termTy (.Apply (.Apply (.UOp op) x) y) = T) : ∃ w, T = .BitVec w := by
  rw [hop] at h; subst h; obtain ⟨w, -, -, e⟩ := bvTy2_inv hT; exact ⟨w, e⟩

theorem re_list {op : UserOp} (e : Term) (hn : __eo_is_list_nil (.UOp op) e = .Boolean true)
    (hf : ∀ g x y, __eo_is_list_nil (.UOp op) (.Apply (.Apply g x) y) = .Boolean false)
    (hne : e ≠ .Stuck) (ha : ∀ g x y, e ≠ .Apply (.Apply g x) y) : ListOp op e := ⟨hn, hf, hne, ha⟩

/-- **Each operator of `aciOps` meets the proof's hypotheses** on the type of
one of its applications. -/
theorem opInst [LogosFacts] {op : UserOp} {T : SmtType} (hop : op ∈ aciOps) (hT : T ≠ .None) (hG : GoodTy T)
    {x y : Term} (hxy : termTy (.Apply (.Apply (.UOp op) x) y) = T) :
    Inst op (modeOf op) (eOf op T) (ROf op T) := by
  have inv := invOf hop hT
  have ty : ∀ t, ROf op T t → termTy t ≠ .None := fun t h => tyOf hT h
  simp only [aciOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := bool_of hT Node.termTy_and hxy
    refine ⟨isOp_and.list, nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [LogosFacts.eo_typeof_bool t h]; rfl
  · obtain rfl := bool_of hT Node.termTy_or hxy
    refine ⟨isOp_or.list, nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [LogosFacts.eo_typeof_bool t h]; rfl
  · obtain rfl := re_of hT Node.termTy_re_union hxy
    refine ⟨re_list _ rfl (fun _ _ _ => rfl) (by simp [eOf]) (by simp [eOf]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [typeof_reglan h]; rfl
  · obtain rfl := re_of hT Node.termTy_re_inter hxy
    refine ⟨re_list _ rfl (fun _ _ _ => rfl) (by simp [eOf]) (by simp [eOf]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [typeof_reglan h]; rfl
  · obtain ⟨w, rfl⟩ := bv_of hT Node.termTyG_bvand hxy
    have hw := hG.1 w rfl
    refine ⟨re_list _ (bvand_isNil w) (fun _ _ _ => rfl) (by simp [eOf, typedNilOfType])
      (by simp [eOf, typedNilOfType]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [typeof_bv h, bvand_nil hw]; rfl
  · obtain ⟨w, rfl⟩ := bv_of hT Node.termTyG_bvor hxy
    have hw := hG.1 w rfl
    refine ⟨re_list _ (bvor_isNil w) (fun _ _ _ => rfl) (by simp [eOf, typedNilOfType])
      (by simp [eOf, typedNilOfType]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [typeof_bv h, bvor_nil hw]; rfl
  · obtain ⟨w, rfl⟩ := bv_of hT Node.termTyG_bvxor hxy
    have hw := hG.1 w rfl
    refine ⟨re_list _ (bvxor_isNil w) (fun _ _ _ => rfl) (by simp [eOf, typedNilOfType])
      (by simp [eOf, typedNilOfType]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [typeof_bv h, bvxor_nil hw]; rfl
  · rw [Node.termTy_str_concat] at hxy
    subst hxy
    obtain ⟨E, -, -, hE⟩ := seqTy2_inv hT
    rw [hE] at inv ty ⊢
    by_cases hC : E = .Char
    · subst hC
      refine ⟨re_list _ rfl (fun _ _ _ => rfl) (by simp [eOf, typedNilOfType])
        (by simp [eOf, typedNilOfType]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
      rw [typeof_str h]; rfl
    · have hrt := hG.2 E hE hC
      have he : eOf .str_concat (.Seq E) = .UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq E)) := typedNil_seq hC
      rw [he]
      refine ⟨re_list _ rfl (fun _ _ _ => rfl) (by simp) (by simp), nofun, inv, ty, fun t h => ?_,
        fun _ _ => rfl⟩
      rw [typeof_seq h hrt, nil_str_seq hC hrt]
  · obtain rfl := re_of hT Node.termTy_re_concat hxy
    refine ⟨re_list _ rfl (fun _ _ _ => rfl) (by simp [eOf]) (by simp [eOf]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    rw [typeof_reglan h]; rfl
  · have hw : ∃ w, T = .BitVec w := by
      rw [Node.termTyG_concat] at hxy; subst hxy
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := concatTy_inv hT
      rw [ha, hb]; exact ⟨_, rfl⟩
    obtain ⟨w, rfl⟩ := hw
    refine ⟨re_list _ rfl (fun _ _ _ => rfl) (by simp [eOf, typedNilOfType])
      (by simp [eOf, typedNilOfType]), nofun, inv, ty, fun t h => ?_, fun _ _ => rfl⟩
    obtain ⟨v, hv⟩ := h
    rw [typeof_bv hv]; rfl

theorem rOf_self {op : UserOp} {x y : Term} (hb : termTy (.Apply (.Apply (.UOp op) x) y) ≠ .None) :
    ROf op (termTy (.Apply (.Apply (.UOp op) x) y)) (.Apply (.Apply (.UOp op) x) y) := by
  by_cases hc : op = .concat
  · subst hc
    show ∃ v, _ = _
    rw [Node.termTyG_concat] at hb ⊢
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := concatTy_inv hb
    rw [ha, hc]; exact ⟨_, rfl⟩
  · unfold ROf; split
    · exact absurd rfl hc
    · rfl

/-- **Logos's normal form of a well-typed term is not stuck**, on a type where
its nils are not. -/
theorem okNF_of_ty [LogosFacts] {b : Term} (hb : termTy b ≠ .None) (hG : GoodTy (termTy b)) :
    OkNF (__get_aci_normal_form b) := by
  by_cases happ : ∃ op ∈ aciOps, ∃ x y, b = .Apply (.Apply (.UOp op) x) y
  · obtain ⟨op, hop, x, y, rfl⟩ := happ
    have I := opInst hop hb hG rfl
    exact I.okNF (rOf_self hb)
  · have hn : ∀ op ∈ aciOps, ∀ x y, b = .Apply (.Apply (.UOp op) x) y → False :=
      fun op hop x y he => happ ⟨op, hop, x, y, he⟩
    rw [__get_aci_normal_form.eq_12 _ (ne_of_ty hb)
      (hn .or (by simp [aciOps])) (hn .and (by simp [aciOps])) (hn .re_union (by simp [aciOps]))
      (hn .re_inter (by simp [aciOps])) (hn .bvor (by simp [aciOps])) (hn .bvand (by simp [aciOps]))
      (hn .bvxor (by simp [aciOps])) (hn .str_concat (by simp [aciOps])) (hn .re_concat (by simp [aciOps]))
      (hn .concat (by simp [aciOps]))]
    exact ⟨ne_of_ty hb, fun f t he => absurd he (notSorted_of_ty hb f t)⟩

/-! ## Nodes -/

theorem nilC_eq {c0 : Node} {e : Term} (h : c0.toEo = e) : ∀ c : Node, decide (c = c0) = true → c.toEo = e := by
  intro c hc; simp only [decide_eq_true_eq] at hc; subst hc; exact h

/-- What the proof needs of a kind that telos normalizes, on operands of type
`T`: its operator, the translation of its applications and of its nil nodes. -/
theorem kind_data {k : Kind} {md : Mode} {T : SmtType} {isNil : Node → Bool}
    (hmd : Aci.mode? k = some md) (hnil : Aci.nil? k T = some isNil) :
    ∃ op nil, op ∈ aciOps ∧ md = modeOf op ∧ k.eoShape = .rightAssocNil op nil ∧
      (∀ x, ROf op T x → nil.eval op x = eOf op T) ∧ (∀ c, isNil c = true → c.toEo = eOf op T) ∧
      (∀ t, termTy t = T → ROf op T t) ∧ (∀ w, T = .BitVec w → w < 4294967296) ∧
      (∀ E, T = .Seq E → op = .str_concat) := by
  unfold Aci.nil? at hnil
  split at hnil
  · obtain rfl := Option.some.inj hnil
    obtain rfl : md = .set := by simpa [Aci.mode?] using hmd.symm
    exact ⟨.and, .const (.Boolean true), by simp [aciOps], rfl, rfl, fun _ _ => rfl,
      nilC_eq (by rw [Node.toEo]; rfl), fun t h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hnil
    obtain rfl : md = .set := by simpa [Aci.mode?] using hmd.symm
    exact ⟨.or, .const (.Boolean false), by simp [aciOps], rfl, rfl, fun _ _ => rfl,
      nilC_eq (by rw [Node.toEo]; rfl), fun t h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hnil
    obtain rfl : md = .set := by simpa [Aci.mode?] using hmd.symm
    exact ⟨.re_union, .const (.UOp .re_none), by simp [aciOps], rfl, rfl, fun _ _ => rfl,
      nilC_eq (by rw [Node.toEo_app]; rfl), fun t h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hnil
    obtain rfl : md = .set := by simpa [Aci.mode?] using hmd.symm
    exact ⟨.re_inter, .const (.UOp .re_all), by simp [aciOps], rfl, rfl, fun _ _ => rfl,
      nilC_eq (by rw [Node.toEo_app]; rfl), fun t h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · obtain rfl := Option.some.inj hnil
    obtain rfl : md = .list := by simpa [Aci.mode?] using hmd.symm
    exact ⟨.re_concat, .const (.Apply (.UOp .str_to_re) (.String [])), by simp [aciOps], rfl, rfl,
      fun _ _ => rfl, nilC_eq (by rw [Node.toEo_app]; simp [Op.eoShape, AppShape.toEo, Arity.accepts]; rw [Node.toEo]; rfl),
      fun t h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · rename_i w
    split at hnil
    · rename_i hw
      obtain rfl := Option.some.inj hnil
      obtain rfl : md = .list := by simpa [Aci.mode?] using hmd.symm
      refine ⟨.concat, .typed, by simp [aciOps], rfl, rfl, fun x ⟨v, hv⟩ => ?_,
        nilC_eq (by rw [Node.toEo]; rfl), fun t h => ⟨w, h⟩, (fun _ h => by cases h; exact hw),
        (fun _ h => by cases h)⟩
      show typedNilOfType .concat (termTy x) = _; rw [hv]; rfl
    · cases hnil
  · rename_i w
    split at hnil
    · rename_i hw
      obtain rfl := Option.some.inj hnil
      obtain rfl : md = .set := by simpa [Aci.mode?] using hmd.symm
      refine ⟨.bvand, .typed, by simp [aciOps], rfl, rfl, fun x hx => ?_,
        nilC_eq (by rw [Node.toEo]; rfl), fun t h => h, (fun _ h => by cases h; exact hw),
        (fun _ h => by cases h)⟩
      show typedNilOfType .bvand (termTy x) = _; rw [show termTy x = _ from hx]; rfl
    · cases hnil
  · rename_i w
    split at hnil
    · rename_i hw
      obtain rfl := Option.some.inj hnil
      obtain rfl : md = .set := by simpa [Aci.mode?] using hmd.symm
      refine ⟨.bvor, .typed, by simp [aciOps], rfl, rfl, fun x hx => ?_,
        nilC_eq (by rw [Node.toEo]; rfl), fun t h => h, (fun _ h => by cases h; exact hw),
        (fun _ h => by cases h)⟩
      show typedNilOfType .bvor (termTy x) = _; rw [show termTy x = _ from hx]; rfl
    · cases hnil
  · rename_i w
    split at hnil
    · rename_i hw
      obtain rfl := Option.some.inj hnil
      obtain rfl : md = .bag := by simpa [Aci.mode?] using hmd.symm
      refine ⟨.bvxor, .typed, by simp [aciOps], rfl, rfl, fun x hx => ?_,
        nilC_eq (by rw [Node.toEo]; rfl), fun t h => h, (fun _ h => by cases h; exact hw),
        (fun _ h => by cases h)⟩
      show typedNilOfType .bvxor (termTy x) = _; rw [show termTy x = _ from hx]; rfl
    · cases hnil
  · obtain rfl := Option.some.inj hnil
    obtain rfl : md = .list := by simpa [Aci.mode?] using hmd.symm
    refine ⟨.str_concat, .typed, by simp [aciOps], rfl, rfl, fun x hx => ?_,
      nilC_eq (by rw [Node.toEo]; rfl), fun t h => h, (fun _ h => by cases h), fun _ _ => rfl⟩
    show typedNilOfType .str_concat (termTy x) = _; rw [show termTy x = _ from hx]; rfl
  · rename_i E _
    obtain rfl := Option.some.inj hnil
    obtain rfl : md = .list := by simpa [Aci.mode?] using hmd.symm
    refine ⟨.str_concat, .typed, by simp [aciOps], rfl, rfl, fun x hx => ?_, fun c hc => ?_,
      fun t h => h, (fun _ h => by cases h), fun _ _ => rfl⟩
    · show typedNilOfType .str_concat (termTy x) = _; rw [show termTy x = _ from hx]; rfl
    · simp only at hc
      split at hc
      · exact beq_iff_eq.mp hc
      · cases hc
  · cases hnil

theorem ty_op {op : UserOp} (hop : op = .and ∨ op = .or) (x y : Term) :
    termTy (.Apply (.Apply (.UOp op) x) y) = boolTy2 (termTy x) (termTy y) := by
  rcases hop with rfl | rfl
  · exact Node.termTy_and x y
  · exact Node.termTy_or x y

theorem toEo_ra {k : Kind} {op : UserOp} {nil : Nil} (hshape : k.eoShape = .rightAssocNil op nil)
    {cs : Array Node} (hs : 2 ≤ cs.size) :
    (Node.app (.kind k) cs).toEo =
      eoRightAssocNil op (nil.eval op ((cs.toList.map Node.toEo).headD .Stuck)) (cs.toList.map Node.toEo) := by
  rw [Node.toEo_app]
  simp only [Op.eoShape, hshape, AppShape.toEo, List.length_map, Array.length_toList]
  rw [ite_eq_left hs]

/-- The translation of an application of an operator with a constant nil. -/
theorem toEo_chain_const {k : Kind} {op : UserOp} {e : Term} (hshape : k.eoShape = .rightAssocNil op (.const e))
    {cs : Array Node} (hs : 2 ≤ cs.size) :
    (Node.app (.kind k) cs).toEo = chain op e (cs.toList.map Node.toEo) := by
  rw [toEo_ra hshape hs]; rfl

theorem R_chain {op : UserOp} {R : Term → Prop} (inv : ∀ x y, R (.Apply (.Apply (.UOp op) x) y) → R x ∧ R y)
    {e' : Term} : ∀ l : List Term, R (eoRightAssocNil op e' l) → (∀ x ∈ l, R x) ∧ R e'
  | [], h => ⟨by simp, h⟩
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := inv _ _ h
    obtain ⟨h1, h2⟩ := R_chain inv l hl
    refine ⟨fun z hz => ?_, h2⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact h1 z hz

/-- **The translation of an application of `k` is the list of its children's**,
with the nil of their type. -/
theorem toEo_chain {k : Kind} {op : UserOp} {nil : Nil} {e : Term} {R : Term → Prop}
    (hshape : k.eoShape = .rightAssocNil op nil) (hnilE : ∀ x, R x → nil.eval op x = e)
    (inv : ∀ x y, R (.Apply (.Apply (.UOp op) x) y) → R x ∧ R y) {cs : Array Node} (hs : 2 ≤ cs.size)
    (hR : R (Node.app (.kind k) cs).toEo) :
    (Node.app (.kind k) cs).toEo = chain op e (cs.toList.map Node.toEo) ∧
      (∀ c ∈ cs.toList, R c.toEo) ∧ R e := by
  rw [toEo_ra hshape hs] at hR ⊢
  obtain ⟨h1, h2⟩ := R_chain inv _ hR
  obtain ⟨c, rest, hc⟩ : ∃ c rest, cs.toList = c :: rest := by
    match h : cs.toList with
    | [] => have := hs; rw [← Array.length_toList, h] at this; simp at this
    | c :: rest => exact ⟨c, rest, rfl⟩
  have hhead : nil.eval op ((cs.toList.map Node.toEo).headD .Stuck) = e := by
    rw [hc]; exact hnilE _ (h1 _ (by rw [hc]; simp))
  rw [hhead] at h2 ⊢
  exact ⟨rfl, fun c hc => h1 _ (List.mem_map_of_mem hc), h2⟩

theorem A_nil (h : ListOp op e) : A op e e = [] := by
  rw [A.eq_2 _ _ _ (fun g x y he => h.notApp g x y he), ite_eq_left rfl]

theorem A_chain (h : ListOp op e) : ∀ l, A op e (chain op e l) = l.flatMap (A op e)
  | [] => A_nil h
  | x :: l => by rw [chain_cons, A, ite_eq_left rfl, A_chain h l, List.flatMap_cons]

theorem leaves_other {k : Kind} {isNil : Node → Bool} {n : Node}
    (hn : ∀ k' cs, n = .app (.kind k') cs → False) :
    Aci.leaves k isNil n = if isNil n then [] else [n] := by
  rw [Aci.leaves.eq_def]
  split
  · rename_i k' cs; exact (hn k' cs rfl).elim
  · rfl

/-- **The operands of a node's translation are those of its leaves.** -/
theorem A_leaves {k : Kind} {op : UserOp} {e : Term} {R : Term → Prop} {nil : Nil} {isNil : Node → Bool}
    (hL : ListOp op e) (inv : ∀ x y, R (.Apply (.Apply (.UOp op) x) y) → R x ∧ R y)
    (hshape : k.eoShape = .rightAssocNil op nil) (hnilE : ∀ x, R x → nil.eval op x = e)
    (hnil : ∀ c, isNil c = true → c.toEo = e) (n : Node) (hR : R n.toEo) :
    A op e n.toEo = (Aci.leaves k isNil n).flatMap (fun l => A op e l.toEo) := by
  have other : ((if isNil n then [] else [n]) : List Node).flatMap (fun l => A op e l.toEo) = A op e n.toEo := by
    split
    · rename_i hn; rw [hnil _ hn, A_nil hL]; rfl
    · simp
  by_cases happ : ∃ k' cs, n = .app (.kind k') cs
  · obtain ⟨k', cs, rfl⟩ := happ
    rw [Aci.leaves]
    by_cases hk : k' = k ∧ 2 ≤ cs.size
    · rw [ite_eq_left hk]
      obtain ⟨rfl, hs⟩ := hk
      obtain ⟨hc, hR', -⟩ := toEo_chain hshape hnilE inv hs hR
      rw [hc, A_chain hL, List.flatMap_map, List.flatMap_assoc, Array.toList_attach,
        List.flatMap_subtype (g := fun c => (Aci.leaves k' isNil c).flatMap fun l => A op e l.toEo)
          (fun _ _ => rfl), List.unattach_attachWith]
      apply List.flatMap_congr
      intro c hc
      exact A_leaves hL inv hshape hnilE hnil c (hR' c hc)
    · rw [ite_eq_right hk]; exact other.symm
  · rw [leaves_other (fun k' cs he => happ ⟨k', cs, he⟩)]; exact other.symm
termination_by sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp ‹_›); simp_all; omega

/-- Leaves that `same` relates give operands that `Rel` relates. -/
theorem rel_of_same {md : Mode} {ln lm : List Node} {a b : Term} (h : Aci.same md ln lm = true)
    (ha : A op e a = ln.flatMap (fun l => A op e l.toEo)) (hb : A op e b = lm.flatMap (fun l => A op e l.toEo)) :
    Rel md (P op e md a) (P op e md b) := by
  cases md with
  | set =>
    simp only [Aci.same, Bool.and_eq_true] at h
    have h1 := Aci.subset_mem h.1
    have h2 := Aci.subset_mem h.2
    intro z
    simp only [P]
    rw [mem_N_A, mem_N_A, ha, hb, List.mem_flatMap, List.mem_flatMap]
    exact ⟨fun ⟨l, hl, hz⟩ => ⟨l, h1 l hl, hz⟩, fun ⟨l, hl, hz⟩ => ⟨l, h2 l hl, hz⟩⟩
  | bag =>
    simp only [Aci.same, decide_eq_true_eq] at h
    show (A op e a).Perm (A op e b)
    rw [ha, hb]
    apply List.Perm.flatMap_right
    have hl := List.mergeSort_perm ln fun a b => a.hash ≤ b.hash
    have hm := List.mergeSort_perm lm fun a b => a.hash ≤ b.hash
    unfold Aci.sortByHash at h
    rw [h] at hl
    exact hl.symm.trans hm
  | list =>
    simp only [Aci.same, decide_eq_true_eq] at h
    show A op e a = A op e b
    rw [ha, hb, h]

theorem seqEmpty_inv {U E : SmtType} (h : seqEmptyTy U = .Seq E) : U = .Seq E := by
  unfold seqEmptyTy at h
  split at h
  · simp only [__smtx_typeof_guard_wf, native_ite] at h
    split at h
    · rw [h]
    · cases h
  · cases h

/-- **`aci_norm` accepts `(= a b)` and `(= b a)` when `a` is an application
with the operands of `b`.** -/
theorem okDir_prog [LogosFacts] {a b : Node} (hd : Aci.okDir a b = true) (hab : a.smtType = b.smtType)
    (hT0 : a.smtType ≠ .None) :
    __eo_prog_aci_norm (eoApp2 .eq a.toEo b.toEo) = eoApp2 .eq a.toEo b.toEo ∧
      __eo_prog_aci_norm (eoApp2 .eq b.toEo a.toEo) = eoApp2 .eq b.toEo a.toEo := by
  obtain ⟨k, cs, rfl⟩ : ∃ k cs, a = .app (.kind k) cs := by
    unfold Aci.okDir at hd
    split at hd
    · exact ⟨_, _, rfl⟩
    · cases hd
  obtain ⟨md, hmd⟩ : ∃ md, Aci.mode? k = some md := by
    cases h : Aci.mode? k
    · simp [Aci.okDir, h] at hd
    · exact ⟨_, rfl⟩
  obtain ⟨isNil, hnil⟩ : ∃ f, Aci.nil? k (Node.app (.kind k) cs).smtTypeF = some f := by
    cases h : Aci.nil? k (Node.app (.kind k) cs).smtTypeF
    · simp [Aci.okDir, hmd, h] at hd
    · exact ⟨_, rfl⟩
  simp only [Aci.okDir, hmd, hnil, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hs, hsame⟩ := hd
  rw [Node.smtTypeF_eq] at hnil
  generalize hT : (Node.app (.kind k) cs).smtType = T at hnil hab hT0
  obtain ⟨op, nil, hop, rfl, hshape, hnilE, hnilC, hR, hbw, hseq⟩ := kind_data hmd hnil
  have inv := invOf hop hT0
  have hTa : termTy (Node.app (.kind k) cs).toEo = T := by rw [Node.termTy_toEo]; exact hT
  have hTb : termTy b.toEo = T := by rw [Node.termTy_toEo]; exact hab.symm
  obtain ⟨hc, -, hRe⟩ := toEo_chain hshape hnilE inv hs (hR _ hTa)
  have hG : GoodTy T := by
    refine ⟨hbw, fun E hE hC => ?_⟩
    obtain rfl := hseq E hE
    subst hE
    have h1 : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := hRe
    rw [typedNil_seq hC, Node.termTy_seq_empty] at h1
    exact seqEmpty_inv h1
  obtain ⟨x, y, hxy⟩ : ∃ x y, (Node.app (.kind k) cs).toEo = .Apply (.Apply (.UOp op) x) y := by
    rw [hc]
    match h : cs.toList with
    | [] => have := hs; rw [← Array.length_toList, h] at this; simp at this
    | c :: rest => exact ⟨c.toEo, _, rfl⟩
  have I := opInst hop hT0 hG (hxy ▸ hTa)
  have hA := A_leaves I.list inv hshape hnilE hnilC
  have hrel := rel_of_same hsame (hA _ (hR _ hTa)) (hA _ (hR _ hTb))
  rw [hxy] at hrel ⊢
  have hb0 : termTy b.toEo ≠ .None := hTb ▸ hT0
  have hp := prog I.list I.hop (I.nfOk (hxy ▸ hR _ hTa)) (ne_of_ty hb0) (notSorted_of_ty hb0)
    (fun x' y' he => he ▸ I.nfOk (he ▸ hR _ hTb)) hrel
  exact ⟨hp.1, hp.2 (okNF_of_ty hb0 (hTb ▸ hG))⟩

end AciProof

open AciProof Node

theorem typeof_eq_inv {T U : SmtType} (h : __smtx_typeof_eq T U = .Bool) : T ≠ .None ∧ T = U := by
  unfold __smtx_typeof_eq __smtx_typeof_guard at h
  by_cases h1 : T = .None <;> by_cases h2 : T = U <;> simp_all [native_ite, native_Teq]

/-- **An `aci_norm` step is a CPC step.** -/
theorem aci_provesEq [LogosFacts] {n m : Node} (h : Aci.Ok n m) : ProvesEq (StaticProc.aciCmds n m) n m := by
  have hc : Aci.check n m = true := h
  simp only [Aci.check, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨hdir, hty⟩ := hc
  have hty' : __smtx_typeof (__eo_to_smt (eqFormula n m)) = SmtType.Bool := by
    rw [smtTypeF_eq, decide_eq_true_eq] at hty
    rw [← Template.toEo_eq]; exact hty
  have hEq := hty'
  rw [typeof_eqFormula] at hEq
  obtain ⟨hne, hnm⟩ := typeof_eq_inv hEq
  have hprog : __eo_prog_aci_norm (eqFormula n m) = eqFormula n m := by
    rcases hdir with hd | hd
    · exact (okDir_prog hd hnm hne).1
    · exact (okDir_prog hd hnm.symm (hnm ▸ hne)).2
  refine Template.provesEq_one (Telos.cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, hty']; simp, trivial⟩) ?_ hty'
  exact hprog

end Telos
