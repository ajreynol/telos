import ReaderCheck.Node.TermMemo
import ReaderCheck.Node.TermEq
import Telos.Core.CopyEq
import ReaderCheck.Native.Arithmetic

/-! # Native checks for quantifier rules

The occurrence check for `quant-unused-vars` visits shared CPC terms once per
binding scope. Each cache entry carries its equality to the reference check.
The checks compute with telos's copies of Logos's programs (`NativeArithmetic`),
equal to Logos's.
-/

open Eo (Term UserOp)

namespace Telos.NativeQuantifiers

open NativeArithmetic

private def isVarList : Term → Term
  | .Apply (.Apply .__eo_List_cons (.Var _ _)) xs => isVarList xs
  | .Apply (.Apply .__eo_List_cons _) _ => .Boolean false
  | .__eo_List_nil => .Boolean true
  | _ => .Stuck

private theorem isVarList_eq (xs : Term) : Eo.__is_var_list xs = isVarList xs := by
  fun_induction Eo.__is_var_list xs
  case case1 x xs ih =>
    rw [ih]
    cases x <;> rw [isVarList] <;> first | rfl | (intro _ _ h; cases h)
  case case2 => rfl
  case case3 xs h hnil =>
    rw [isVarList.eq_4 _ (fun _ _ _ hEq => h _ _ hEq) h hnil]

@[csimp] theorem isVarList_csimp : @Eo.__is_var_list = @isVarList := funext isVarList_eq

private def isRenaming : Term → Term → Term
  | .__eo_List_nil, .__eo_List_nil => .Boolean true
  | .Apply (.Apply .__eo_List_cons (.Var _ a)) xs,
      .Apply (.Apply .__eo_List_cons (.Var _ b)) ys =>
    __eo_requires (__eo_eq a b) (.Boolean true) (isRenaming xs ys)
  | _, _ => .Stuck

@[csimp] theorem isRenaming_csimp : @Eo.__is_renaming_rec = @isRenaming := by
  delta_copy Eo.__is_renaming_rec isRenaming

private abbrev freeCheck (xs bvs t : Term) : Term :=
  __contains_atomic_term_list_free_rec t xs bvs

private def isBinderHead : Term → Bool
  | .Apply _ (.Apply (.Apply .__eo_List_cons _) _) => true
  | _ => false

private theorem notBinderHead {f : Term} (h : isBinderHead f = false) :
    ∀ q x ys : Term, f ≠ .Apply q (.Apply (.Apply .__eo_List_cons x) ys) := by
  intro q x ys hf
  subst f
  cases h

private theorem freeCheck_stuck_bound (t xs : Term) (hx : xs ≠ .Stuck) :
    freeCheck xs .Stuck t = .Stuck := by
  by_cases ht : t = .Stuck
  · subst t; rfl
  · exact __contains_atomic_term_list_free_rec.eq_3 t xs ht hx

private abbrev FreeResult (xs bvs t : Term) := { r : Term // r = freeCheck xs bvs t }

private instance (xs bvs t : Term) : Inhabited (FreeResult xs bvs t) := ⟨⟨_, rfl⟩⟩

private partial def freeCheckM (xs bvs : Term) (hx : xs ≠ .Stuck) (hb : bvs ≠ .Stuck)
    (t : Term) : StateM (Node.TermMemo (freeCheck xs bvs)) (FreeResult xs bvs t) :=
  Node.TermMemo.memo t fun _ => do
    match ht : t with
    | .Apply f a =>
      match hf : f with
      | .Apply q (.Apply (.Apply .__eo_List_cons x) ys) =>
        let bound := __eo_list_concat .__eo_List_cons (.Apply (.Apply .__eo_List_cons x) ys) bvs
        let hStep : freeCheck xs bvs t = freeCheck xs bound a := by
          rw [ht, hf]
          exact __contains_atomic_term_list_free_rec.eq_4 xs bvs q x ys a hx hb
        if h : bound = .Stuck then
          pure ⟨.Stuck, by rw [hStep, h, freeCheck_stuck_bound _ _ hx]⟩
        else
          -- This body has a different bound stack, so start a separate cache.
          let r := (freeCheckM xs bound hx h a).run' {}
          pure ⟨r.1, r.2.trans hStep.symm⟩
      | f' =>
        if h : isBinderHead f' = false then do
          let hStep : freeCheck xs bvs t =
              __eo_ite (freeCheck xs bvs f') (.Boolean true) (freeCheck xs bvs a) := by
            rw [ht, hf]
            exact __contains_atomic_term_list_free_rec.eq_5 xs bvs f' a (notBinderHead h) hx hb
          let ⟨u, hu⟩ ← freeCheckM xs bvs hx hb f'
          if hTrue : u = .Boolean true then
            pure ⟨.Boolean true, by rw [hStep, ← hu, hTrue]; rfl⟩
          else if hFalse : u = .Boolean false then
            let ⟨v, hv⟩ ← freeCheckM xs bvs hx hb a
            pure ⟨v, by rw [hStep, ← hu, hFalse, hv]; rfl⟩
          else
            pure ⟨.Stuck, by rw [hStep, ← hu]; simp [__eo_ite, Eo.native_teq, native_ite, hTrue, hFalse]⟩
        else pure ⟨freeCheck xs bvs t, rfl⟩
    | _ => pure ⟨freeCheck xs bvs t, rfl⟩

private def freeCheckCached (xs bvs t : Term) : { r : Term // r = freeCheck xs bvs t } :=
  if hx : xs = .Stuck then ⟨.Stuck, by subst xs; cases t <;> rfl⟩
  else if hb : bvs = .Stuck then ⟨.Stuck, by rw [hb, freeCheck_stuck_bound _ _ hx]⟩
  else (freeCheckM xs bvs hx hb t).run' {}

private def termEq : Term → Term → Term
  | .Stuck, _ | _, .Stuck => .Stuck
  | a, b => .Boolean (@decide (b = a) (Node.decTermEq b a))

private theorem termEq_eq (a b : Term) : termEq a b = __eo_eq a b := by
  by_cases ha : a = .Stuck
  · subst a; rfl
  by_cases hb : b = .Stuck
  · subst b; rw [termEq.eq_2 _ ha, __eo_eq.eq_2 _ ha]
  rw [termEq.eq_3 _ _ ha hb, __eo_eq.eq_3 _ _ ha hb]
  change Term.Boolean (@decide (b = a) (Node.decTermEq b a)) = Term.Boolean (decide (b = a))
  rw [Subsingleton.elim (Node.decTermEq b a) inferInstance]

private def unusedList (q xs body t : Term) :
    { r : Term // r = __get_unused_vars (.Apply (.Apply q xs) body) t } :=
  let vars := __eo_list_setof .__eo_List_cons xs
  let dropAll := __eo_requires (termEq body t) (.Boolean true) vars
  match h : t with
  | .Apply (.Apply q' ys) body' =>
    ⟨__eo_ite (__eo_and (termEq q q') (termEq body body'))
      (__eo_requires (__eo_list_minclude .__eo_List_cons vars ys) (.Boolean true)
        (__eo_list_diff .__eo_List_cons vars ys)) dropAll, by
      simp only [dropAll, termEq_eq, h]; rfl⟩
  | target => ⟨__get_unused_vars (.Apply (.Apply q xs) body) target, rfl⟩

/-- Execute the CPC unused-variable rule with a cached occurrence check. -/
def unusedVars (t : Term) : { r : Term // r = Eo.__eo_prog_quant_unused_vars t } :=
  match h : t with
  | .Apply (.Apply (.UOp .eq) (.Apply (.Apply q xs) body)) target =>
    let unused := unusedList q xs body target
    let checked := freeCheckCached unused.1 .__eo_List_nil target
    ⟨__eo_requires (__eo_or (__eo_eq q (.UOp .forall)) (__eo_eq q (.UOp .exists)))
       (.Boolean true) (__eo_requires checked.1 (.Boolean false) t), by
      rw [← __eo_prog_quant_unused_vars_same, checked.2, unused.2, h]; rfl⟩
  | u => ⟨__eo_prog_quant_unused_vars u, __eo_prog_quant_unused_vars_same u⟩

private abbrev Checked (expected : Term) := { r : Term // r = expected }

private instance (t : Term) : Inhabited (Checked t) := ⟨⟨t, rfl⟩⟩

private def choose (c : Term) {t e : Term} (yes : Unit → Checked t) (no : Unit → Checked e) :
    Checked (__eo_ite c t e) :=
  if ht : c = .Boolean true then
    let r := yes ()
    ⟨r.1, by rw [r.2, ht]; rfl⟩
  else if hf : c = .Boolean false then
    let r := no ()
    ⟨r.1, by rw [r.2, hf]; rfl⟩
  else ⟨.Stuck, by simp [__eo_ite, native_ite, Eo.native_teq, ht, hf]⟩

private def require (c : Term) (b : Bool) {t : Term} (yes : Unit → Checked t) :
    Checked (__eo_requires c (.Boolean b) t) :=
  if h : c = .Boolean b then
    let r := yes ()
    ⟨r.1, by rw [r.2, h]; cases b <;> rfl⟩
  else ⟨.Stuck, by simp [__eo_requires, native_ite, Eo.native_teq, h]⟩

@[match_pattern] private def disj (a b : Term) : Term := .Apply (.Apply (.UOp .or) a) b
@[match_pattern] private def all (xs a : Term) : Term := .Apply (.Apply (.UOp .forall) xs) a
@[match_pattern] private def cons (x xs : Term) : Term := .Apply (.Apply .__eo_List_cons x) xs

private def emptyForallBody : Term → Option Term
  | all .__eo_List_nil b => some b
  | _ => none

private theorem emptyForallBody_eq {t b : Term} (h : emptyForallBody t = some b) :
    t = all .__eo_List_nil b := by
  unfold emptyForallBody at h
  split at h
  · cases h; rfl
  · cases h

mutual

private partial def checkMiniscopeOr (xs f g : Term) : Checked (__is_quant_miniscope_or xs f g) :=
  match xs, f, g with
  | vs, disj a as, disj b bs =>
    if h : vs = .Stuck then ⟨.Stuck, by rw [h]; exact (__is_quant_miniscope_or.eq_1 ..).symm⟩ else
    let r := choose (termEq a b)
      (fun _ =>
        let free := freeCheckCached vs .__eo_List_nil a
        let r := require free.1 false (fun _ => checkMiniscopeOr vs as bs)
        ⟨r.1, by rw [r.2, free.2]⟩)
      (fun _ => checkMiniscopeOrSkip vs h a as b bs)
    ⟨r.1, by rw [r.2, termEq_eq]; exact (__is_quant_miniscope_or.eq_4 _ _ _ _ _ h).symm⟩
  | vs, f', g' => ⟨__is_quant_miniscope_or vs f' g', rfl⟩

private partial def checkMiniscopeOrSkip (xs : Term) (hx : xs ≠ .Stuck) (a as b bs : Term) :
    Checked (__eo_l_1___is_quant_miniscope_or xs (disj a as) (disj b bs)) :=
  match hb : emptyForallBody b with
  | some body =>
    let r := choose (termEq a body)
      (fun _ =>
        let free := freeCheckCached xs .__eo_List_nil a
        let r := require free.1 false (fun _ => checkMiniscopeOr xs as bs)
        ⟨r.1, by rw [r.2, free.2]⟩)
      (fun _ => checkMiniscopeOrMove xs (disj a as) (disj (all .__eo_List_nil body) bs))
    ⟨r.1, by
      rw [r.2, termEq_eq, emptyForallBody_eq hb]
      exact (__eo_l_1___is_quant_miniscope_or.eq_4 _ _ _ _ _ hx).symm⟩
  | none =>
    let r := checkMiniscopeOrMove xs (disj a as) (disj b bs)
    ⟨r.1, by
      rw [r.2]
      apply Eq.symm (__eo_l_1___is_quant_miniscope_or.eq_5 _ _ _ hx (by simp [disj]) (by simp [disj]) ?_)
      intro _ _ body _ _ hg
      have h : b = all .__eo_List_nil body := (Term.Apply.inj (Term.Apply.inj hg).1).2
      rw [h] at hb
      cases hb⟩

private partial def checkMiniscopeOrMove (xs f g : Term) : Checked (__eo_l_2___is_quant_miniscope_or xs f g) :=
  match xs, f, g with
  | cons x vs, disj a as, disj (all (cons y ws) b) bs =>
    let r := choose (__eo_and (termEq x y) (termEq a b))
      (fun _ =>
        let free := freeCheckCached (cons x .__eo_List_nil) .__eo_List_nil bs
        let r := require free.1 false (fun _ => checkMiniscopeOr vs (disj a as) (disj (all ws a) bs))
        ⟨r.1, by rw [r.2, free.2]⟩)
      (fun _ => ⟨__eo_l_3___is_quant_miniscope_or (cons x vs) (disj a as) (disj (all (cons y ws) b) bs), rfl⟩)
    ⟨r.1, by rw [r.2, termEq_eq, termEq_eq]; exact (__eo_l_2___is_quant_miniscope_or.eq_4 ..).symm⟩
  | vs, f', g' => ⟨__eo_l_2___is_quant_miniscope_or vs f' g', rfl⟩

end

/-- Execute the disjunction miniscoping check without evaluating rejected branches. -/
def miniscopeOr (t : Term) : Checked (Eo.__eo_prog_quant_miniscope_or t) :=
  match h : t with
  | .Apply (.Apply (.UOp .eq) (all xs f)) g =>
    let checked := checkMiniscopeOr xs f g
    ⟨__eo_requires checked.1 (.Boolean true) t, by
      rw [← __eo_prog_quant_miniscope_or_same, checked.2, h]; rfl⟩
  | u => ⟨__eo_prog_quant_miniscope_or u, __eo_prog_quant_miniscope_or_same u⟩

end Telos.NativeQuantifiers
