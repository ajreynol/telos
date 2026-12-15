import TelosProofs.Core.Theory.Datatypes.Shape
import TelosProofs.Core.Theory.Quantifiers.FreeVars

/-! A nonempty constructor path witnesses the search performed by CPC's
`dt-cycle`. The search visits arguments from right to left, including siblings
outside the path. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof

/- The node scan rules out stuck terms on every application spine the search
can inspect. Indices and other non-application terms are leaves. -/
private inductive Tree : Term → Prop
  | leaf {t} (ht : t ≠ .Stuck) (ha : ∀ f a, t ≠ .Apply f a) : Tree t
  | app {f a} (hf : Tree f) (ha : Tree a) : Tree (.Apply f a)

private theorem treeOfClean {scope t} (h : QuantFreeVars.Clean scope t) : Tree t := by
  induction h with
  | atom h => exact .leaf h.neStuck h.app
  | var | uop1 | uop2 | uop3 => exact .leaf (by simp) (by simp)
  | app _ _ hf ha => exact .app hf ha
  | binder q _ vs hv hb ih =>
    refine .app (.app (.leaf (by simp) (by simp)) ?_) ih
    clear ih hb
    induction vs with
    | nil => exact .leaf (by simp [eoList]) (by simp [eoList])
    | cons v vs ih =>
      rw [List.map_cons, eoList, QuantFreeVars.boundTerm (hv v (by simp))]
      exact .app (.app (.leaf (by simp) (by simp)) (.leaf (by simp) (by simp)))
        (ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)))

private theorem Tree.ne {t} (h : Tree t) : t ≠ .Stuck := by
  cases h with
  | leaf ht => exact ht
  | app => simp

private theorem Tree.parts {f a} (h : Tree (.Apply f a)) : Tree f ∧ Tree a := by
  cases h with
  | leaf _ ha => exact (ha _ _ rfl).elim
  | app hf ha => exact ⟨hf, ha⟩

private theorem Tree.isCons {t} (h : Tree t) : ∃ b, __is_cons_app t = .Boolean b := by
  induction h with
  | @leaf t ht ha =>
    rw [__is_cons_app.eq_3 _ ht ha]
    have ite (x : Bool) (y : Term) (hy : ∃ b, y = .Boolean b) :
        ∃ b, __eo_ite (.Boolean x) (.Boolean true) y = .Boolean b := by
      cases x
      · rwa [eo_ite_false]
      · exact ⟨true, rfl⟩
    rw [__eo_is_eq, __eo_is_eq, __eo_is_ok]
    exact ite _ _ (ite _ _ ⟨_, rfl⟩)
  | app _ _ ih _ => rw [__is_cons_app.eq_2]; exact ih

private theorem Tree.total {t s} (h : Tree t) (hs : s ≠ .Stuck) (c r : Bool) :
    ∃ b, __dt_find_cycle t s (.Boolean c) (.Boolean r) = .Boolean b := by
  induction h generalizing c r with
  | @leaf t ht ha =>
    rw [__dt_find_cycle.eq_5 _ _ _ _ ht hs (by simp) (by simp), eo_eq ht hs,
      __eo_l_1___dt_find_cycle.eq_6 _ _ _ _ ht hs (by simp) (fun f a e _ => ha f a e) (by simp)]
    cases decide (s = t) <;> exact ⟨_, rfl⟩
  | @app f a hf ha ihf iha =>
    rw [__dt_find_cycle.eq_5 _ _ _ _ (by simp) hs (by simp) (by simp), eo_eq (by simp) hs]
    cases decide (s = .Apply f a) with
    | true => exact ⟨r, rfl⟩
    | false =>
      rw [eo_ite_false]
      cases c with
      | false =>
        rw [__eo_l_1___dt_find_cycle.eq_6 _ _ _ _ (by simp) hs (by simp) (by simp) (by simp)]
        exact ⟨false, rfl⟩
      | true =>
        obtain ⟨ca, hc⟩ := ha.isCons
        obtain ⟨ba, hb⟩ := iha ca true
        obtain ⟨bf, hg⟩ := ihf true r
        rw [__eo_l_1___dt_find_cycle.eq_5 _ _ _ _ hs (by simp), hc, hb, hg]
        cases ba <;> exact ⟨_, rfl⟩

/- A strict occurrence in a constructor application. Moving along the left
spine keeps the same constructor, while descending into an argument needs
a new constructor check. -/
private inductive Below (s : Term) : Term → Prop
  | direct (f) : Below s (.Apply f s)
  | deeper {a} (f) (hc : __is_cons_app a = .Boolean true) (h : Below s a) : Below s (.Apply f a)
  | earlier {f} (a) (h : Below s f) : Below s (.Apply f a)

private theorem Below.lt {s t} (h : Below s t) : sizeOf s < sizeOf t := by
  induction h <;> simp only [Term.Apply.sizeOf_spec] <;> omega

private theorem searchApp {f a s : Term} (hs : s ≠ .Stuck) (h : Below s (.Apply f a)) (r : Bool) :
    __dt_find_cycle (.Apply f a) s (.Boolean true) (.Boolean r) =
      __eo_ite (__dt_find_cycle a s (__is_cons_app a) (.Boolean true)) (.Boolean true)
        (__dt_find_cycle f s (.Boolean true) (.Boolean r)) := by
  have hne : s ≠ .Apply f a := fun e => (Nat.ne_of_lt h.lt) (congrArg sizeOf e)
  rw [__dt_find_cycle.eq_5 _ _ _ _ (by simp) hs (by simp) (by simp), eo_eq (by simp) hs,
    decide_eq_false hne, eo_ite_false, __eo_l_1___dt_find_cycle.eq_5 _ _ _ _ hs (by simp)]

private theorem Below.found {s t} (h : Below s t) (ht : Tree t) (r : Bool) :
    s ≠ .Stuck ∧ __dt_find_cycle t s (.Boolean true) (.Boolean r) = .Boolean true := by
  induction h generalizing r with
  | direct f =>
    have hs := ht.parts.2.ne
    obtain ⟨b, hb⟩ := ht.parts.2.isCons
    refine ⟨hs, ?_⟩
    rw [searchApp hs (.direct f), hb, __dt_find_cycle.eq_5 _ _ _ _ hs hs (by simp) (by simp),
      eo_eq hs hs, decide_eq_true rfl, eo_ite_true, eo_ite_true]
  | deeper f hc h ih =>
    obtain ⟨hs, hh⟩ := ih ht.parts.2 true
    refine ⟨hs, ?_⟩
    rw [searchApp hs (.deeper f hc h), hc, hh, eo_ite_true]
  | earlier a h ih =>
    obtain ⟨hs, hh⟩ := ih ht.parts.1 r
    obtain ⟨c, hc⟩ := ht.parts.2.isCons
    obtain ⟨b, hb⟩ := ht.parts.2.total hs c true
    refine ⟨hs, ?_⟩
    rw [searchApp hs (.earlier a h), hc, hb, hh]
    cases b <;> rfl

private def InCtor (s t : Term) : Prop :=
  __is_cons_app t = .Boolean true ∧ Below s t

private theorem InCtor.fold {s f : Term} (h : InCtor s f) (xs : List Term) :
    InCtor s (xs.foldl Term.Apply f) := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact ih ⟨by rw [__is_cons_app.eq_2, h.1], .earlier x h.2⟩

private theorem inSpine {s f a : Term} {xs : List Term} (hc : __is_cons_app f = .Boolean true)
    (ha : a ∈ xs) (h : a = s ∨ InCtor s a) : InCtor s (xs.foldl Term.Apply f) := by
  induction xs generalizing f with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hc' : __is_cons_app (.Apply f x) = .Boolean true := by rw [__is_cons_app.eq_2, hc]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hb : Below s (.Apply f a) := by
        rcases h with rfl | ⟨hx, hh⟩
        · exact .direct _
        · exact .deeper _ hx hh
      exact InCtor.fold ⟨hc', hb⟩ xs
    · exact ih hc' hxs

private theorem fieldBelow {j : Nat} {t a : Node} {s : Term} (hj : cycleField? j t = some a)
    (h : a.toEo = s ∨ InCtor s a.toEo) : InCtor s t.toEo := by
  unfold cycleField? at hj
  split at hj
  · rename_i name d i cs
    split at hj
    · rename_i hi
      rw [consEo]
      apply inSpine _ (List.mem_map_of_mem (Array.mem_toList_iff.2 (Array.mem_of_getElem? hj))) h
      exact ctorTermOk hi
    · cases hj
  · rename_i a₁ a₂
    change InCtor s (mkNode .TUPLE #[a₁, a₂]).toEo
    rw [tupleEo]
    exact inSpine (xs := [a₁.toEo, a₂.toEo]) (f := .UOp .tuple) (by decide)
      (List.mem_map_of_mem (Array.mem_toList_iff.2 (Array.mem_of_getElem? hj))) h
  · cases hj

private theorem pathBelow {path : List Nat} {s t : Node} (hp : path.isEmpty = false)
    (h : followCycle? path t = some s) : InCtor s.toEo t.toEo := by
  induction path generalizing t with
  | nil => cases hp
  | cons j js ih =>
    rw [followCycle?] at h
    cases hj : cycleField? j t with
    | none => rw [hj] at h; cases h
    | some a =>
      rw [hj, Option.bind_some] at h
      apply fieldBelow hj
      cases js with
      | nil => exact .inl (congrArg Node.toEo (Option.some.inj h))
      | cons => exact .inr (ih rfl h)

theorem cycle_step {path : List Nat} {n m : Node} (h : shapeOk (.cycle path) n m = true) :
    __eo_prog_dt_cycle (eqFormula n m) = eqFormula n m := by
  change cycleOk path n m = true at h
  unfold cycleOk at h
  split at h
  · rename_i s t
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hp⟩, he⟩, ht⟩ := h
    obtain ⟨hc, hb⟩ := pathBelow hp he
    have hv := treeOfClean (QuantFreeVars.check_clean (.excluding {} {}) t ht)
    change __eo_prog_dt_cycle (eqFormula (eqNode s t) mkFalse) = eqFormula (eqNode s t) mkFalse
    rw [eqFormula, Template.toEo_eq, eqFormula, mkFalse, Node.toEo, Const.toEo, eoApp2, eoApp2,
      __eo_prog_dt_cycle.eq_1, hc, (hb.found hv false).2, requires_true]
  · cases h

end Telos.DtRewrite
