import Telos.Core.Theory.Quantifiers.Substitute
import TelosProofs.Core.Theory.Quantifiers.FreeVars
import TelosProofs.Core.Theory.Quantifiers.BinderHead

/-! Successful substitution on nodes produces Logos's simultaneous substitution. -/

open Eo Smtm SmtEval

namespace Telos.QuantSubstitute

open Node QuantFreeVars QuantBinderProof AciProof

def varTerm (v : BinderKey) : Term := .Var (.String (native_string_lit v.name)) (keySort v.sort)

private theorem varTerm_injective {a b : BinderKey} (h : varTerm a = varTerm b) : a = b := by
  obtain ⟨ha, hb⟩ := Term.Var.inj h
  have hn := stringLit_inj (Term.String.inj ha)
  have ht := keySort_inj hb
  cases a
  cases b
  simp_all

private def keys (σ : Bindings) : List Term := σ.map fun p => varTerm p.1
private def terms (σ : Bindings) : List Term := σ.map fun p => p.2.toEo

private structure Plan where
  bs : Bindings
  rename : Bool

private def Plan.subst (σ : Plan) := Substitution.ofList σ.bs σ.rename

private def substitute (σ : Plan) (bound : List BinderKey) (f : Term) : Term :=
  __substitute_simul_rec (.Boolean σ.rename) f (eoList (keys σ.bs)) (eoList (terms σ.bs))
    (eoList (bound.map varTerm))

private structure Result (σ : Plan) (bound : List BinderKey) (a b : Term) : Prop where
  source : Shape a
  target : Shape b
  nonstuck : b ≠ .Stuck
  computes : substitute σ bound a = b

private theorem atomResult {σ bound a} (ha : Atom a) : Result σ bound a a := by
  refine ⟨ha.shape, ha.shape, ha.neStuck, ?_⟩
  unfold substitute
  rw [__substitute_simul_rec.eq_9 _ _ _ _ _ (by simp) ha.neStuck (fun _ _ _ _ => ha.app _ _)
    ha.app ha.var (eoList_ne _) (eoList_ne _) (eoList_ne _)]
  change __eo_requires (__is_closed_rec a (eoList [])) _ _ = _
  rw [ha.closed [] (by simp), requires_true]

private theorem opResult {σ bound} (op : UserOp) : Result σ bound (.UOp op) (.UOp op) :=
  atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem op1Result {σ bound} (op : UserOp1) (arg : Term) :
    Result σ bound (.UOp1 op arg) (.UOp1 op arg) :=
  atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem op2Result {σ bound} (op : UserOp2) (a b : Term)
    (hop : op ≠ ._at_quantifiers_skolemize) : Result σ bound (.UOp2 op a b) (.UOp2 op a b) := by
  apply atomResult
  refine ⟨by simp, by simp, by simp, fun bs _ => ?_⟩
  cases op <;> first | contradiction | (cases bs <;> rfl)

private theorem Result.apply {σ bound f f' a a'} (hf : Result σ bound f f') (ha : Result σ bound a a') :
    Result σ bound (.Apply f a) (.Apply f' a') := by
  have shape {f a : Term} (hf : Shape f) (ha : Shape a) : Shape (.Apply f a) :=
    ⟨by simp, fun _ e => hf.head (Term.Apply.inj e).1,
      fun _ _ e => hf.consHead _ (Term.Apply.inj e).1, fun _ _ _ e => ha.list _ _ (Term.Apply.inj e).2⟩
  refine ⟨shape hf.source ha.source, shape hf.target ha.target, by simp, ?_⟩
  unfold substitute
  rw [__substitute_simul_rec.eq_7 _ _ _ _ _ _ hf.source.binder (by simp) (eoList_ne _)
    (eoList_ne _) (eoList_ne _)]
  change __eo_mk_apply (substitute σ bound f) (substitute σ bound a) = _
  rw [hf.computes, ha.computes, mk_apply hf.nonstuck ha.nonstuck]

private theorem findNeg {v : Term} (hv : v ≠ .Stuck) (vs : List Term)
    (hs : ∀ w ∈ vs, w ≠ .Stuck) :
    __eo_is_neg (__eo_list_find .__eo_List_cons (eoList vs) v) = .Boolean (decide (v ∉ vs)) := by
  rw [__eo_list_find, isList, requires_true]
  by_cases hm : v ∈ vs
  · obtain ⟨j, hj, he⟩ := findPresent hv vs hs hm 0 (by decide)
    rw [he]
    simp [__eo_is_neg, native_zlt, Int.not_lt.mpr hj, hm]
  · rw [findMissing hv vs (fun w hw => ⟨hs w hw, fun e => hm (e.symm ▸ hw)⟩)]
    simp [hm, __eo_is_neg, native_zlt]

private def lookupAddress (σ : Bindings) (v : BinderKey) (offset : Int) : Prop :=
  let found := __eo_list_find_rec (eoList (keys σ)) (varTerm v) (.Numeral offset)
  match (Substitution.ofList σ).lookup[v]? with
  | none => found = .Numeral (-1)
  | some t => ∃ i : Nat, found = .Numeral (offset + i) ∧
      (terms σ)[i]? = some t.toEo ∧ t ∈ σ.map Prod.snd

private theorem lookupAddress_sound (σ : Bindings) (v : BinderKey) (offset : Int) :
    lookupAddress σ v offset := by
  induction σ generalizing offset with
  | nil =>
    unfold lookupAddress
    simp only [Substitution.ofList, List.foldr_nil, Std.HashMap.getElem?_empty, keys, List.map_nil]
    exact findMissing (by simp [varTerm]) [] (by simp) offset
  | cons p σ ih =>
    obtain ⟨w, t⟩ := p
    unfold lookupAddress
    simp only [keys, terms, List.map_cons, Substitution.ofList, List.foldr_cons, Std.HashMap.getElem?_insert]
    by_cases h : w = v
    · subst w
      simp only [beq_self_eq_true, ite_true]
      refine ⟨0, ?_, rfl, by simp⟩
      rw [eoList, __eo_list_find_rec.eq_4 _ _ _ _ _ (by simp [varTerm]) (by simp),
        eo_eq_self (by simp [varTerm]), eo_ite_true]
      simp
    · rw [ite_eq_right (fun he => h (eq_of_beq he))]
      have hne : varTerm v ≠ varTerm w := fun he => h (varTerm_injective he.symm)
      have hv : varTerm v ≠ .Stuck := by simp [varTerm]
      have hw : varTerm w ≠ .Stuck := by simp [varTerm]
      rw [eoList, __eo_list_find_rec.eq_4 _ _ _ _ _ hv (by simp), eo_eq hw hv,
        decide_eq_false hne, eo_ite_false]
      have ht := ih (offset + 1)
      change (match (Substitution.ofList σ).lookup[v]? with
        | none => _ = _
        | some _ => ∃ _ : Nat, _ ∧ _ ∧ _) at ht
      change (match (Substitution.ofList σ).lookup[v]? with
        | none => _ = _
        | some _ => ∃ _ : Nat, _ ∧ _ ∧ _)
      cases he : (Substitution.ofList σ).lookup[v]? with
      | none =>
        rw [he] at ht
        exact ht
      | some r =>
        rw [he] at ht
        obtain ⟨i, hi, hv, hm⟩ := ht
        refine ⟨i + 1, ?_, hv, List.mem_cons_of_mem _ hm⟩
        change __eo_list_find_rec (eoList (keys σ)) (varTerm v) (.Numeral (offset + 1)) = _
        rw [hi, show offset + 1 + (i : Int) = offset + (↑(i + 1) : Int) by omega]

private theorem varResult (σ : Plan) (bound : List BinderKey) (v : BinderKey) (n : Node)
    (hn : n.toEo = varTerm v) (hc : ∀ t ∈ σ.bs.map Prod.snd, ∃ scope, Clean scope t.toEo) :
    Result σ bound (varTerm v)
      ((if bound.contains v then n else (Substitution.ofList σ.bs).lookup[v]?.getD n).toEo) := by
  have shape : Shape (varTerm v) := ⟨by simp [varTerm], by simp [varTerm], by simp [varTerm], by simp [varTerm]⟩
  have hnv : varTerm v ≠ .Stuck := by simp [varTerm]
  have hstep : substitute σ bound (varTerm v) =
      __eo_ite (.Boolean (!bound.contains v))
        (__eo_ite (__eo_is_neg (__eo_list_find .__eo_List_cons (eoList (keys σ.bs)) (varTerm v)))
          (varTerm v) (__assoc_nil_nth .__eo_List_cons (eoList (terms σ.bs))
            (__eo_list_find .__eo_List_cons (eoList (keys σ.bs)) (varTerm v)))) (varTerm v) := by
    unfold substitute
    have hb : varTerm v ∈ bound.map varTerm ↔ v ∈ bound := by
      exact ⟨fun h => by obtain ⟨w, hw, he⟩ := List.mem_map.mp h; exact varTerm_injective he ▸ hw,
        fun h => List.mem_map_of_mem h⟩
    rw [show varTerm v = .Var (.String (native_string_lit v.name)) (keySort v.sort) from rfl,
      __substitute_simul_rec.eq_8 _ _ _ _ _ _ (by simp) (eoList_ne _) (eoList_ne _) (eoList_ne _)]
    change __eo_ite (__eo_is_neg (__eo_list_find .__eo_List_cons (eoList (bound.map varTerm)) (varTerm v))) _ _ = _
    rw [findNeg hnv (bound.map varTerm)
      (by intro a ha; obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha; simp [varTerm])]
    rw [List.contains_eq_mem, show decide (varTerm v ∉ bound.map varTerm) = !decide (v ∈ bound) by
      by_cases h : v ∈ bound <;> simp [hb, h]]
  cases hb : bound.contains v with
  | true =>
    rw [ite_eq_left rfl, hn]
    exact ⟨shape, shape, hnv, by rw [hstep, hb]; rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ha := lookupAddress_sound σ.bs v 0
    unfold lookupAddress at ha
    cases he : (Substitution.ofList σ.bs).lookup[v]? with
    | none =>
      rw [he] at ha
      change Result σ bound (varTerm v) n.toEo
      rw [hn]
      refine ⟨shape, shape, hnv, ?_⟩
      rw [hstep, hb]
      change __eo_ite (.Boolean true) _ _ = _
      rw [eo_ite_true, __eo_list_find, isList, requires_true, ha]
      rfl
    | some t =>
      rw [he] at ha
      obtain ⟨i, hi, hv, hm⟩ := ha
      obtain ⟨mode, ht⟩ := hc t hm
      refine ⟨shape, ht.shape, ht.neStuck, ?_⟩
      rw [hstep, hb]
      change __eo_ite (.Boolean true) _ _ = _
      rw [eo_ite_true, __eo_list_find, isList, requires_true, hi, Int.zero_add]
      have hneg : __eo_is_neg (.Numeral (i : Int)) = .Boolean false := by
        simp [__eo_is_neg, native_zlt]
      rw [hneg, eo_ite_false, listNth hv]
      rfl

private theorem scopeCapture {rs vs : List Node}
    (hb : ∀ v ∈ vs, isBoundVar v = true)
    (hr : ∀ r ∈ rs, QuantFreeVars.check (Std.HashSet.ofList (vs.map binderKey)) r = true) :
    __contains_atomic_term_list_free_rec (eoList (rs.map Node.toEo)) (eoList (vs.map Node.toEo))
      Term.__eo_List_nil = .Boolean false := by
  induction rs with
  | nil =>
    rw [List.map_nil, eoList, __contains_atomic_term_list_free_rec.eq_7 .__eo_List_nil _ _ (by simp) (by simp)
      (by simp) (by simp) (eoList_ne _) (by simp)]
    rfl
  | cons r rs ih =>
    have hc := hr r (by simp)
    have hf := QuantFreeVars.sound hc (binderTargets hb) []
    have hn := (check_clean _ r hc).shape.list
    rw [List.map_cons, eoList, __contains_atomic_term_list_free_rec.eq_5 _ _ _ _
      (fun _ x xs he => hn x xs (Term.Apply.inj he).2) (eoList_ne _) (by simp),
      __contains_atomic_term_list_free_rec.eq_5 _ _ _ _ (by simp) (eoList_ne _) (by simp)]
    rw [__contains_atomic_term_list_free_rec.eq_7 .__eo_List_cons _ _ (by simp) (by simp) (by simp)
      (by simp) (eoList_ne _) (by simp)]
    change __eo_ite (__eo_ite (.Boolean false) _ (__contains_atomic_term_list_free_rec _ _ (eoList []))) _ _ = _
    rw [eo_ite_false, hf, eo_ite_false, ih (fun t ht => hr t (by simp [ht]))]

private theorem Result.binder {σ : Plan} {bound vs a b} (hrn : σ.rename = false) (h : Result σ (vs ++ bound) a b) (q : UserOp)
    (hr : __contains_atomic_term_list_free_rec (eoList (terms σ.bs)) (eoList (vs.map varTerm))
      Term.__eo_List_nil = .Boolean false) :
    Result σ bound (eoApp2 q (eoList (vs.map varTerm)) a) (eoApp2 q (eoList (vs.map varTerm)) b) := by
  match vs with
  | [] =>
    have hnil : Result σ bound .__eo_List_nil .__eo_List_nil :=
      atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
    exact ((opResult q).apply hnil).apply h
  | v :: vs =>
    let ts := (v :: vs).map varTerm
    have shape (t : Term) (ht : Shape t) : Shape (eoApp2 q (eoList ts) t) :=
      ⟨by simp [eoApp2], by simp [eoApp2], by simp [eoApp2],
        fun _ _ _ he => ht.list _ _ (Term.Apply.inj he).2⟩
    refine ⟨shape _ h.source, shape _ h.target, by simp [eoApp2], ?_⟩
    unfold substitute
    rw [eoApp2, List.map_cons, eoList, __substitute_simul_rec.eq_6 _ _ _ _ _ _ _ _ (by simp)
      (eoList_ne _) (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__contains_atomic_term_list_free_rec (eoList (terms σ.bs)) (eoList ts)
      Term.__eo_List_nil) _ (__eo_ite _ _
        (__eo_mk_apply _ (__substitute_simul_rec _ _ _ _
          (__eo_list_concat .__eo_List_cons (eoList ts) (eoList (bound.map varTerm)))))) = _
    rw [hr, requires_self (by simp), hrn, eo_ite_false, concatBinders]
    have hbs : ts ++ bound.map varTerm = ((v :: vs) ++ bound).map varTerm := by rw [List.map_append]
    rw [hbs]
    have hh := h.computes
    unfold substitute at hh
    rw [hrn] at hh
    rw [hh, mk_apply (by simp) h.nonstuck]
    rfl

private theorem renameList (σ : Plan) (bound : List BinderKey) (vs : List Node)
    (hv : ∀ v ∈ vs, isBoundVar v = true)
    (ht : ∀ t ∈ σ.bs.map Prod.snd, ∃ mode, Clean mode t.toEo) :
    substitute σ bound (eoList (vs.map Node.toEo)) =
      eoList ((vs.map (σ.subst.replace bound)).map Node.toEo) := by
  induction vs with
  | nil =>
    exact (atomResult (a := .__eo_List_nil)
      ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩).computes
  | cons v vs ih =>
    have he : v.toEo = varTerm (binderKey v) := boundTerm (hv v (by simp))
    have hr : Result σ bound v.toEo (σ.subst.replace bound v).toEo := by
      rw [he]
      exact varResult σ bound _ v he ht
    have htail := ih (fun w hw => hv w (by simp [hw]))
    have hc := hr.computes
    unfold substitute at hc htail ⊢
    rw [List.map_cons, eoList, __substitute_simul_rec.eq_7 _ _ _ _ _ _
      (fun _ _ _ he => hr.source.list _ _ (Term.Apply.inj he).2) (by simp)
      (eoList_ne _) (eoList_ne _) (eoList_ne _)]
    rw [__substitute_simul_rec.eq_7 _ _ _ _ _ _ (by simp) (by simp)
      (eoList_ne _) (eoList_ne _) (eoList_ne _), hc, htail]
    have hcons : substitute σ bound .__eo_List_cons = .__eo_List_cons := by
      unfold substitute
      rw [__substitute_simul_rec.eq_9 _ _ _ _ _ (by simp) (by simp) (by simp)
        (by simp) (by simp) (eoList_ne _) (eoList_ne _) (eoList_ne _)]
      rfl
    unfold substitute at hcons
    rw [hcons, mk_apply (by simp) hr.nonstuck, mk_apply (by simp) (eoList_ne _)]
    rfl

private theorem Result.renameBinder {σ : Plan} {bound a b} {vs : Array Node}
    (h : Result σ bound a b) (hrn : σ.rename = true) (q : UserOp)
    (hv : ∀ v ∈ vs.toList, isBoundVar v = true)
    (ht : ∀ t ∈ σ.bs.map Prod.snd, ∃ mode, Clean mode t.toEo)
    (hr : __contains_atomic_term_list_free_rec (eoList (terms σ.bs)) (eoList (vs.toList.map Node.toEo))
      Term.__eo_List_nil = .Boolean false) :
    Result σ bound (eoApp2 q (eoList (vs.toList.map Node.toEo)) a)
      (eoApp2 q (eoList ((vs.map (σ.subst.replace bound)).toList.map Node.toEo)) b) := by
  rw [Array.toList_map]
  have hl := renameList σ bound vs.toList hv ht
  cases vs with
  | mk vs =>
    cases vs with
    | nil =>
      have hnil : Result σ bound .__eo_List_nil .__eo_List_nil :=
        atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
      exact ((opResult q).apply hnil).apply h
    | cons v vs =>
      have shape (xs : List Term) (t : Term) (ht : Shape t) : Shape (eoApp2 q (eoList xs) t) :=
        ⟨by simp [eoApp2], by simp [eoApp2], by simp [eoApp2],
          fun _ _ _ he => ht.list _ _ (Term.Apply.inj he).2⟩
      refine ⟨shape _ _ h.source, shape _ _ h.target, by simp [eoApp2], ?_⟩
      have hb := h.computes
      unfold substitute at hl hb ⊢
      simp only [List.map_cons, eoList] at hl hr ⊢
      rw [eoApp2, __substitute_simul_rec.eq_6 _ _ _ _ _ _ _ _ (by simp)
        (eoList_ne _) (eoList_ne _) (eoList_ne _), hr, requires_self (by simp), hl, hb,
        hrn, eo_ite_true, mk_apply (show Term.UOp q ≠ .Stuck by simp) (by simp),
        mk_apply (by simp) h.nonstuck]
      rfl

private theorem typeResult (σ : Plan) (bound : List BinderKey) (T : TypeNode) : Result σ bound T.toEo T.toEo := by
  cases T <;> rw [TypeNode.toEo]
  all_goals repeat' first | apply opResult | apply Result.apply | apply typeResult σ bound
  all_goals exact atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem typedListNil {σ bound T} (h : (TypeNode.ofSmt T).isSome = true) :
    Result σ bound (typedNilOfType ._at__at_TypedList_cons T) (typedNilOfType ._at__at_TypedList_cons T) := by
  have ht : T ≠ .None := by rintro rfl; simp [TypeNode.ofSmt] at h
  rw [typedNilOfType, ite_eq_right ht, TypeNode.eoOfSmt]
  cases he : TypeNode.ofSmt T with
  | some ty => exact (opResult _).apply (typeResult σ bound ty)
  | none => simp [he] at h

private theorem foldResult {σ bound} {f g : Term} (hf : Result σ bound f g) {xs ys : List Term}
    (hs : List.Forall₂ (Result σ bound) xs ys) :
    Result σ bound (xs.foldl Term.Apply f) (ys.foldl Term.Apply g) := by
  induction hs generalizing f g with
  | nil => exact hf
  | cons h _ ih => exact ih (hf.apply h)

private theorem chainResult {σ bound} {op : UserOp} {n : Term} (hn : Result σ bound n n)
    {xs ys : List Term} (hs : List.Forall₂ (Result σ bound) xs ys) :
    Result σ bound (eoRightAssocNil op n xs) (eoRightAssocNil op n ys) := by
  induction hs with
  | nil => exact hn
  | cons h _ ih => exact ((opResult op).apply h).apply ih

private def Ready (σ : Plan) (bound : List BinderKey) : AppShape → Prop
  | .spine head _ | .rightAssocNil _ (.const head) => Result σ bound head head
  | _ => True

private theorem kindReady (σ : Plan) (bound : List BinderKey) (k : Kind) : Ready σ bound k.eoShape := by
  cases k <;> simp only [Kind.eoShape, Ready]
  all_goals first
    | trivial
    | exact opResult _
    | exact (opResult _).apply (atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩)
    | exact atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem indexedReady (σ : Plan) (bound : List BinderKey) (k : Kind) (is : List Int) :
    Ready σ bound (indexedEoShape k is) := by
  unfold indexedEoShape
  split <;> first | trivial | exact op1Result _ _ | exact op2Result _ _ _ (by simp)

private theorem skolemReady (σ : Plan) (bound : List BinderKey) (id : SkolemId) : Ready σ bound id.eoShape := by
  cases id <;> simp only [SkolemId.eoShape, Ready] <;> first | trivial | exact opResult _

noncomputable def firstType (cs : Array Node) : SmtType :=
  (cs[0]?.map smtTypeF).getD .None

noncomputable def compatibleShape (shape : AppShape) (cs ds : Array Node) : Bool :=
  shapeOk cs shape && shapeOk ds shape &&
    match shape with
    | .rightAssocNil _ .typed | .typedList _ => firstType cs == firstType ds
    | _ => true

private theorem compatible_sound {k : Kind} {cs ds : Array Node}
    (h : compatible k cs ds = true) : compatibleShape k.eoShape cs ds = true := by
  unfold compatible at h
  obtain ⟨hsize, hk⟩ := Bool.and_eq_true_iff.mp h
  have hsize := eq_of_beq hsize
  simp only [compatibleShape, Bool.and_eq_true]
  by_cases ht : k.hasTypedList = true
  · simp only [kindOk, ht, ↓reduceIte, Bool.and_eq_true, Option.any_eq_true,
      Option.all_some, beq_iff_eq] at hk
    obtain ⟨hn, t, hc, ha, hd⟩ := hk
    refine ⟨⟨kindOk_shape ?_, kindOk_shape ?_⟩, ?_⟩
    · simpa [kindOk, ht, hn, hc] using ha
    · simpa [kindOk, ht, ← hsize, hn, hd] using ha
    · have he : firstType cs = firstType ds :=
        (firstChecked_sound hc).trans (firstChecked_sound hd).symm
      split <;> simp [he]
  · have hc : kindOk k cs = true := by simpa [kindOk, ht] using hk
    have hd : kindOk k ds = true := by simpa [kindOk, ht, ← hsize] using hk
    refine ⟨⟨kindOk_shape hc, kindOk_shape hd⟩, ?_⟩
    cases k <;> first | rfl | contradiction

private theorem skolem_compatible {id : SkolemId} {cs ds : Array Node}
    (hid : ¬(id == .QUANTIFIERS_SKOLEMIZE || id == .RE_UNFOLD_POS_COMPONENT) = true)
    (hc : (cs.size == id.numCacheVals && ds.size == id.numCacheVals) = true) :
    compatibleShape id.eoShape cs ds = true := by
  simp only [Bool.or_eq_true, not_or] at hid
  rw [Bool.and_eq_true] at hc
  simp only [compatibleShape, skolem_shape hid.1 hid.2 hc.1, skolem_shape hid.1 hid.2 hc.2,
    Bool.true_and]
  cases id <;> rfl

private theorem indexed_compatible {k : Kind} {is : List Int} {cs ds : Array Node}
    (hc : (cs.size == ds.size && indexedOk k is cs.size) = true) :
    compatibleShape (indexedEoShape k is) cs ds = true := by
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  have hd := hc.2
  rw [hc.1] at hd
  simp only [compatibleShape, indexedOk_shape hc.2, indexedOk_shape hd, Bool.true_and]
  split <;> try rfl
  all_goals rename_i he; unfold indexedEoShape at he; split at he <;> contradiction

private theorem shapeResult {σ bound shape} {cs ds : Array Node} (hf : Ready σ bound shape)
    (hc : compatibleShape shape cs ds = true)
    (hs : List.Forall₂ (Result σ bound) (cs.toList.map Node.toEo) (ds.toList.map Node.toEo)) :
    Result σ bound (shape.toEo (cs.toList.map Node.toEo)) (shape.toEo (ds.toList.map Node.toEo)) := by
  simp only [compatibleShape, Bool.and_eq_true_iff] at hc
  obtain ⟨⟨hc, hd⟩, ht⟩ := hc
  cases shape with
  | spine head arity =>
    have ha : arity.accepts (cs.toList.map Node.toEo).length = true := by simpa [shapeOk] using hc
    have hb : arity.accepts (ds.toList.map Node.toEo).length = true := by simpa [shapeOk] using hd
    simpa only [AppShape.toEo, ite_eq_left ha, ite_eq_left hb] using foldResult hf hs
  | rightAssocNil op nil =>
    cases nil with
    | const =>
      have ha : 2 ≤ (cs.toList.map Node.toEo).length := by simpa [shapeOk] using hc
      have hb : 2 ≤ (ds.toList.map Node.toEo).length := by simpa [shapeOk] using hd
      simpa only [AppShape.toEo, ite_eq_left ha, ite_eq_left hb, Nil.eval] using chainResult hf hs
    | typed =>
      obtain ⟨ha, ha'⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hb, _⟩ := Bool.and_eq_true_iff.mp hd
      have ha : 2 ≤ (cs.toList.map Node.toEo).length := by simpa using ha
      have hb : 2 ≤ (ds.toList.map Node.toEo).length := by simpa using hb
      have he : firstType cs = firstType ds := beq_iff_eq.mp ht
      simp only [AppShape.toEo, ite_eq_left ha, ite_eq_left hb, Nil.eval, typedNil]
      change Result σ bound (eoRightAssocNil op (typedNilOfType op (termTy _)) _)
        (eoRightAssocNil op (typedNilOfType op (termTy _)) _)
      rw [firstType_eq, firstType_eq, show (ds[0]?.map smtTypeF).getD .None = (cs[0]?.map smtTypeF).getD .None from he.symm]
      exact chainResult (atomResult (typedNilAtom ha')) hs
  | typedList op =>
    obtain ⟨ha, ha'⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hb, _⟩ := Bool.and_eq_true_iff.mp hd
    have ha : 2 ≤ (cs.toList.map Node.toEo).length := by simpa using ha
    have hb : 2 ≤ (ds.toList.map Node.toEo).length := by simpa using hb
    have he : firstType cs = firstType ds := beq_iff_eq.mp ht
    simp only [AppShape.toEo, ite_eq_left ha, ite_eq_left hb, eoApp1, typedNil]
    change Result σ bound (.Apply _ (eoRightAssocNil _ (typedNilOfType _ (termTy _)) _))
      (.Apply _ (eoRightAssocNil _ (typedNilOfType _ (termTy _)) _))
    rw [firstType_eq, firstType_eq, show (ds[0]?.map smtTypeF).getD .None = (cs[0]?.map smtTypeF).getD .None from he.symm]
    exact (opResult op).apply (chainResult (typedListNil ha') hs)
  | binder | binderList | none => simp [shapeOk] at hc

private theorem nodeOpResult {σ bound k f} {cs ds : Array Node} (h : nodeOpOk k f cs.size = true)
    (hf : Result σ bound f.toEo f.toEo)
    (hs : List.Forall₂ (Result σ bound) (cs.toList.map Node.toEo) (ds.toList.map Node.toEo)) :
    Result σ bound ((nodeEoShape k f.toEo).toEo (cs.toList.map Node.toEo))
      ((nodeEoShape k f.toEo).toEo (ds.toList.map Node.toEo)) := by
  have hlen : cs.size = ds.size := by simpa using hs.length_eq
  have applySpine {a arity} (ha : Result σ bound a a) (hc : arity.accepts cs.size = true) :
      Result σ bound ((AppShape.spine a arity).toEo (cs.toList.map Node.toEo))
        ((AppShape.spine a arity).toEo (ds.toList.map Node.toEo)) := by
    have hd : arity.accepts ds.size = true := by rwa [← hlen]
    exact shapeResult ha (by simp [compatibleShape, shapeOk, hc, hd]) hs
  unfold nodeEoShape
  split
  · apply applySpine hf
    cases f
    all_goals simp only [nodeOpOk] at h
    all_goals first
      | (rw [Node.toEo]; simpa [isFnSkolemTerm, Arity.accepts] using h)
      | (rw [beq_iff_eq.mp h]; split <;> rfl)
  · exact applySpine hf (by simp [Arity.accepts])
  · exact applySpine hf h
  · exact applySpine (op1Result _ _) h
  · exact applySpine (op1Result _ _) h
  · unfold nodeOpOk at h
    split at h <;> first | contradiction | simp_all

private theorem checkList {σ : Plan} {bound : List BinderKey} {n : Node} {ds}
    (cs : List {c : Node // sizeOf c < sizeOf n})
    (hc : cs.mapM (fun c => runIn σ.subst bound c.1) = some ds)
    (ih : ∀ (c : {c : Node // sizeOf c < sizeOf n}) d,
      runIn σ.subst bound c.1 = some d → Result σ bound c.1.toEo d.toEo) :
    List.Forall₂ (Result σ bound) (cs.map (fun c => c.1.toEo)) (ds.map Node.toEo) := by
  induction cs generalizing ds with
  | nil => cases hc; exact .nil
  | cons c cs ihcs =>
    cases hr : runIn σ.subst bound c.1 with
    | none => simp [List.mapM_cons, hr] at hc
    | some d =>
      cases ht : cs.mapM (fun c => runIn σ.subst bound c.1) with
      | none => simp [List.mapM_cons, hr, ht] at hc
      | some tail =>
        simp [List.mapM_cons, hr, ht] at hc
        subst ds
        exact .cons (ih c d hr) (ihcs ht)

theorem binderParts_shape {cs : List Node} {vs body rest}
    (h : binderParts cs = some (vs, body, rest)) :
    cs = .app (.kind .BOUND_VAR_LIST) vs :: body :: rest := by
  unfold binderParts at h
  split at h <;> cases h
  rfl

private theorem skolemAtom {id : SkolemId} {cs : Array Node}
    (hid : (id == .QUANTIFIERS_SKOLEMIZE || id == .RE_UNFOLD_POS_COMPONENT) = true)
    (h : QuantFreeVars.check {} (.skolem id cs) = true) : Atom (Node.skolem id cs).toEo := by
  have hc := check_clean _ _ h
  rw [Node.toEo] at hc ⊢
  unfold SkolemId.toEo at hc ⊢
  split at hc <;> simp_all only [Bool.or_eq_true, beq_iff_eq]
  · exact hc.uop2Atom
  · exact hc.uop3Atom
  · rcases hid with rfl | rfl <;> exact (hc.neStuck rfl).elim

private theorem runResult (σ : Plan) (bound : List BinderKey) (n m : Node)
    (ht : ∀ t ∈ σ.bs.map Prod.snd, ∃ mode, Clean mode t.toEo)
    (h : runIn σ.subst bound n = some m) :
    Result σ bound n.toEo m.toEo := by
  have go (p : Layout n) (hp : layout σ.subst bound n = some p) :
      ∃ ds, p.rebuild ds = some m ∧
        List.Forall₂ (Result σ (p.binders ++ bound)) (p.children.map fun c => c.1.toEo) (ds.map Node.toEo) := by
    rw [runIn, hp] at h
    change (p.children.mapM (fun c => runIn σ.subst (p.binders ++ bound) c.1)).bind p.rebuild =
      some m at h
    obtain ⟨ds, hl, hb⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨ds, hb, checkList _ hl (fun c d hc => runResult σ _ c.1 d ht hc)⟩
  cases n with
  | const c =>
    rw [runIn, layout] at h
    split at h
    next hc =>
      simp [fixed] at h
      subst m
      rw [Node.toEo]
      exact atomResult (constAtom hc)
    next => cases h
  | var name ty =>
    rw [runIn, layout] at h
    simp [fixed] at h
    subst m
    rw [Node.toEo]
    exact atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
  | boundVar name ty =>
    rw [runIn, layout] at h
    let n := Node.boundVar name ty
    let v := binderKey n
    change some (if bound.contains v then n else σ.subst.lookup[v]?.getD n) = some m at h
    have hv : n.toEo = varTerm v := boundTerm rfl
    obtain rfl := Option.some.inj h
    rw [show (Node.boundVar name ty).toEo = varTerm v from hv]
    exact varResult σ bound v n hv ht
  | skolem id cs =>
    by_cases hid : (id == .QUANTIFIERS_SKOLEMIZE || id == .RE_UNFOLD_POS_COMPONENT) = true
    · rw [runIn, layout, ite_eq_left hid] at h
      split at h
      next hc =>
        simp [fixed] at h
        subst m
        exact atomResult (skolemAtom hid hc)
      next => cases h
    · obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout, ite_eq_right hid])
      dsimp only at hb
      split at hb
      next hc =>
        cases hb
        have hc : compatibleShape id.eoShape cs ds.toArray = true :=
          skolem_compatible hid (by simpa using hc)
        have hready := shapeResult (skolemReady σ bound id) hc
          (by simpa [skolemChildren, List.map_map, List.attach_map_val] using hs)
        have hshape : ∀ es : List Term, id.toEo es = id.eoShape.toEo es := by
          intro es
          unfold SkolemId.toEo
          split
          · cases hc
          · cases hc
          · rfl
        rw [Node.toEo, Node.toEo]
        simp only [Array.toList_attach, List.attachWith_map_val, hshape]
        exact hready
      next => cases hb
  | app op cs =>
    cases op with
    | kind k =>
      by_cases hk : (k == .FORALL || k == .EXISTS) = true
      · have hkind : k = .FORALL ∨ k = .EXISTS := by simpa using hk
        cases hparts : binderParts cs.toList with
        | none => rw [runIn, layout, ite_eq_left hk, hparts] at h; cases h
        | some data =>
          obtain ⟨vs, body, rest⟩ := data
          have he : cs.toList = .app (.kind .BOUND_VAR_LIST) vs :: body :: rest := binderParts_shape hparts
          let binders := vs.toList.map binderKey
          let vars := Std.HashSet.ofList binders
          have hg : (decide (rest.length ≤ 1) && vs.toList.all isBoundVar &&
              σ.subst.terms.all (QuantFreeVars.check vars)) = true := by
            rw [runIn, layout, ite_eq_left hk, hparts] at h
            dsimp only [bind, Option.bind] at h
            by_contra hn
            rw [ite_eq_right hn] at h
            cases h
          obtain ⟨ds, hb, hs⟩ := go _ (by
            rw [layout, ite_eq_left hk, hparts]
            dsimp only [bind, Option.bind]
            rw [ite_eq_left hg])
          dsimp only at hb hs
          have hs' : List.Forall₂ (Result σ ((if σ.subst.rename then [] else binders) ++ bound)) [body.toEo] (ds.map Node.toEo) := by
            simpa [appChildren, he] using hs
          cases ds with
          | nil => cases hb
          | cons b ds =>
            cases ds with
            | nil =>
              cases hb
              change (decide (rest.length ≤ 1) && vs.toList.all isBoundVar &&
                (σ.bs.map Prod.snd).all (QuantFreeVars.check vars)) = true at hg
              simp only [Bool.and_eq_true_iff] at hg
              obtain ⟨⟨hlen, hvs⟩, hcap⟩ := hg
              have hv := List.all_eq_true.mp hvs
              have heo : binders.map varTerm = vs.toList.map Node.toEo := by
                rw [List.map_map]
                exact List.map_congr_left (fun v hv' => (boundTerm (hv v hv')).symm)
              obtain rfl : cs = ⟨.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩ := Array.toList_inj.mp he
              rw [QuantRewrite.binderEo hkind _ _ _ (of_decide_eq_true hlen),
                QuantRewrite.binderEo hkind _ _ _ (of_decide_eq_true hlen)]
              cases hs' with
              | cons hsub _ =>
                have hcapture := scopeCapture hv (List.all_eq_true.mp hcap)
                have hterms : eoList ((σ.bs.map Prod.snd).map Node.toEo) = eoList (terms σ.bs) := by
                  simp [terms, List.map_map, Function.comp_def]
                rw [hterms] at hcapture
                cases hr : σ.rename with
                | false =>
                  simp only [Plan.subst, Substitution.ofList, hr, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
                  rw [← heo] at hcapture
                  simpa only [heo] using hsub.binder hr _ hcapture
                | true =>
                  have hr' : σ.subst.rename = true := hr
                  simp only [hr', ite_true, List.nil_append] at hsub ⊢
                  exact hsub.renameBinder hr _ hv ht hcapture
            | cons other ds => cases hb
      · obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout, ite_eq_right hk])
        dsimp only at hb
        split at hb
        next hc =>
          cases hb
          rw [toEo_app, toEo_app]
          exact shapeResult (kindReady _ _ k) (compatible_sound hc)
            (by simpa [appChildren, List.map_map, List.attach_map_val] using hs)
        next => cases hb
    | indexed k is =>
      obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout])
      dsimp only at hb
      split at hb
      next hc =>
        cases hb
        rw [toEo_app, toEo_app]
        exact shapeResult (cs := cs) (ds := ds.toArray) (indexedReady _ _ k is.toList)
          (indexed_compatible (by simpa using hc))
          (by simpa [appChildren, List.map_map, List.attach_map_val] using hs)
      next => cases hb
    | node k f =>
      by_cases hk : nodeOpOk k f cs.size = true
      · obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout, ite_eq_left hk])
        cases ds with
        | nil => cases hb
        | cons g ds =>
          dsimp only at hb hs
          split at hb
          next he =>
            cases hb
            have hgf := beq_iff_eq.mp he
            subst g
            rw [toEo_app, toEo_app]
            cases hs with
            | cons hf hs =>
              exact nodeOpResult hk hf
                (by simpa [appChildren, List.map_map, List.attach_map_val] using hs)
          next => cases hb
      · rw [runIn, layout, ite_eq_right hk] at h
        cases h
termination_by sizeOf n
decreasing_by exact c.2

/-- The node substitution agrees with CPC's simultaneous substitution. -/
theorem soundMany {σ : Bindings} {rename : Bool} {n m : Node}
    (ht : ∀ t ∈ σ.map Prod.snd, QuantFreeVars.check {} t = true)
    (h : runMany σ n rename = some m) :
    __substitute_simul_rec (.Boolean rename) n.toEo (eoList (σ.map fun p => varTerm p.1))
      (eoList (σ.map fun p => p.2.toEo)) Term.__eo_List_nil = m.toEo :=
  (runResult ⟨σ, rename⟩ [] n m (fun t hm => ⟨_, check_clean _ _ (ht t hm)⟩) h).computes

/-- The result of the native substitution is the result of substituting the
same single variable in CPC. -/
theorem sound {x t n m : Node} {vars : Std.HashSet BinderKey}
    (hx : isBoundVar x = true) (ht : QuantFreeVars.check vars t = true)
    (h : run (binderKey x) t n = some m) :
    __substitute_simul_rec (.Boolean false) n.toEo (eoList [x.toEo]) (eoList [t.toEo]) Term.__eo_List_nil =
      m.toEo := by
  have hr := runResult ⟨[(binderKey x, t)], false⟩ [] n m
    (fun u hu => by simp at hu; subst u; exact ⟨_, check_clean _ _ ht⟩) h
  rw [boundTerm hx]
  exact hr.computes

theorem resultNeStuck {x : BinderKey} {t n m : Node} {vars : Std.HashSet BinderKey}
    (ht : QuantFreeVars.check vars t = true)
    (h : run x t n = some m) : m.toEo ≠ .Stuck :=
  (runResult ⟨[(x, t)], false⟩ [] n m
    (fun u hu => by simp at hu; subst u; exact ⟨_, check_clean _ _ ht⟩) h).nonstuck

end Telos.QuantSubstitute
