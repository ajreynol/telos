import Telos.Core.Theory.Quantifiers.Substitute
import TelosProofs.Core.Theory.Quantifiers.FreeVars
import TelosProofs.Core.Theory.Quantifiers.BinderHead

/-! Successful substitution on nodes produces Logos's single-variable substitution. -/

open Eo Smtm SmtEval

namespace Telos.QuantSubstitute

open Node QuantFreeVars QuantBinderProof AciProof

private def substitute (x r : Term) (bs : List Term) (f : Term) : Term :=
  __substitute_simul_rec (.Boolean false) f (eoList [x]) (eoList [r]) (eoList bs)

private structure Result (x r a b : Term) : Prop where
  source : Shape a
  target : Shape b
  nonstuck : b ≠ .Stuck
  computes : ∀ bs : List Term, (∀ v ∈ bs, v ≠ .Stuck) → x ∉ bs → substitute x r bs a = b

private theorem atomResult {x r a : Term} (ha : Atom a) : Result x r a a := by
  let hc : Clean (.bound {}) a := .atom ha
  refine ⟨hc.shape, hc.shape, hc.neStuck, fun bs _ _ => ?_⟩
  unfold substitute
  rw [__substitute_simul_rec.eq_9 _ _ _ _ _ (by simp) hc.neStuck (fun _ _ _ _ => ha.app _ _)
    ha.app ha.var (eoList_ne _) (eoList_ne _) (eoList_ne _)]
  change __eo_requires (__is_closed_rec a (eoList [])) _ _ = _
  rw [ha.closed [] (by simp), requires_true]

private theorem opResult {x r} (op : UserOp) : Result x r (.UOp op) (.UOp op) :=
  atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem op1Result {x r} (op : UserOp1) (arg : Term) :
    Result x r (.UOp1 op arg) (.UOp1 op arg) :=
  atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem op2Result {x r} (op : UserOp2) (a b : Term)
    (hop : op ≠ ._at_quantifiers_skolemize) : Result x r (.UOp2 op a b) (.UOp2 op a b) := by
  apply atomResult
  refine ⟨by simp, by simp, by simp, fun bs _ => ?_⟩
  cases op <;> first | contradiction | (cases bs <;> rfl)

private theorem Result.apply {x r f f' a a'} (hf : Result x r f f') (ha : Result x r a a') :
    Result x r (.Apply f a) (.Apply f' a') := by
  have shape {f a : Term} (hf : Shape f) (ha : Shape a) : Shape (.Apply f a) :=
    ⟨by simp, fun _ e => hf.head (Term.Apply.inj e).1,
      fun _ _ e => hf.consHead _ (Term.Apply.inj e).1, fun _ _ _ e => ha.list _ _ (Term.Apply.inj e).2⟩
  refine ⟨shape hf.source ha.source, shape hf.target ha.target, by simp, fun bs hs hx => ?_⟩
  unfold substitute
  rw [__substitute_simul_rec.eq_7 _ _ _ _ _ _ hf.source.binder (by simp) (eoList_ne _)
    (eoList_ne _) (eoList_ne _)]
  change __eo_mk_apply (substitute x r bs f) (substitute x r bs a) = _
  rw [hf.computes bs hs hx, ha.computes bs hs hx, mk_apply hf.nonstuck ha.nonstuck]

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

private def varTerm (v : BinderKey) : Term := .Var (.String (native_string_lit v.name)) v.sort

private theorem varTerm_injective {a b : BinderKey} (h : varTerm a = varTerm b) : a = b := by
  obtain ⟨ha, hb⟩ := Term.Var.inj h
  have hn := stringLit_inj (Term.String.inj ha)
  cases a
  cases b
  simp_all

private theorem varResult (x v : BinderKey) {mode} {r : Term} (hr : Clean mode r) :
    Result (varTerm x) r (varTerm v) (if v == x then r else varTerm v) := by
  have shape (v : BinderKey) : Shape (varTerm v) := ⟨by simp [varTerm], by simp [varTerm],
    by simp [varTerm], by simp [varTerm]⟩
  by_cases h : v = x
  · subst v
    rw [ite_eq_left (beq_self_eq_true x)]
    refine ⟨shape x, hr.shape, hr.neStuck, fun bs hb hx => ?_⟩
    unfold substitute varTerm
    rw [__substitute_simul_rec.eq_8 _ _ _ _ _ _ (by simp) (eoList_ne _) (eoList_ne _) (eoList_ne _)]
    change __eo_ite (__eo_is_neg (__eo_list_find .__eo_List_cons (eoList bs) (varTerm x))) _ _ = _
    rw [findNeg (by simp [varTerm]) bs hb, decide_eq_true hx, eo_ite_true]
    have hp : __eo_list_find .__eo_List_cons (eoList [varTerm x]) (varTerm x) = .Numeral 0 := by
      rw [__eo_list_find, isList, requires_true, eoList, __eo_list_find_rec.eq_4 _ _ _ _ _
        (by simp [varTerm]) (by simp), eo_eq_self (by simp [varTerm]), eo_ite_true]
    change __eo_ite (__eo_is_neg (__eo_list_find .__eo_List_cons (eoList [varTerm x]) (varTerm x))) _
      (__assoc_nil_nth .__eo_List_cons (eoList [r]) (__eo_list_find .__eo_List_cons (eoList [varTerm x]) (varTerm x))) = _
    rw [hp]
    change __eo_ite (.Boolean false) _ _ = _
    rw [eo_ite_false]
    change __assoc_nil_nth .__eo_List_cons (.Apply (.Apply .__eo_List_cons r) .__eo_List_nil) (.Numeral 0) = r
    rw [__assoc_nil_nth.eq_4 _ _ _ _ (by simp), eo_eq_self (by simp), eo_ite_true]
  · rw [ite_eq_right (fun he => h (eq_of_beq he))]
    refine ⟨shape v, shape v, by simp [varTerm], fun bs hb _ => ?_⟩
    unfold substitute varTerm
    rw [__substitute_simul_rec.eq_8 _ _ _ _ _ _ (by simp) (eoList_ne _) (eoList_ne _) (eoList_ne _)]
    change __eo_ite (__eo_is_neg (__eo_list_find .__eo_List_cons (eoList bs) (varTerm v)))
      (__eo_ite (__eo_is_neg (__eo_list_find .__eo_List_cons (eoList [varTerm x]) (varTerm v))) _ _) _ = _
    have hn : varTerm v ∉ [varTerm x] := by
      simpa using (fun he => h (varTerm_injective he) : varTerm v ≠ varTerm x)
    rw [findNeg (by simp [varTerm]) bs hb, findNeg (by simp [varTerm]) [varTerm x] (by simp [varTerm]),
      decide_eq_true hn, eo_ite_true]
    cases decide (varTerm v ∉ bs)
    · rw [eo_ite_false]
    · rw [eo_ite_true]

private theorem scopeCapture {r : Node} {vs : List Node}
    (hb : ∀ v ∈ vs, isBoundVar v = true)
    (hr : QuantFreeVars.check (Std.HashSet.ofList (vs.map binderKey)) r = true) :
    __contains_atomic_term_list_free_rec (eoList [r.toEo]) (eoList (vs.map Node.toEo))
      Term.__eo_List_nil = .Boolean false := by
  have hf := QuantFreeVars.sound hr (binderTargets hb) []
  have hn := (check_clean _ r (show QuantFreeVars.check _ r = true from hr)).shape.list
  rw [eoList, __contains_atomic_term_list_free_rec.eq_5 _ _ _ _
    (fun _ x xs he => hn x xs (Term.Apply.inj he).2) (eoList_ne _) (by simp),
    __contains_atomic_term_list_free_rec.eq_5 _ _ _ _ (by simp) (eoList_ne _) (by simp)]
  rw [__contains_atomic_term_list_free_rec.eq_7 .__eo_List_cons _ _ (by simp) (by simp) (by simp)
    (by simp) (eoList_ne _) (by simp)]
  change __eo_ite (__eo_ite (.Boolean false) _ (__contains_atomic_term_list_free_rec _ _ (eoList []))) _ _ = _
  rw [eo_ite_false, hf, eo_ite_false]
  change __contains_atomic_term_list_free_rec .__eo_List_nil _ .__eo_List_nil = _
  rw [__contains_atomic_term_list_free_rec.eq_7 .__eo_List_nil _ _ (by simp) (by simp) (by simp)
    (by simp) (eoList_ne _) (by simp)]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true]

private theorem Result.binder {x r a b : Term} (h : Result x r a b) (q : UserOp) (vs : List Term)
    (hv : ∀ v ∈ vs, v ≠ .Stuck) (hx : x ∉ vs)
    (hr : __contains_atomic_term_list_free_rec (eoList [r]) (eoList vs) Term.__eo_List_nil = .Boolean false) :
    Result x r (eoApp2 q (eoList vs) a) (eoApp2 q (eoList vs) b) := by
  match vs with
  | [] =>
    have hnil : Result x r .__eo_List_nil .__eo_List_nil :=
      atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
    exact ((opResult q).apply hnil).apply h
  | v :: vs =>
    have shape (t : Term) (ht : Shape t) : Shape (eoApp2 q (eoList (v :: vs)) t) :=
      ⟨by simp [eoApp2], by simp [eoApp2], by simp [eoApp2],
        fun _ _ _ he => ht.list _ _ (Term.Apply.inj he).2⟩
    refine ⟨shape _ h.source, shape _ h.target, by simp [eoApp2], fun bs hs hf => ?_⟩
    unfold substitute
    rw [eoApp2, eoList, __substitute_simul_rec.eq_6 _ _ _ _ _ _ _ _ (by simp) (eoList_ne _)
      (eoList_ne _) (eoList_ne _)]
    change __eo_requires (__contains_atomic_term_list_free_rec (eoList [r]) (eoList (v :: vs))
      Term.__eo_List_nil) _ (__eo_ite _ _
        (__eo_mk_apply _ (__substitute_simul_rec _ _ _ _
          (__eo_list_concat .__eo_List_cons (eoList (v :: vs)) (eoList bs))))) = _
    rw [hr, requires_self (by simp), eo_ite_false, concatBinders]
    change __eo_mk_apply _ (substitute x r ((v :: vs) ++ bs) a) = _
    rw [h.computes _ (fun w hw => (List.mem_append.mp hw).elim (hv w) (hs w))
      (fun hm => (List.mem_append.mp hm).elim hx hf), mk_apply (by simp) h.nonstuck]
    rfl

private theorem typeResult (x r : Term) (T : TypeNode) : Result x r T.toEo T.toEo := by
  cases T <;> rw [TypeNode.toEo]
  all_goals repeat' first | apply opResult | apply Result.apply | apply typeResult x r
  all_goals exact atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem typedListNil {x r T} (h : (TypeNode.ofSmt T).isSome = true) :
    Result x r (typedNilOfType ._at__at_TypedList_cons T) (typedNilOfType ._at__at_TypedList_cons T) := by
  have ht : T ≠ .None := by rintro rfl; simp [TypeNode.ofSmt] at h
  rw [typedNilOfType, ite_eq_right ht, TypeNode.eoOfSmt]
  cases he : TypeNode.ofSmt T with
  | some ty => exact (opResult _).apply (typeResult x r ty)
  | none => simp [he] at h

private theorem foldResult {x r f g : Term} (hf : Result x r f g) {xs ys : List Term}
    (hs : List.Forall₂ (Result x r) xs ys) :
    Result x r (xs.foldl Term.Apply f) (ys.foldl Term.Apply g) := by
  induction hs generalizing f g with
  | nil => exact hf
  | cons h _ ih => exact ih (hf.apply h)

private theorem chainResult {x r : Term} {op : UserOp} {n : Term} (hn : Result x r n n)
    {xs ys : List Term} (hs : List.Forall₂ (Result x r) xs ys) :
    Result x r (eoRightAssocNil op n xs) (eoRightAssocNil op n ys) := by
  induction hs with
  | nil => exact hn
  | cons h _ ih => exact ((opResult op).apply h).apply ih

private def Ready (x r : Term) : AppShape → Prop
  | .spine head _ | .rightAssocNil _ (.const head) => Result x r head head
  | _ => True

private theorem kindReady (x r : Term) (k : Kind) : Ready x r k.eoShape := by
  cases k <;> simp only [Kind.eoShape, Ready]
  all_goals first
    | trivial
    | exact opResult _
    | exact (opResult _).apply (atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩)
    | exact atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩

private theorem indexedReady (x r : Term) (k : Kind) (is : List Int) :
    Ready x r (indexedEoShape k is) := by
  unfold indexedEoShape
  split <;> first | trivial | exact op1Result _ _ | exact op2Result _ _ _ (by simp)

private theorem skolemReady (x r : Term) (id : SkolemId) : Ready x r id.eoShape := by
  cases id <;> simp only [SkolemId.eoShape, Ready] <;> first | trivial | exact opResult _

private theorem shapeResult {x r shape} {cs ds : Array Node} (hf : Ready x r shape)
    (hc : compatible shape cs ds = true)
    (hs : List.Forall₂ (Result x r) (cs.toList.map Node.toEo) (ds.toList.map Node.toEo)) :
    Result x r (shape.toEo (cs.toList.map Node.toEo)) (shape.toEo (ds.toList.map Node.toEo)) := by
  simp only [compatible, Bool.and_eq_true_iff] at hc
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
      change Result x r (eoRightAssocNil op (typedNilOfType op (termTy _)) _)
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
    change Result x r (.Apply _ (eoRightAssocNil _ (typedNilOfType _ (termTy _)) _))
      (.Apply _ (eoRightAssocNil _ (typedNilOfType _ (termTy _)) _))
    rw [firstType_eq, firstType_eq, show (ds[0]?.map smtTypeF).getD .None = (cs[0]?.map smtTypeF).getD .None from he.symm]
    exact (opResult op).apply (chainResult (typedListNil ha') hs)
  | binder | binderList | none => simp [shapeOk] at hc

private theorem nodeOpResult {x r k f} {cs ds : Array Node} (h : nodeOpOk k f cs.size = true)
    (hf : Result x r f.toEo f.toEo)
    (hs : List.Forall₂ (Result x r) (cs.toList.map Node.toEo) (ds.toList.map Node.toEo)) :
    Result x r ((nodeEoShape k f.toEo).toEo (cs.toList.map Node.toEo))
      ((nodeEoShape k f.toEo).toEo (ds.toList.map Node.toEo)) := by
  have hlen : cs.size = ds.size := by simpa using hs.length_eq
  have applySpine {a arity} (ha : Result x r a a) (hc : arity.accepts cs.size = true) :
      Result x r ((AppShape.spine a arity).toEo (cs.toList.map Node.toEo))
        ((AppShape.spine a arity).toEo (ds.toList.map Node.toEo)) := by
    have hd : arity.accepts ds.size = true := by rwa [← hlen]
    exact shapeResult ha (by simp [compatible, shapeOk, hc, hd]) hs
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

private theorem checkList {x t : _} {n : Node} {ds} (cs : List {c : Node // sizeOf c < sizeOf n})
    (hc : cs.mapM (fun c => run x t c.1) = some ds)
    (ih : ∀ (c : {c : Node // sizeOf c < sizeOf n}) d, run x t c.1 = some d →
      Result (varTerm x) t.toEo c.1.toEo d.toEo) :
    List.Forall₂ (Result (varTerm x) t.toEo) (cs.map (fun c => c.1.toEo)) (ds.map Node.toEo) := by
  induction cs generalizing ds with
  | nil => cases hc; exact .nil
  | cons c cs ihcs =>
    cases hr : run x t c.1 with
    | none => simp [List.mapM_cons, hr] at hc
    | some d =>
      cases ht : cs.mapM (fun c => run x t c.1) with
      | none => simp [List.mapM_cons, hr, ht] at hc
      | some tail =>
        simp [List.mapM_cons, hr, ht] at hc
        subst ds
        exact .cons (ih c d hr) (ihcs ht)

private theorem binderParts_shape {cs : List Node} {vs body rest}
    (h : binderParts cs = some (vs, body, rest)) :
    cs = .app (.kind .BOUND_VAR_LIST) vs :: body :: rest := by
  unfold binderParts at h
  split at h <;> cases h
  rfl

private theorem skolemAtom {cs : Array Node} (h : QuantFreeVars.check {} (.skolem .QUANTIFIERS_SKOLEMIZE cs) = true) :
    Atom (Node.skolem .QUANTIFIERS_SKOLEMIZE cs).toEo := by
  have hc := check_clean _ _ h
  have hsize : cs.size = 2 := by
    rw [QuantFreeVars.check, scan, children, ite_eq_left (beq_self_eq_true _)] at h
    by_contra hn
    rw [ite_eq_right (fun he => hn (beq_iff_eq.mp he))] at h
    cases h
  obtain ⟨q, i, he⟩ := List.length_eq_two.mp (show cs.toList.length = 2 by simpa using hsize)
  rw [Node.toEo] at hc ⊢
  simp only [Array.toList_attach, List.attachWith_map_val, he, List.map_cons, List.map_nil, SkolemId.toEo] at hc ⊢
  cases hc with
  | atom ha => exact ha

private theorem runResult (x : BinderKey) (t n m : Node)
    (ht : Clean mode t.toEo) (h : run x t n = some m) :
    Result (varTerm x) t.toEo n.toEo m.toEo := by
  have go (p : Layout n) (hp : layout x t n = some p) :
      ∃ ds, p.rebuild ds = some m ∧
        List.Forall₂ (Result (varTerm x) t.toEo) (p.children.map fun c => c.1.toEo) (ds.map Node.toEo) := by
    rw [run, hp] at h
    change (p.children.mapM (fun c => run x t c.1)).bind p.rebuild = some m at h
    obtain ⟨ds, hl, hb⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨ds, hb, checkList _ hl (fun c d hc => runResult x t c.1 d ht hc)⟩
  cases n with
  | const c =>
    rw [run, layout] at h
    split at h
    next hc =>
      simp [fixed] at h
      subst m
      rw [Node.toEo]
      exact atomResult (constAtom hc)
    next => cases h
  | var name ty =>
    rw [run, layout] at h
    simp [fixed] at h
    subst m
    rw [Node.toEo]
    exact atomResult ⟨by simp, by simp, by simp, by intro bs _; cases bs <;> rfl⟩
  | boundVar name ty =>
    rw [run, layout] at h
    change some (if (⟨name, ty.eo⟩ : BinderKey) == x then t else .boundVar name ty) = some m at h
    have hv := varResult x ⟨name, ty.eo⟩ ht
    have he := Option.some.inj h
    subst m
    by_cases hb : ((⟨name, ty.eo⟩ : BinderKey) == x) = true
    · simpa only [ite_eq_left hb, Node.toEo, TypeNode.toEo_eq_eo, varTerm] using hv
    · simpa only [ite_eq_right hb, Node.toEo, TypeNode.toEo_eq_eo, varTerm] using hv
  | skolem id cs =>
    by_cases hid : (id == .QUANTIFIERS_SKOLEMIZE) = true
    · obtain rfl := beq_iff_eq.mp hid
      rw [run, layout, ite_eq_left hid] at h
      split at h
      next hc =>
        simp [fixed] at h
        subst m
        exact atomResult (skolemAtom hc)
      next => cases h
    · obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout, ite_eq_right hid])
      dsimp only at hb
      split at hb
      next hc =>
        cases hb
        have hready := shapeResult (skolemReady (varTerm x) t.toEo id) hc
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
        | none => rw [run, layout, ite_eq_left hk, hparts] at h; cases h
        | some data =>
          obtain ⟨vs, body, rest⟩ := data
          have he : cs.toList = .app (.kind .BOUND_VAR_LIST) vs :: body :: rest := binderParts_shape hparts
          let vars := Std.HashSet.ofList (vs.toList.map binderKey)
          have hg : (decide (rest.length ≤ 1) && vs.toList.all isBoundVar && !vars.contains x &&
              QuantFreeVars.check vars t) = true := by
            rw [run, layout, ite_eq_left hk, hparts] at h
            dsimp only [bind, Option.bind] at h
            by_contra hn
            rw [ite_eq_right hn] at h
            cases h
          obtain ⟨ds, hb, hs⟩ := go _ (by
            rw [layout, ite_eq_left hk, hparts]
            dsimp only [bind, Option.bind]
            rw [ite_eq_left hg])
          dsimp only at hb hs
          have hs' : List.Forall₂ (Result (varTerm x) t.toEo) [body.toEo] (ds.map Node.toEo) := by
            simpa [appChildren, he] using hs
          cases ds with
          | nil => cases hb
          | cons b ds =>
            cases ds with
            | nil =>
              cases hb
              simp only [Bool.and_eq_true_iff] at hg
              obtain ⟨⟨⟨hlen, hvs⟩, hnot⟩, hcap⟩ := hg
              have hv := List.all_eq_true.mp hvs
              have hvs' : ∀ v ∈ vs.toList.map Node.toEo, v ≠ .Stuck := by
                intro v hv
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
                rw [boundTerm (List.all_eq_true.mp hvs w hw)]
                simp
              have hx : varTerm x ∉ vs.toList.map Node.toEo := by
                intro hm
                obtain ⟨v, hm, hvar⟩ := List.mem_map.mp hm
                rw [boundTerm (hv v hm)] at hvar
                have hh := varTerm_injective hvar
                have ht : vars.contains x = true := by
                  change (Std.HashSet.ofList (vs.toList.map binderKey)).contains x = true
                  rw [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq, ← hh]
                  exact List.mem_map_of_mem hm
                simp [ht] at hnot
              obtain rfl : cs = ⟨.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩ := Array.toList_inj.mp he
              rw [QuantRewrite.binderEo hkind _ _ _ (of_decide_eq_true hlen),
                QuantRewrite.binderEo hkind _ _ _ (of_decide_eq_true hlen)]
              cases hs' with
              | cons hsub _ =>
                exact hsub.binder _ _ hvs' hx (scopeCapture hv hcap)
            | cons other ds => cases hb
      · obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout, ite_eq_right hk])
        dsimp only at hb
        split at hb
        next hc =>
          cases hb
          rw [toEo_app, toEo_app]
          exact shapeResult (kindReady _ _ k) hc
            (by simpa [appChildren, List.map_map, List.attach_map_val] using hs)
        next => cases hb
    | indexed k is =>
      obtain ⟨ds, hb, hs⟩ := go _ (by rw [layout])
      dsimp only at hb
      split at hb
      next hc =>
        cases hb
        rw [toEo_app, toEo_app]
        exact shapeResult (indexedReady _ _ k is.toList) hc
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
      · rw [run, layout, ite_eq_right hk] at h
        cases h
termination_by sizeOf n
decreasing_by exact c.2

/-- The result of the native substitution is the result of substituting the
same single variable in CPC. -/
theorem sound {x t n m : Node} {vars : Std.HashSet BinderKey}
    (hx : isBoundVar x = true) (ht : QuantFreeVars.check vars t = true)
    (h : run (binderKey x) t n = some m) :
    __substitute_simul_rec (.Boolean false) n.toEo (eoList [x.toEo]) (eoList [t.toEo]) Term.__eo_List_nil =
      m.toEo := by
  have hr := runResult _ _ _ _ (check_clean _ _ ht) h
  rw [boundTerm hx]
  exact hr.computes [] (by simp) (by simp)

theorem resultNeStuck {x : BinderKey} {t n m : Node} {vars : Std.HashSet BinderKey}
    (ht : QuantFreeVars.check vars t = true)
    (h : run x t n = some m) : m.toEo ≠ .Stuck :=
  (runResult x t n m (check_clean _ _ ht) h).nonstuck

end Telos.QuantSubstitute
