import TelosProofs.Core.Theory.Quantifiers.UnusedVars

/-! The native disjunction and conditional checks imply the CPC miniscoping steps. -/

open Eo Smtm SmtEval

namespace Telos.QuantRewrite

open Node QuantBinderProof AciProof QuantFreeVars

private theorem inBinderSet {bs : List Node} {v : Node} (h : v ∈ bs) :
    (binderSet bs).contains (binderKey v) = true := by
  simp only [binderSet, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
  exact ⟨v, h, rfl⟩

private theorem targets {vs : List Node} (hv : ∀ v ∈ vs, isBoundVar v = true) :
    Targets (binderSet vs) (vs.map Node.toEo) := by
  intro t ht
  obtain ⟨v, hm, rfl⟩ := List.mem_map.mp ht
  exact ⟨(binderKey v).name, (binderKey v).sort, inBinderSet hm, boundTerm (hv v hm)⟩

private theorem iteEo (a t e : Node) :
    (iteNode a t e).toEo = .Apply (eoApp2 .ite a.toEo t.toEo) e.toEo := by
  rw [iteNode, mkNode, toEo_app]
  rfl

theorem miniscopeIte_step {n m : Node} (h : miniscopeIteOk n m = true) :
    __eo_prog_quant_miniscope_ite (eqFormula n m) = eqFormula n m := by
  unfold miniscopeIteOk at h
  split at h
  next vs a t e =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨rfl, hv⟩, ht⟩, he⟩, hc⟩ := h
    have hts := Template.toEo_ne_stuck (a := t) (by rw [checked_bool ht]; decide)
    have hes := Template.toEo_ne_stuck (a := e) (by rw [checked_bool he]; decide)
    have hfree := QuantFreeVars.sound hc (targets hv) []
    have hforall (body : Node) := binderEo (k := .FORALL) (Or.inl rfl) vs body [] (by decide)
    change __eo_prog_quant_miniscope_ite
      (eqFormula (forallNode vs (iteNode a t e)) (iteNode a (forallNode vs t) (forallNode vs e))) =
      eqFormula (forallNode vs (iteNode a t e)) (iteNode a (forallNode vs t) (forallNode vs e))
    simp only [eqFormula, iteEo, show ∀ b, (forallNode vs b).toEo = _ from hforall,
      binderOp, beq_self_eq_true, ite_true, eoApp2]
    rw [__eo_prog_quant_miniscope_ite.eq_1, eo_eq_self (QuantFreeVars.neStuck hc),
      eo_eq_self (eoList_ne _), eo_eq_self hts, eo_eq_self hes]
    change __eo_requires (.Boolean true) _ (__eo_requires (__contains_atomic_term_list_free_rec _ _
      (eoList [])) _ _) = _
    rw [requires_true, hfree, requires_self (by simp)]
  next => cases h

private theorem orGroup_shape {f g : Node} {vs : List Node} (h : orGroup f g = some vs) :
    scopedDisjunct f vs = g := by
  unfold orGroup at h
  split at h
  next he =>
    cases h
    exact beq_iff_eq.mp he
  next =>
    split at h
    next bs b _ =>
      split at h
      next hc =>
        obtain ⟨hb, hn⟩ := Bool.and_eq_true_iff.mp hc
        have he := beq_iff_eq.mp hb
        cases h
        rw [he]
        have hne : bs.toList.isEmpty = false := by simpa using hn
        simp [scopedDisjunct, hne, forallNode, mkNode]
      next => cases h
    next => cases h

private theorem orGroups_shape {fs gs : List Node} {rows : List (Node × List Node)}
    (h : orGroups fs gs = some rows) :
    rows.map Prod.fst = fs ∧ rows.map (fun (f, vs) => scopedDisjunct f vs) = gs := by
  induction fs generalizing gs rows with
  | nil => cases gs <;> cases h <;> simp
  | cons f fs ih =>
    cases gs with
    | nil => cases h
    | cons g gs =>
      cases hv : orGroup f g with
      | none => simp [orGroups, hv] at h
      | some vs =>
        cases hr : orGroups fs gs with
        | none => simp [orGroups, hv, hr] at h
        | some rs =>
          simp [orGroups, hv, hr] at h
          subst rows
          obtain ⟨hf, hg⟩ := ih hr
          simp [hf, hg, orGroup_shape hv]

private abbrev OrRow := Term × List Term

private def scopedTerm (g : OrRow) : Term :=
  if g.2.isEmpty then g.1 else eoApp2 .forall (eoList g.2) g.1

private def rowTerms (g : Node × List Node) : OrRow := (g.1.toEo, g.2.map Node.toEo)

private def orChain := eoRightAssocNil .or (.Boolean false)

private theorem scopedTerm_toEo (f : Node) (vs : List Node) :
    (scopedDisjunct f vs).toEo = scopedTerm (rowTerms (f, vs)) := by
  cases vs with
  | nil => rfl
  | cons x xs =>
    change (forallNode (x :: xs).toArray f).toEo = _
    exact binderEo (Or.inl rfl) _ _ [] (by decide)

theorem orEo (cs : Array Node) (h : 2 ≤ cs.size) :
    (mkNode .OR cs).toEo = orChain (cs.toList.map Node.toEo) := by
  have hl : 2 ≤ (cs.toList.map Node.toEo).length := by simpa using h
  simp only [mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, ite_eq_left hl, Nil.eval, orChain]

private abbrev Absent (t : Term) (xs : List Term) : Prop :=
  __contains_atomic_term_list_free_rec t (eoList xs) Term.__eo_List_nil = .Boolean false

private abbrev Disjoint (xs ys : List Term) : Prop := ∀ x ∈ xs, x ∉ ys

private structure RowOk (all : List Term) (g : OrRow) : Prop where
  nonstuck : g.1 ≠ .Stuck
  notList : ∀ x xs, scopedTerm g ≠ .Apply (.Apply .__eo_List_cons x) xs
  freeBody : ∀ xs, xs ⊆ all → Disjoint xs g.2 → Absent g.1 xs
  freeScoped : ∀ xs, xs ⊆ all → Disjoint xs g.2 → Absent (scopedTerm g) xs

private theorem rowOk {vs : List Node} (hv : ∀ v ∈ vs, isBoundVar v = true)
    {g : Node × List Node} (hvs : g.2 ⊆ vs)
    (hf : checkExcept (binderSet vs) (binderSet g.2) g.1 = true) :
    RowOk (vs.map Node.toEo) (rowTerms g) := by
  have absentTargets (xs : List Term) (hs : xs ⊆ vs.map Node.toEo)
      (hd : Disjoint xs (g.2.map Node.toEo)) : TargetsExcept (binderSet vs) (binderSet g.2) xs := by
    intro t ht
    obtain ⟨v, hm, rfl⟩ := List.mem_map.mp (hs ht)
    refine ⟨(binderKey v).name, (binderKey v).sort, inBinderSet hm, ?_, boundTerm (hv v hm)⟩
    apply Bool.eq_false_iff.mpr
    intro hc
    simp only [binderSet, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map] at hc
    obtain ⟨w, hw, he⟩ := hc
    apply hd v.toEo ht
    refine List.mem_map.mpr ⟨w, hw, ?_⟩
    rw [boundTerm (hv w (hvs hw)), boundTerm (hv v hm), he]
  refine ⟨neStuckExcept hf, ?_, fun xs hs hd => soundExcept hf (absentTargets xs hs hd), ?_⟩
  · rcases g with ⟨f, _ | ⟨w, ws⟩⟩
    · exact notList hf
    · simp [scopedTerm, rowTerms, eoApp2]
  · intro xs hs hd
    rcases g with ⟨f, _ | ⟨w, ws⟩⟩
    · exact soundExcept hf (absentTargets xs hs hd)
    · exact soundBinderExcept hf (absentTargets xs hs hd) .forall (.inl rfl) (w :: ws)
        (fun v hv' => hv v (hvs hv'))

private theorem appendOrAbsent {f fs : Term} {xs : List Term}
    (hn : ∀ x ys, f ≠ .Apply (.Apply .__eo_List_cons x) ys)
    (hf : Absent f xs) (hfs : Absent fs xs) : Absent (eoApp2 .or f fs) xs := by
  unfold Absent eoApp2 at *
  rw [__contains_atomic_term_list_free_rec.eq_5 _ _ _ _ (fun _ x ys e => hn x ys (Term.Apply.inj e).2)
      (eoList_ne _) (by simp), __contains_atomic_term_list_free_rec.eq_5 _ _ _ _ (by simp)
      (eoList_ne _) (by simp), hf, hfs]
  have ho : __contains_atomic_term_list_free_rec (.UOp .or) (eoList xs) .__eo_List_nil = .Boolean false :=
    by rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ (by simp) (by simp) (by simp) (by simp)
      (eoList_ne _) (by simp)]; rfl
  rw [ho, eo_ite_false, eo_ite_false]

private def rowBinders (gs : List OrRow) : List Term := gs.flatMap Prod.snd

private theorem orAbsent {all : List Term} (gs : List OrRow)
    (hg : ∀ g ∈ gs, RowOk all g) (xs : List Term) (hs : xs ⊆ all)
    (hd : Disjoint xs (rowBinders gs)) : Absent (orChain (gs.map scopedTerm)) xs := by
  induction gs with
  | nil =>
    show Absent (.Boolean false) xs
    unfold Absent
    rw [__contains_atomic_term_list_free_rec.eq_7 _ _ _ (by simp) (by simp) (by simp) (by simp)
      (eoList_ne _) (by simp)]
    rfl
  | cons g gs ih =>
    have h := hg g (by simp)
    exact appendOrAbsent h.notList
      (h.freeScoped xs hs (fun t ht hm => hd t ht (List.mem_append_left _ hm)))
      (ih (fun g hm => hg g (by simp [hm])) (fun t ht hm => hd t ht (List.mem_append_right _ hm)))

private theorem finishOrGroup (bs rest : List Term) (f fs gs : Term)
    (hf : f ≠ .Stuck) (hn : ∀ b ∈ bs, b ≠ .Stuck)
    (hfree : Absent f rest) (hrest : ∀ b ∈ bs, Absent gs [b]) :
    __is_quant_miniscope_or (eoList (bs ++ rest)) (eoApp2 .or f fs)
      (eoApp2 .or (eoApp2 .forall (eoList bs) f) gs) =
      __is_quant_miniscope_or (eoList rest) fs gs := by
  have hne (bs : List Term) : eoApp2 .forall (eoList bs) f ≠ f := by
    intro h
    have he := congrArg sizeOf h
    simp only [eoApp2, Term.Apply.sizeOf_spec] at he
    omega
  induction bs with
  | nil =>
    have hd := hne []
    simp only [eoApp2, eoList.eq_1] at hd
    simp only [List.nil_append, eoList.eq_1, eoApp2]
    rw [__is_quant_miniscope_or.eq_4 _ _ _ _ _ (eoList_ne _), eo_eq hf (by simp),
      decide_eq_false hd, eo_ite_false, __eo_l_1___is_quant_miniscope_or.eq_4 _ _ _ _ _ (eoList_ne _),
      eo_eq_self hf, eo_ite_true]
    rw [show __contains_atomic_term_list_free_rec f (eoList rest) Term.__eo_List_nil = .Boolean false from hfree,
      requires_self (by simp)]
  | cons b bs ih =>
    have hb := hn b (by simp)
    have hd := hne (b :: bs)
    simp only [eoApp2, eoList.eq_2] at hd
    simp only [List.cons_append, eoList.eq_2, eoApp2]
    rw [__is_quant_miniscope_or.eq_4 _ _ _ _ _ (by simp), eo_eq hf (by simp),
      decide_eq_false hd, eo_ite_false,
      __eo_l_1___is_quant_miniscope_or.eq_5 _ _ _ (by simp) (by simp) (by simp)
        (by simp),
      __eo_l_2___is_quant_miniscope_or.eq_4, eo_eq_self hb, eo_eq_self hf]
    have hd' : __contains_atomic_term_list_free_rec gs (eoList [b]) Term.__eo_List_nil = .Boolean false :=
      hrest b (by simp)
    simp only [eoList] at hd'
    rw [show __eo_and (.Boolean true) (.Boolean true) = .Boolean true from rfl, eo_ite_true, hd',
      requires_self (by simp)]
    exact ih (fun x hx => hn x (by simp [hx])) (fun x hx => hrest x (by simp [hx]))

private theorem orAccepted {all : List Term} (gs : List OrRow)
    (hg : ∀ g ∈ gs, RowOk all g) (hs : rowBinders gs ⊆ all) (hn : (rowBinders gs).Nodup)
    (hne : ∀ v ∈ all, v ≠ .Stuck) :
    __is_quant_miniscope_or (eoList (rowBinders gs)) (orChain (gs.map Prod.fst))
      (orChain (gs.map scopedTerm)) = .Boolean true := by
  induction gs with
  | nil =>
    change __is_quant_miniscope_or .__eo_List_nil (.Boolean false) (.Boolean false) = _
    rw [__is_quant_miniscope_or.eq_5 _ _ _ (by simp) (by simp) (by simp) (by simp),
      __eo_l_1___is_quant_miniscope_or.eq_5 _ _ _ (by simp) (by simp) (by simp) (by simp),
      __eo_l_2___is_quant_miniscope_or.eq_5 _ _ _ (by simp) (by simp) (by simp) (by simp)]
    rfl
  | cons g gs ih =>
    have h := hg g (by simp)
    have hgs : ∀ g' ∈ gs, RowOk all g' := fun g' hg' => hg g' (by simp [hg'])
    have ht : rowBinders gs ⊆ all := fun _ hm => hs (List.mem_append_right _ hm)
    have ⟨_, htnd, hdisj⟩ := List.nodup_append.mp hn
    have hf : Absent g.1 (rowBinders gs) :=
      h.freeBody _ ht (fun t hm hg' => hdisj t hg' t hm rfl)
    obtain ⟨f, _ | ⟨b, bs⟩⟩ := g
    · change __is_quant_miniscope_or (eoList (rowBinders gs)) (eoApp2 .or f (orChain (gs.map Prod.fst)))
        (eoApp2 .or f (orChain (gs.map scopedTerm))) = _
      simp only [eoApp2]
      rw [__is_quant_miniscope_or.eq_4 _ _ _ _ _ (eoList_ne _), eo_eq_self h.nonstuck, eo_ite_true]
      rw [show __contains_atomic_term_list_free_rec f (eoList (rowBinders gs)) Term.__eo_List_nil = _
          from hf, requires_self (by simp), ih hgs ht htnd]
    · change __is_quant_miniscope_or (eoList ((b :: bs) ++ rowBinders gs))
        (eoApp2 .or f (orChain (gs.map Prod.fst)))
        (eoApp2 .or (eoApp2 .forall (eoList (b :: bs)) f) (orChain (gs.map scopedTerm))) = _
      rw [finishOrGroup _ _ _ _ _ h.nonstuck (fun v hm => hne v (hs (List.mem_append_left _ hm))) hf]
      · exact ih hgs ht htnd
      · intro v hv
        apply orAbsent gs hgs [v]
        · simpa using hs (List.mem_append_left _ hv)
        · intro w hw hw'
          obtain rfl := List.mem_singleton.mp hw
          exact hdisj _ hv _ hw' rfl

theorem miniscopeOr_step {n m : Node} (h : miniscopeOrOk n m = true) :
    __eo_prog_quant_miniscope_or (eqFormula n m) = eqFormula n m := by
  unfold miniscopeOrOk at h
  split at h
  next vs fs gs =>
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hfs, hgs⟩, hv⟩, hd⟩, h⟩ := h
    split at h
    next rows hr =>
      obtain ⟨hvs, hr'⟩ := Bool.and_eq_true_iff.mp h
      have hvs := beq_iff_eq.mp hvs
      obtain ⟨hf, hg⟩ := orGroups_shape hr
      have hb : rowBinders (rows.map rowTerms) = vs.toList.map Node.toEo := by
        rw [hvs]; simp [rowBinders, List.map_flatMap, List.flatMap_map, rowTerms]
      have hgood : ∀ g ∈ rows.map rowTerms, RowOk (vs.toList.map Node.toEo) g := by
        intro g hm
        obtain ⟨r, hrmem, rfl⟩ := List.mem_map.mp hm
        exact rowOk hv (fun v hmem => hvs ▸ List.mem_flatMap.mpr ⟨r, hrmem, hmem⟩)
          (List.all_eq_true.mp hr' r hrmem)
      have hs : __is_quant_miniscope_or (eoList (vs.toList.map Node.toEo))
          (orChain (fs.toList.map Node.toEo)) (orChain (gs.toList.map Node.toEo)) = .Boolean true := by
        rw [← hf, ← hg, ← hb]
        have hn := nodupBinderTerms hv (distinctBinders_sound hd).1
        have hne (v : Term) (hm : v ∈ vs.toList.map Node.toEo) : v ≠ .Stuck := by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
          rw [boundTerm (hv w hw)]; simp
        simpa only [List.map_map, Function.comp_def, rowTerms, scopedTerm_toEo] using
          orAccepted (rows.map rowTerms) hgood (by simp [hb])
            (by rw [hb]; exact hn) hne
      change __eo_prog_quant_miniscope_or (eqFormula (forallNode vs (mkNode .OR fs)) (mkNode .OR gs)) =
        eqFormula (forallNode vs (mkNode .OR fs)) (mkNode .OR gs)
      have he := binderEo (Or.inl rfl : Kind.FORALL = .FORALL ∨ Kind.FORALL = .EXISTS)
        vs (mkNode .OR fs) [] (by decide)
      change (forallNode vs (mkNode .OR fs)).toEo = _ at he
      simp only [eqFormula, he, orEo fs hfs, orEo gs hgs, eoApp2, binderOp, beq_self_eq_true, ite_true]
      rw [__eo_prog_quant_miniscope_or.eq_1, hs, requires_true]
    next => cases h
  next => cases h

end Telos.QuantRewrite
