import TelosProofs.Core.Theory.Datatypes.Selectors
import TelosProofs.Core.ChildTyping
import TelosProofs.Core.Theory.Quantifiers.FreeVars

/-! Logos accepts replacing a field in a constructor application or tuple. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

private theorem updateEo (s : String) (d : DtDecl) (i j : Nat) (t u : Node) :
    (Node.app (.node .APPLY_UPDATER (.const (.dtSel (.datatype s d) i j))) #[t, u]).toEo =
      .Apply (.Apply (.UOp1 .update (selTerm s d i j)) t.toEo) u.toEo := by
  simp [toEo_app, Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo, selTerm]

private theorem tupleUpdateEo (j : Int) (t u : Node) :
    (mkIndexedNode .TUPLE_UPDATE #[j] #[t, u]).toEo =
      .Apply (.Apply (.UOp1 .tuple_update (.Numeral j)) t.toEo) u.toEo := by
  simp [mkIndexedNode, toEo_app, Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]

private theorem updateArgNe [LogosFacts] {op : Op} {t u : Node} (ho : op.childrenTypedOfParent = true)
    (h : (Node.app op #[t, u]).WellTyped) : u.toEo ≠ .Stuck := by
  have hw := ChildTyping.children_wellTyped ho h u (by simp)
  exact Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact hw)

private theorem listLength (xs : List Term) :
    __eo_list_len .__eo_List_cons (eoList xs) = .Numeral (xs.length : Int) := by
  rw [__eo_list_len, isList, requires_true]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change __eo_add (.Numeral 1) (__eo_list_len_rec (eoList xs)) = _
    rw [ih]
    change Term.Numeral (1 + (xs.length : Int)) = .Numeral (↑(xs.length+1) : Int)
    rw [Int.natCast_add, Int.add_comm]
    rfl

private theorem missingSelector {s : String} {d : DtDecl} {i k j count : Nat} (hne : i ≠ k) :
    __eo_list_find .__eo_List_cons (eoList ((List.range' 0 count).map (selTerm s d k))) (selTerm s d i j) =
      .Numeral (-1) := by
  rw [__eo_list_find, isList, requires_true]
  apply QuantFreeVars.findMissing (by simp [selTerm])
  intro x hx
  obtain ⟨i', _, rfl⟩ := List.mem_map.mp hx
  exact ⟨by simp [selTerm], fun he => hne (Term.DtSel.inj he).2.2.1⟩

private theorem tupleSet (cs : List Node) (j : Nat) (u : Node) (hu : u.toEo ≠ .Stuck) (hj : j < cs.length) :
    __tuple_collapse_updater_rhs (mkTupleNode cs).toEo u.toEo (.Numeral (j : Int)) = (mkTupleNode (cs.set j u)).toEo := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons a cs ih =>
    cases j with
    | zero =>
      change __tuple_collapse_updater_rhs (mkNode .TUPLE #[a, mkTupleNode cs]).toEo u.toEo (.Numeral 0) =
        (mkNode .TUPLE #[u, mkTupleNode cs]).toEo
      rw [tupleEo, tupleEo, eoApp2, eoApp2, __tuple_collapse_updater_rhs.eq_3 _ _ _ hu]
    | succ j =>
      change __tuple_collapse_updater_rhs (mkNode .TUPLE #[a, mkTupleNode cs]).toEo u.toEo
        (.Numeral (↑(j+1) : Int)) = (mkNode .TUPLE #[a, mkTupleNode (cs.set j u)]).toEo
      have hn : (↑(j+1) : Int) ≠ 0 := by omega
      rw [tupleEo, tupleEo, eoApp2, eoApp2, __tuple_collapse_updater_rhs.eq_4 _ _ _ _ hu (by simp)
        (fun h => hn (Term.Numeral.inj h))]
      change __eo_mk_apply (.Apply (.UOp .tuple) a.toEo)
        (__tuple_collapse_updater_rhs (mkTupleNode cs).toEo u.toEo (.Numeral ((j+1 : Nat) - 1 : Int))) = _
      rw [show ((j+1 : Nat) - 1 : Int) = (j : Int) by omega, ih _ (by simp at hj; omega),
        mk_apply (by simp)]
      cases cs.set j u with
      | nil => simp [mkTupleNode, unitEo]
      | cons a cs =>
        change (mkNode .TUPLE #[a, mkTupleNode cs]).toEo ≠ _
        simp [tupleEo, eoApp2]

private theorem consSet (cs : List Term) (f u : Term) (hf : f ≠ .Stuck) (hu : u ≠ .Stuck) (j : Nat)
    (hj : j < cs.length) (hs : ∀ a ∈ cs, a ≠ .Stuck) :
    __dt_collapse_updater_rhs (cs.foldl Term.Apply f) u (.Numeral ((cs.length : Int) - j - 1)) =
      (cs.set j u).foldl Term.Apply f := by
  induction cs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton cs a ih =>
    simp only [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
    by_cases he : j = cs.length
    · subst j
      rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.foldl_append]
      rw [show (↑(cs.length + 1) : Int) - (cs.length : Int) - 1 = 0 by omega]
      exact __dt_collapse_updater_rhs.eq_3 _ _ _ hu
    · have hl : j < cs.length := by omega
      have hn : (↑(cs.length + 1) : Int) - j - 1 ≠ 0 := by omega
      rw [List.set_append_left _ _ hl, List.foldl_append, __dt_collapse_updater_rhs.eq_4 _ _ _ _ hu (by simp)
        (fun h => hn (Term.Numeral.inj h))]
      change __eo_mk_apply (__dt_collapse_updater_rhs (cs.foldl Term.Apply f) u
        (.Numeral ((↑(cs.length + 1) : Int) - j - 1 + (-1)))) a = _
      rw [show (↑(cs.length + 1) : Int) - j - 1 + (-1) = (cs.length : Int) - j - 1 by omega,
        ih hl (fun v hv => hs v (List.mem_append_left _ hv)), mk_apply (spineNeStuck hf _) (hs a (by simp))]
      rfl

private theorem collapseCtor [LogosFacts] {s : String} {d : DtDecl} {i j k : Nat} {cs : Array Node}
    {t u : Node} {fs gs : List TypeNode} (hc : consApp? t = some (.datatype s d, k, cs))
    (hi : (TypeNode.datatype s d).dtFields? i = some fs) (hk : (TypeNode.datatype s d).dtFields? k = some gs)
    (ht : typedAs t (.datatype s d) = true) (hcount : cs.size = gs.length) (hj : j < fs.length)
    (hu : u.toEo ≠ .Stuck) :
    __mk_dt_collapse_updater_rhs (.Apply (.Apply (.UOp1 .update (selTerm s d i j)) t.toEo) u.toEo) =
      (if k == i then .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype s d) i))) (cs.set! j u)
        else t : Node).toEo := by
  obtain ⟨dt, c, hd, he, hg⟩ := fieldsSpec hk
  have htype := typeOf (beq_iff_eq.mp ht : varTy (.datatype s d) = some t.smtTypeF)
  have hw := typedAs_wellTyped ht
  rw [consApp_spec hc, consEo, TypeNode.toEo] at htype
  rw [consApp_spec hc] at hw
  have hargs : ∀ a ∈ cs.toList.map Node.toEo, a ≠ .Stuck := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha
    have hw := ChildTyping.children_wellTyped (by rfl) hw n hn
    exact Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact hw)
  rw [consApp_spec hc, consEo, __mk_dt_collapse_updater_rhs.eq_1, htype, dtGetSelectors, selectors hd he]
  by_cases hki : k = i
  · subst k
    have hl : j < c.toList.length := by
      have hfs := Option.some.inj (hi.symm.trans hk)
      simpa [← hg, hfs] using hj
    rw [dtSelectIndex _ _ _ hl, listLength, List.length_map, List.length_range', ite_eq_left (beq_self_eq_true i),
      consEo, Array.toList_set!, List.map_set]
    have htidx : __eo_is_neg (.Numeral (j : Int)) = .Boolean false := by
      simp [__eo_is_neg, native_zlt, Int.not_lt.mpr (Int.natCast_nonneg _)]
    rw [htidx, eo_ite_false]
    have hlen : c.toList.length = (cs.toList.map Node.toEo).length := by simp [hcount, ← hg]
    change __dt_collapse_updater_rhs _ _ (.Numeral ((c.toList.length : Int) + -(j : Int) + -1)) = _
    rw [hlen, show ((cs.toList.map Node.toEo).length : Int) + -(j : Int) + -1 =
      ((cs.toList.map Node.toEo).length : Int) - j - 1 by omega]
    exact consSet _ _ _ (by simp [ctorTerm]) hu j (hlen ▸ hl) hargs
  · rw [missingSelector (Ne.symm hki)]
    change __eo_ite (.Boolean true) _ _ = _
    rw [eo_ite_true, ite_eq_right (fun h => hki (beq_iff_eq.mp h)), consEo]

private theorem collapseUpdaterEval [LogosFacts] {n m : Node} (h : collapseUpdaterRhs? n = some m)
    (hn : n.WellTyped) :
    __mk_dt_collapse_updater_rhs n.toEo = m.toEo := by
  unfold collapseUpdaterRhs? at h
  split at h
  · rename_i T i j t u
    cases hc : consApp? t with
    | none => simp [hc, bind, Option.bind] at h
    | some p =>
      obtain ⟨U, k, cs⟩ := p
      cases hi : T.dtFields? i with
      | none => simp [hc, hi, bind, Option.bind] at h
      | some fs =>
        cases hk : T.dtFields? k with
        | none => simp [hc, hi, hk, bind, Option.bind] at h
        | some gs =>
          simp only [hc, hi, hk, bind, Option.bind] at h
          split at h
          next hh =>
            have heq : (if k == i then .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i)))
                (cs.set! j u) else t : Node) = m := by
              by_cases hb : (k == i) = true
              · rw [ite_eq_left hb]
                rw [ite_eq_left hb] at h
                exact Option.some.inj h
              · rw [ite_eq_right hb]
                rw [ite_eq_right hb] at h
                exact Option.some.inj h
            subst m
            simp only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at hh
            obtain ⟨⟨⟨he, ht⟩, hj⟩, hcnt⟩ := hh
            subst U
            cases T <;> try cases hi
            rename_i s d
            rw [updateEo]
            exact collapseCtor hc hi hk ht hcnt hj (updateArgNe rfl hn)
          next => cases h
  · rename_i j t u
    cases hc : tupleElems? t with
    | none => simp [hc, bind, Option.bind] at h
    | some cs =>
      simp only [hc, bind, Option.bind] at h
      split at h
      next hj =>
        cases h
        simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hj
        change __mk_dt_collapse_updater_rhs (mkIndexedNode .TUPLE_UPDATE #[j] #[t, u]).toEo = _
        rw [tupleUpdateEo, __mk_dt_collapse_updater_rhs.eq_2, tupleElems_spec hc, ← Int.toNat_of_nonneg hj.1]
        exact tupleSet _ _ _ (updateArgNe rfl hn) hj.2
      next => cases h
  · cases h

theorem collapseUpdater_step [LogosFacts] {n m : Node} (h : shapeOk .collapseUpdater n m = true)
    (hn : n.WellTyped) (hm : m.toEo ≠ .Stuck) :
    __eo_prog_dt_collapse_updater (eqFormula n m) = eqFormula n m := by
  rw [eqFormula, eoApp2, __eo_prog_dt_collapse_updater.eq_1, collapseUpdaterEval (beq_iff_eq.mp h) hn,
    requires_self hm]

private abbrev dtUpdater (s : String) (d : DtDecl) (i j : Nat) (t a : Term) : Term :=
  .Apply (.Apply (.UOp1 .update (selTerm s d i j)) t) a

private theorem dtElimFields (s : String) (d : DtDecl) (i j : Nat) (t a : Term) (ks : List Nat)
    (c : Term) (hc : c ≠ .Stuck) :
    __dt_updater_elim_rhs (dtUpdater s d i j t a) (eoList (ks.map (selTerm s d i))) c =
      (ks.map fun k => if k == j then a else .Apply (selTerm s d i k) t).foldl Term.Apply c := by
  induction ks generalizing c with
  | nil =>
    change __dt_updater_elim_rhs (dtUpdater s d i j t a) .__eo_List_nil c = c
    rw [__dt_updater_elim_rhs.eq_5 _ _ _ (by simp [dtUpdater]) (by simp) (by simp) hc,
      __eo_l_1___dt_updater_elim_rhs.eq_3 _ _ _ _ hc]
  | cons k ks ih =>
    rw [List.map_cons, eoList, __dt_updater_elim_rhs.eq_4 _ _ _ _ _ _ hc, eo_eq (by simp [selTerm]) (by simp [selTerm])]
    by_cases he : k = j
    · subst k
      rw [decide_eq_true rfl, eo_ite_true]
      simp only [List.map_cons, beq_self_eq_true, ite_true, List.foldl_cons]
      exact ih _ (by simp)
    · have hs : selTerm s d i k ≠ selTerm s d i j := fun h => he (Term.DtSel.inj h).2.2.2
      rw [decide_eq_false hs, eo_ite_false, __eo_l_1___dt_updater_elim_rhs.eq_2 _ _ _ _ _ _ hc]
      simp only [List.map_cons, ite_eq_right (fun h => he (beq_iff_eq.mp h)), List.foldl_cons]
      exact ih _ (by simp)

private abbrev tupleUpdater (j : Nat) (t a : Term) : Term :=
  .Apply (.Apply (.UOp1 .tuple_update (.Numeral (j : Int))) t) a

private abbrev tupleSel (k : Nat) : Term := .UOp1 .tuple_select (.Numeral (k : Int))

private theorem tupleElimFields (j : Nat) (t u : Node) (ks : List Nat) :
    __tuple_updater_elim_rhs (tupleUpdater j t.toEo u.toEo) (eoList (ks.map tupleSel)) =
      (mkTupleNode (ks.map fun k => if k == j then u else mkIndexedNode .TUPLE_SELECT #[k] #[t])).toEo := by
  let field := fun k : Nat => if k == j then u else mkIndexedNode .TUPLE_SELECT #[k] #[t]
  have hne (xs : List Node) : (mkTupleNode xs).toEo ≠ .Stuck := by
    cases xs with
    | nil =>
      change (mkNode .TUPLE_UNIT #[]).toEo ≠ _
      rw [unitEo]
      simp
    | cons x xs =>
      change (mkNode .TUPLE #[x, mkTupleNode xs]).toEo ≠ _
      simp [tupleEo, eoApp2]
  induction ks with
  | nil =>
    change __tuple_updater_elim_rhs (tupleUpdater j t.toEo u.toEo) .__eo_List_nil = (mkNode .TUPLE_UNIT #[]).toEo
    rw [__tuple_updater_elim_rhs.eq_4 _ _ (by simp [tupleUpdater]) (by simp) (by simp),
      __eo_l_1___tuple_updater_elim_rhs.eq_2, unitEo]
  | cons k ks ih =>
    change __tuple_updater_elim_rhs (tupleUpdater j t.toEo u.toEo)
      (.Apply (.Apply .__eo_List_cons (tupleSel k)) (eoList (ks.map tupleSel))) =
      (mkNode .TUPLE #[field k, mkTupleNode (ks.map field)]).toEo
    rw [__tuple_updater_elim_rhs.eq_3, eo_eq (by simp) (by simp), tupleEo, eoApp2]
    by_cases he : k = j
    · subst k
      rw [decide_eq_true rfl, eo_ite_true, ih, mk_apply (by simp) (hne _)]
      simp [field]
    · rw [decide_eq_false (fun e : Term.Numeral (k : Int) = .Numeral (j : Int) =>
        he (Int.ofNat_inj.mp (Term.Numeral.inj e))), eo_ite_false, __eo_l_1___tuple_updater_elim_rhs.eq_1,
        ih, mk_apply (by simp) (hne _)]
      simp [field, he, tupleSelectorEo]

private theorem eliminationCtor [LogosFacts] (s : String) (d : DtDecl) (i j : Nat) (t u : Node) (fs : List TypeNode)
    (hf : (TypeNode.datatype s d).dtFields? i = some fs) (ht : typedAs t (.datatype s d) = true)
    (hj : j < fs.length) :
    let c := Node.const (.dtCons (.datatype s d) i)
    let cs := updateFields fs.length j u (fun k => .app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype s d) i k))) #[t])
    __mk_dt_updater_elim_conc (dtUpdater s d i j t.toEo u.toEo)
      (iteNode (.app (.node .APPLY_TESTER c) #[t]) (.app (.node .APPLY_CONSTRUCTOR c) cs.toArray) t).toEo =
      .Boolean true := by
  dsimp only
  let cs := updateFields fs.length j u (fun k => .app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype s d) i k))) #[t])
  let c := ctorTerm s d i
  obtain ⟨dt, dc, hd, hc, he⟩ := fieldsSpec hf
  have hlen : fs.length = dc.toList.length := by rw [← he, List.length_map]
  have htype := typeOf (beq_iff_eq.mp ht : varTy (.datatype s d) = some t.smtTypeF)
  have htne := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact typedAs_wellTyped ht)
  have hcform : __dt_get_selectors (__eo_typeof t.toEo) c =
      eoList ((List.range' 0 fs.length).map (selTerm s d i)) := by
    rw [htype, TypeNode.toEo, __dt_get_selectors.eq_5 _ _ (by simp) (by simp [c, ctorTerm])
      (by simp) (by simp), hlen]
    exact selectors hd hc
  have hit : __eo_is_neg (.Numeral (j : Int)) = .Boolean false := by
    simp [__eo_is_neg, native_zlt, Int.not_lt.mpr (Int.natCast_nonneg _)]
  have hmk : __mk_dt_updater_elim_rhs (dtUpdater s d i j t.toEo u.toEo) c
      (__dt_get_selectors (__eo_typeof t.toEo) c) = (cs.map Node.toEo).foldl Term.Apply c := by
    rw [hcform, __mk_dt_updater_elim_rhs.eq_3 _ _ _ _ _ (by simp [c, ctorTerm]) (eoList_ne _),
      dtSelectIndex _ _ _ hj, hit, requires_self (by simp), htype, TypeNode.toEo,
      dtFindCtor hd (List.getElem?_eq_some_iff.mp hc).1, dtElimFields _ _ _ _ _ _ _ _ (by simp [ctorTerm])]
    congr 1
    simp only [cs, updateFields, List.range_eq_range', List.map_map]
    apply List.map_congr_left
    intro k _
    by_cases h : (k == j) = true
    · simp [beq_iff_eq.mp h]
    · simpa only [ite_eq_right h, Function.comp_apply] using (selectorEo s d i k t).symm
  have hi : (iteNode (.app (.node .APPLY_TESTER (.const (.dtCons (.datatype s d) i))) #[t])
      (.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype s d) i))) cs.toArray) t).toEo =
      .Apply (.Apply (.Apply (.UOp .ite) (.Apply (.UOp1 .is c) t.toEo))
        ((cs.map Node.toEo).foldl Term.Apply c)) t.toEo := by
    simp [iteNode, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, nodeEoShape,
      Node.toEo, Const.toEo, ctorTerm, c]
  change __mk_dt_updater_elim_conc _ (iteNode _ (.app _ cs.toArray) _).toEo = _
  rw [hi, __mk_dt_updater_elim_conc.eq_3, eo_eq_self htne]
  change __eo_requires (.Boolean true) (.Boolean true)
    (__eo_requires (__mk_dt_updater_elim_rhs (dtUpdater s d i j t.toEo u.toEo) c
      (__dt_get_selectors (__eo_typeof t.toEo) c)) _ _) = _
  rw [requires_true, hmk, requires_self (spineNeStuck (by simp [c, ctorTerm]) _)]

private theorem eliminationTuple [LogosFacts] (j : Nat) (t u : Node) (fs : List TypeNode)
    (ht : typedAs t (TypeNode.mkTuple fs) = true) (hj : j < fs.length) (hm : (mkTupleNode
      (updateFields fs.length j u (fun k => mkIndexedNode .TUPLE_SELECT #[k] #[t]))).toEo ≠ .Stuck) :
    __mk_dt_updater_elim_conc (tupleUpdater j t.toEo u.toEo)
      (mkTupleNode (updateFields fs.length j u (fun k => mkIndexedNode .TUPLE_SELECT #[k] #[t]))).toEo =
      .Boolean true := by
  rcases fs with _ | ⟨f, fs⟩
  · simp at hj
  · have htype := typeOf (beq_iff_eq.mp ht : varTy (TypeNode.mkTuple (f :: fs)) = some t.smtTypeF)
    rw [__mk_dt_updater_elim_conc.eq_2 _ _ _ _ hm, htype]
    have hsel : __dt_get_selectors (TypeNode.mkTuple (f :: fs)).toEo (.UOp .tuple) =
        eoList ((List.range' 0 (f :: fs).length).map tupleSel) := by
      change __dt_get_selectors (TypeNode.tuple f (TypeNode.mkTuple fs)).toEo (.UOp .tuple) = _
      rw [TypeNode.toEo, __dt_get_selectors.eq_3]
      exact tupleSelectors (f :: fs) 0
    rw [hsel, __mk_dt_updater_elim_rhs.eq_4 _ _ _ _ (eoList_ne _), tupleElimFields]
    simpa only [updateFields, List.range_eq_range'] using requires_self hm (.Boolean true)

private theorem updaterElimEval [LogosFacts] {n m : Node} (h : updaterElimRhs? n = some m)
    (hm : m.toEo ≠ .Stuck) :
    (∃ f t a, n.toEo = .Apply (.Apply f t) a) ∧
      __mk_dt_updater_elim_conc n.toEo m.toEo = .Boolean true := by
  unfold updaterElimRhs? at h
  split at h
  · rename_i T i j t u
    cases hf : T.dtFields? i with
    | none => simp [hf, bind, Option.bind] at h
    | some fs =>
      simp only [hf, bind, Option.bind] at h
      split at h
      next hh =>
        cases h
        obtain ⟨ht, hj⟩ := Bool.and_eq_true_iff.mp hh
        cases T <;> try cases hf
        rename_i s d
        rw [updateEo]
        exact ⟨⟨_, _, _, rfl⟩, eliminationCtor s d i j t u fs hf ht (of_decide_eq_true hj)⟩
      next => cases h
  · rename_i j t u
    cases ht : tupleSort? t with
    | none => simp [ht, bind, Option.bind] at h
    | some p =>
      obtain ⟨T, fs⟩ := p
      simp only [ht, bind, Option.bind] at h
      split at h
      next hh =>
        cases h
        obtain ⟨ha, rfl⟩ := tupleSort_spec ht
        obtain ⟨hj, hlt⟩ := Bool.and_eq_true_iff.mp hh
        change (∃ f x a : Term, (mkIndexedNode .TUPLE_UPDATE #[j] #[t, u]).toEo = .Apply (.Apply f x) a) ∧ _
        rw [tupleUpdateEo]
        refine ⟨⟨_, _, _, rfl⟩, ?_⟩
        change __mk_dt_updater_elim_conc (mkIndexedNode .TUPLE_UPDATE #[j] #[t, u]).toEo _ = _
        rw [show (mkIndexedNode .TUPLE_UPDATE #[j] #[t, u]).toEo = tupleUpdater j.toNat t.toEo u.toEo by
          rw [tupleUpdateEo]
          change _ = Term.Apply (.Apply (.UOp1 .tuple_update (.Numeral (j.toNat : Int))) t.toEo) u.toEo
          rw [Int.toNat_of_nonneg (of_decide_eq_true hj)]]
        exact eliminationTuple _ _ _ _ ha (of_decide_eq_true hlt) hm
      next => cases h
  · cases h

theorem updaterElim_step [LogosFacts] {n m : Node} (h : shapeOk .updaterElim n m = true)
    (hm : m.toEo ≠ .Stuck) :
    __eo_prog_dt_updater_elim (eqFormula n m) = eqFormula n m := by
  obtain ⟨⟨f, t, a, hn⟩, hc⟩ := updaterElimEval (beq_iff_eq.mp h) hm
  rw [hn] at hc
  rw [eqFormula, hn, eoApp2, __eo_prog_dt_updater_elim.eq_1, hc, requires_true]

end Telos.DtRewrite
