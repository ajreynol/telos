import TelosProofs.Core.Theory.Datatypes.Shape

/-! Constructor selector lists and datatype projections. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

theorem selectorEo (s : String) (d : DtDecl) (i j : Nat) (t : Node) :
    (Node.app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype s d) i j))) #[t]).toEo =
      .Apply (selTerm s d i j) t.toEo := by
  simp [toEo_app, Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo, selTerm]

theorem testerEo (s : String) (d : DtDecl) (i : Nat) (t : Node) :
    (Node.app (.node .APPLY_TESTER (.const (.dtCons (.datatype s d) i))) #[t]).toEo =
      .Apply (.UOp1 .is (ctorTerm s d i)) t.toEo := by
  simp [toEo_app, Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo, ctorTerm]

theorem tupleSelectorEo (j : Int) (t : Node) :
    (mkIndexedNode .TUPLE_SELECT #[j] #[t]).toEo = .Apply (.UOp1 .tuple_select (.Numeral j)) t.toEo := by
  simp [mkIndexedNode, toEo_app, Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]

theorem tupleSelectors (fs : List TypeNode) (j : Nat) :
    __tuple_get_selectors_rec (TypeNode.mkTuple fs).toEo (.Numeral (j : Int)) =
      eoList ((List.range' j fs.length).map (fun k : Nat => .UOp1 .tuple_select (.Numeral (k : Int)))) := by
  induction fs generalizing j with
  | nil =>
    change __tuple_get_selectors_rec TypeNode.unitTuple.toEo _ = _
    rw [TypeNode.toEo]
    rfl
  | cons f fs ih =>
    change __tuple_get_selectors_rec (TypeNode.tuple f (TypeNode.mkTuple fs)).toEo _ = _
    rw [TypeNode.toEo, __tuple_get_selectors_rec] <;> try simp
    change __eo_mk_apply (.Apply .__eo_List_cons (.UOp1 .tuple_select (.Numeral (j : Int))))
      (__tuple_get_selectors_rec (TypeNode.mkTuple fs).toEo (.Numeral ((j : Int) + 1))) = _
    rw [show (j : Int) + 1 = (↑(j+1) : Int) by omega, ih, mk_apply (by simp) (eoList_ne _)]
    simp only [List.range'_succ, List.map_cons, eoList]

private theorem tupleInstRec (fs : List TypeNode) (t : Node) (ht : t.toEo ≠ .Stuck) (j : Nat) :
    __mk_dt_inst_tuple_rec (TypeNode.mkTuple fs).toEo t.toEo (.Numeral (j : Int)) =
      (mkTupleNode ((List.range' j fs.length).map fun k : Nat => mkIndexedNode .TUPLE_SELECT #[k] #[t])).toEo := by
  induction fs generalizing j with
  | nil =>
    change __mk_dt_inst_tuple_rec TypeNode.unitTuple.toEo _ _ = (mkNode .TUPLE_UNIT #[]).toEo
    rw [TypeNode.toEo, __mk_dt_inst_tuple_rec.eq_3 _ _ ht (by simp), unitEo]
  | cons f fs ih =>
    change __mk_dt_inst_tuple_rec (TypeNode.tuple f (TypeNode.mkTuple fs)).toEo _ _ = _
    rw [TypeNode.toEo, __mk_dt_inst_tuple_rec.eq_4 _ _ _ _ ht (by simp),
      List.length_cons, List.range'_succ, List.map_cons]
    change __eo_mk_apply (.Apply (.UOp .tuple) (.Apply (.UOp1 .tuple_select (.Numeral (j : Int))) t.toEo))
      (__mk_dt_inst_tuple_rec (TypeNode.mkTuple fs).toEo t.toEo (.Numeral ((j : Int) + 1))) =
      (mkNode .TUPLE #[mkIndexedNode .TUPLE_SELECT #[j] #[t], mkTupleNode _]).toEo
    rw [show (j : Int) + 1 = (↑(j+1) : Int) by omega, ih, mk_apply (by simp) (tupleNeStuck _),
      tupleEo, tupleSelectorEo]
    rfl

theorem tupleInst_step [LogosFacts] {t n m : Node} (h : shapeOk (.tupleInst t) n m = true) :
    __eo_prog_dt_inst (eqFormula n m) = eqFormula n m := by
  cases hs : tupleSort? t with
  | none => simp [shapeOk, hs] at h
  | some info =>
    obtain ⟨T, fs⟩ := info
    simp only [shapeOk, hs, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ha, rfl⟩ := tupleSort_spec hs
    have ht := typeOf (beq_iff_eq.mp ha : varTy (TypeNode.mkTuple fs) = some t.smtTypeF)
    have hx := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact typedAs_wellTyped ha)
    have hi : __mk_dt_inst_tuple (TypeNode.mkTuple fs).toEo t.toEo = (tupleInst t fs.length).toEo := by
      rw [tupleInst, List.range_eq_range']
      cases fs with
      | nil =>
        change __mk_dt_inst_tuple TypeNode.unitTuple.toEo _ = (mkNode .TUPLE_UNIT #[]).toEo
        rw [TypeNode.toEo, __mk_dt_inst_tuple.eq_3 _ hx, unitEo]
      | cons f fs =>
        change __mk_dt_inst_tuple (TypeNode.tuple f (TypeNode.mkTuple fs)).toEo _ = _
        rw [TypeNode.toEo, __mk_dt_inst_tuple.eq_2 _ _ _ hx]
        exact tupleInstRec (f :: fs) t hx 0
    rw [eqFormula, Template.toEo_eq, eqFormula, eoApp2, eoApp2,
      show mkTrue.toEo = .Boolean true by simp [mkTrue, Node.toEo, Const.toEo],
      __eo_prog_dt_inst.eq_1, __mk_dt_inst_prem.eq_2 _ hx, ht, hi, tupleInst, requires_self (tupleNeStuck _)]

theorem selectIndex (f : Nat → Term) (inj : Function.Injective f) (ne : ∀ j, f j ≠ .Stuck)
    {j count : Nat} (h : j < count) :
    __eo_list_find .__eo_List_cons (eoList ((List.range' 0 count).map f)) (f j) = .Numeral (j : Int) := by
  have hv : ((List.range' 0 count).map f)[j]? = some (f j) := by
    simp [List.getElem?_map, List.getElem?_range' h]
  exact listFindAt ((List.nodup_range' 1).map inj) hv
    (fun v hv => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv; exact ne j)

theorem dtSelectIndex (s : String) (d : DtDecl) (i : Nat) {j count : Nat} (h : j < count) :
    __eo_list_find .__eo_List_cons (eoList ((List.range' 0 count).map (selTerm s d i))) (selTerm s d i j) =
      .Numeral (j : Int) :=
  selectIndex _ (fun _ _ he => (Term.DtSel.inj he).2.2.2) (by simp) h

theorem dtGetSelectors (s : String) (d : DtDecl) (i : Nat) (as : List Term) :
    __dt_get_selectors_of_app (.DatatypeType (native_string_lit s) d.toEo)
        (as.foldl Term.Apply (ctorTerm s d i)) = __eo_dt_selectors (ctorTerm s d i) := by
  rw [selectorsFold _ _ (by simp) (by simp [ctorTerm]), __dt_get_selectors_of_app.eq_4 _ _ (by simp)
    (by simp [ctorTerm]) (by simp [ctorTerm]), __dt_get_selectors.eq_5 _ _ (by simp) (by simp [ctorTerm])
    (by simp) (by simp)]

theorem tupleGetSelectors {f : TypeNode} {fs : List TypeNode} {a r : Node} :
    __dt_get_selectors_of_app (TypeNode.mkTuple (f :: fs)).toEo (mkNode .TUPLE #[a, r]).toEo =
      eoList ((List.range' 0 (f :: fs).length).map (fun k : Nat => .UOp1 .tuple_select (.Numeral (k : Int)))) := by
  have hT := sortNotStuck (TypeNode.mkTuple (f :: fs))
  rw [tupleEo, eoApp2, __dt_get_selectors_of_app.eq_3 _ _ _ hT,
    __dt_get_selectors_of_app.eq_3 _ _ _ hT, __dt_get_selectors_of_app.eq_4 _ _ hT (by simp) (by simp)]
  change __dt_get_selectors (TypeNode.tuple f (TypeNode.mkTuple fs)).toEo (.UOp .tuple) = _
  rw [TypeNode.toEo, __dt_get_selectors.eq_3]
  exact tupleSelectors (f :: fs) 0

private theorem collapseSelectorEval [LogosFacts] {n m : Node} (h : collapseSelectorRhs? n = some m) :
    ∃ s t, n.toEo = .Apply s t ∧
      __assoc_nil_nth .__eo_List_cons (__dt_arg_list t)
        (__eo_list_find .__eo_List_cons (__dt_get_selectors_of_app (__eo_typeof t) t) s) = m.toEo := by
  unfold collapseSelectorRhs? at h
  split at h
  · rename_i T i j t
    cases hc : consApp? t with
    | none => simp [hc, bind, Option.bind] at h
    | some info =>
      obtain ⟨U, k, cs⟩ := info
      cases hf : T.dtFields? i with
      | none => simp [hc, hf, bind, Option.bind] at h
      | some fs =>
        simp only [hc, hf, bind, Option.bind] at h
        split at h
        next hh =>
          simp only [Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at hh
          obtain ⟨⟨⟨he, hk⟩, ht⟩, hj⟩ := hh
          subst U; subst k
          cases T <;> try cases hf
          rename_i s d
          obtain ⟨dt, c, hd, hi, he⟩ := fieldsSpec hf
          have hm : (cs.toList.map Node.toEo)[j]? = some m.toEo := by rw [List.getElem?_map, Array.getElem?_toList, h]; rfl
          have htype := typeOf (beq_iff_eq.mp ht : varTy (.datatype s d) = some t.smtTypeF)
          rw [consApp_spec hc, consEo] at htype
          refine ⟨selTerm s d i j, t.toEo, ?_, ?_⟩
          · exact selectorEo s d i j t
          · rw [consApp_spec hc, consEo, htype, TypeNode.toEo, dtGetSelectors, selectors hd hi,
              dtSelectIndex _ _ _ (by simpa [← he] using hj), ctorArgs, listNth hm]
        next => cases h
  · rename_i j t
    cases ht : tupleSort? t with
    | none => simp [ht, bind, Option.bind] at h
    | some pair =>
      obtain ⟨T, fs⟩ := pair
      cases hc : tupleElems? t with
      | none => simp [ht, hc, bind, Option.bind] at h
      | some cs =>
        simp only [ht, hc, bind, Option.bind] at h
        split at h
        next hj =>
          simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hj
          obtain ⟨ha, rfl⟩ := tupleSort_spec ht
          obtain ⟨f, fs, rfl⟩ : ∃ f fs', fs = f :: fs' := by
            cases fs with
            | nil => simp at hj
            | cons f fs => exact ⟨f, fs, rfl⟩
          obtain ⟨a, cs, rfl⟩ : ∃ a cs', cs = a :: cs' := by
            cases cs with
            | nil => simp at h
            | cons a cs => exact ⟨a, cs, rfl⟩
          have hcast : (j.toNat : Int) = j := Int.toNat_of_nonneg hj.1
          have hm : ((a :: cs).map Node.toEo)[j.toNat]? = some m.toEo := by rw [List.getElem?_map, h]; rfl
          have htype := typeOf (beq_iff_eq.mp ha : varTy (TypeNode.mkTuple (f :: fs)) = some t.smtTypeF)
          rw [tupleElems_spec hc] at htype
          refine ⟨.UOp1 .tuple_select (.Numeral j), t.toEo, tupleSelectorEo j t, ?_⟩
          have hs := tupleGetSelectors (f := f) (fs := fs) (a := a) (r := mkTupleNode cs)
          change __dt_get_selectors_of_app _ (mkTupleNode (a :: cs)).toEo = _ at hs
          rw [tupleElems_spec hc, htype, tupleArgs, hs, ← hcast,
            selectIndex _ (fun _ _ he => Int.ofNat_inj.mp (Term.Numeral.inj (Term.UOp1.inj he).2))
              (by simp) hj.2, listNth hm]
        next => cases h
  · cases h

theorem collapseSelector_step [LogosFacts] {n m : Node} (h : shapeOk .collapseSelector n m = true)
    (hm : m.toEo ≠ .Stuck) :
    __eo_prog_dt_collapse_selector (eqFormula n m) = eqFormula n m := by
  obtain ⟨s, t, hn, hc⟩ := collapseSelectorEval (beq_iff_eq.mp h)
  rw [eqFormula, hn, eoApp2, __eo_prog_dt_collapse_selector.eq_1, hc, requires_self hm]

theorem dtConstructors {s : String} {d : DtDecl} {dt : Dt} (hd : d.lookup? s = some dt) :
    __eo_dt_constructors (.DatatypeType (native_string_lit s) d.toEo) =
      eoList (DtTester.ctorTerms (native_string_lit s) d.toEo dt.toList 0) := by
  change __eo_datatype_constructors_rec _ _ (__eo_dd_lookup (native_string_lit s) d.toEo) 0 = _
  rw [DtTester.lookup_eq, hd]
  exact DtTester.constructor_list _ _ _ _

private theorem dtConsAt {s : String} {d : DtDecl} {dt : Dt} {i : Nat} (hi : i < dt.toList.length) :
    (DtTester.ctorTerms (native_string_lit s) d.toEo dt.toList 0)[i]? = some (ctorTerm s d i) := by
  have go (cs : List DtCons) (j k : Nat) (h : j < cs.length) :
      (DtTester.ctorTerms (native_string_lit s) d.toEo cs k)[j]? = some (ctorTerm s d (k+j)) := by
    induction cs generalizing j k with
    | nil => simp at h
    | cons c cs ih =>
      cases j with
      | zero => rfl
      | succ j =>
        change (DtTester.ctorTerms (native_string_lit s) d.toEo cs (k+1))[j]? = _
        rw [show k + (j+1) = (k+1) + j by omega]
        exact ih _ _ (by simp at h; omega)
  simpa using go dt.toList i 0 hi

private theorem ctorTermsShape (s : String) (d : DtDecl) (cs : List DtCons) (i : Nat) :
    (DtTester.ctorTerms (native_string_lit s) d.toEo cs i).Nodup ∧
      (∀ v ∈ DtTester.ctorTerms (native_string_lit s) d.toEo cs i, ∃ j ≥ i, v = ctorTerm s d j) := by
  induction cs generalizing i with
  | nil => simp [DtTester.ctorTerms]
  | cons c cs ih =>
    obtain ⟨hn, hs⟩ := ih (i+1)
    refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
    · intro hm
      obtain ⟨j, hj, he⟩ := hs _ hm
      have hi := (Term.DtCons.inj he).2.2
      change i = j at hi
      omega
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨i, Nat.le_refl _, rfl⟩
      · obtain ⟨j, hj, he⟩ := hs _ hv
        exact ⟨j, by omega, he⟩

theorem dtFindCtor {s : String} {d : DtDecl} {dt : Dt} {i : Nat} (hd : d.lookup? s = some dt)
    (hi : i < dt.toList.length) :
    __assoc_nil_nth .__eo_List_cons (__eo_dt_constructors (.DatatypeType (native_string_lit s) d.toEo))
      (__eo_list_find .__eo_List_cons (__dt_get_constructors (.DatatypeType (native_string_lit s) d.toEo))
        (ctorTerm s d i)) = ctorTerm s d i := by
  rw [__dt_get_constructors.eq_5 _ (by simp) (by simp) (by simp) (by simp), dtConstructors hd]
  obtain ⟨hn, hs⟩ := ctorTermsShape s d dt.toList 0
  have ha := dtConsAt (s := s) (d := d) hi
  rw [listFindAt hn ha (fun v hm => by obtain ⟨j, _, rfl⟩ := hs v hm; simp [ctorTerm]), listNth ha]

private theorem dtEqCons (s : String) (d : DtDecl) {i k : Nat}
    (hi : ((TypeNode.datatype s d).dtFields? i).isSome = true)
    (hk : ((TypeNode.datatype s d).dtFields? k).isSome = true) (as : List Term) :
    __dt_eq_cons (ctorTerm s d i) (as.foldl Term.Apply (ctorTerm s d k)) = .Boolean (i == k) := by
  have peel (as : List Term) (f : Term) :
      __dt_eq_cons (ctorTerm s d i) (as.foldl Term.Apply f) = __dt_eq_cons (ctorTerm s d i) f := by
    induction as generalizing f with
    | nil => rfl
    | cons a as ih =>
      rw [List.foldl_cons, ih, __dt_eq_cons.eq_4 _ _ _ (by simp [ctorTerm]) (by simp [ctorTerm])]
  rw [peel, __dt_eq_cons.eq_5 _ _ (by simp [ctorTerm]) (by simp [ctorTerm]) (by simp [ctorTerm]) (by simp [ctorTerm])]
  change __eo_requires (ctorOk (ctorTerm s d i)) (.Boolean true)
    (__eo_ite (__eo_eq (ctorTerm s d i) (ctorTerm s d k)) (.Boolean true)
      (__eo_requires (ctorOk (ctorTerm s d k)) (.Boolean true) (.Boolean false))) = _
  rw [ctorTermOk hi, ctorTermOk hk, requires_true, requires_true, eo_eq (by simp [ctorTerm]) (by simp [ctorTerm])]
  by_cases he : i = k
  · subst k
    rw [decide_eq_true rfl, eo_ite_true, beq_self_eq_true]
  · have hn : ctorTerm s d k ≠ ctorTerm s d i := fun h => he (Term.DtCons.inj h).2.2.symm
    rw [decide_eq_false hn, eo_ite_false]
    simp [he]

theorem collapseTester_step [LogosFacts] {n m : Node} (h : shapeOk .collapseTester n m = true)
    (hm : m.toEo ≠ .Stuck) :
    __eo_prog_dt_collapse_tester (eqFormula n m) = eqFormula n m := by
  replace h : collapseTesterRhs? n = some m := beq_iff_eq.mp h
  unfold collapseTesterRhs? at h
  split at h
  · rename_i T i t
    cases hc : consApp? t with
    | none => simp [hc, bind, Option.bind] at h
    | some p =>
      obtain ⟨U, k, cs⟩ := p
      simp only [hc, bind, Option.bind] at h
      split at h
      next hh =>
        cases h
        simp only [Bool.and_eq_true_iff, beq_iff_eq] at hh
        obtain ⟨⟨⟨he, ht⟩, hi⟩, hk⟩ := hh
        subst U
        cases T <;> try cases hi
        rename_i s d
        obtain ⟨dt, c, hd, he⟩ := constructorExists hi
        have hlt := (List.getElem?_eq_some_iff.mp he).1
        have htype := typeOf (beq_iff_eq.mp ht : varTy (.datatype s d) = some t.smtTypeF)
        rw [eqFormula, testerEo, eoApp2, __eo_prog_dt_collapse_tester.eq_1,
          htype, TypeNode.toEo, dtFindCtor hd hlt, consApp_spec hc, consEo, dtEqCons _ _ hi hk]
        have hm' : (mkBool (i == k)).toEo = .Boolean (i == k) := by rw [mkBool, Node.toEo, Const.toEo]
        rw [← hm', requires_self hm]
      next => cases h
  · cases h

end Telos.DtRewrite
