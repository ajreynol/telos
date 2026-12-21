import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Datatypes.DtTester
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Step.Lemma

open Eo Smtm SmtEval

namespace Telos.DtTester

open Node Template
open AciProof (eo_eq eo_ite_true eo_ite_false requires_true eoList_ne mk_apply)

theorem lookup_eq (s : String) (d : DtDecl) :
    __eo_dd_lookup (native_string_lit s) d.toEo = ((d.lookup? s).map Dt.toEo).getD .null := by
  cases d with
  | nil => rfl
  | cons n dt rest =>
    by_cases h : s = n
    · subst n
      simp [DtDecl.toEo, __eo_dd_lookup, native_streq, native_ite, DtDecl.lookup?]
    · have hname : native_string_lit s ≠ native_string_lit n := by
        intro he
        apply h
        apply String.toList_injective
        simpa [native_string_lit, List.map_map, Function.comp_def] using congrArg (List.map Char.ofNat) he
      simp only [DtDecl.toEo, __eo_dd_lookup, native_streq, decide_eq_false hname, native_ite, Bool.false_eq_true,
        ↓reduceIte, DtDecl.lookup?, beq_iff_eq, Ne.symm h, lookup_eq s rest]
termination_by structural d

def ctorTerms (s : native_String) (d : DatatypeDecl) : List DtCons → Nat → List Term
  | [], _ => []
  | _ :: cs, i => .DtCons s d i :: ctorTerms s d cs (i + 1)

theorem constructor_list (s : native_String) (d : DatatypeDecl) (dt : Dt) (i : Nat) :
    __eo_datatype_constructors_rec s d dt.toEo i = eoList (ctorTerms s d dt.toList i) := by
  cases dt with
  | null => rfl
  | sum c rest =>
    change __eo_mk_apply (.Apply .__eo_List_cons (.DtCons s d i))
      (__eo_datatype_constructors_rec s d rest.toEo (i + 1)) = _
    rw [constructor_list s d rest (i + 1), AciProof.mk_apply (by simp) (AciProof.eoList_ne _)]
    rfl
termination_by structural dt

private theorem list_ok (xs : List Term) :
    __eo_is_list .__eo_List_cons (eoList xs) = .Boolean true := by
  have hnil : __eo_get_nil_rec .__eo_List_cons (eoList xs) = .__eo_List_nil := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change __eo_requires .__eo_List_cons .__eo_List_cons (__eo_get_nil_rec .__eo_List_cons (eoList xs)) = _
      rw [ih]
      rfl
  cases xs with
  | nil => rfl
  | cons x xs =>
    change __eo_is_ok (__eo_get_nil_rec .__eo_List_cons (eoList (x :: xs))) = _
    rw [hnil]
    rfl

private theorem find_ctor (s : native_String) (d : DatatypeDecl) (cs : List DtCons)
    (k i : Nat) (n : Int) (h : i < cs.length) :
    __eo_list_find_rec (eoList (ctorTerms s d cs k)) (.DtCons s d (k + i)) (.Numeral n) =
      .Numeral (n + i) := by
  induction cs generalizing k i n with
  | nil => simp at h
  | cons c cs ih =>
    rw [show eoList (ctorTerms s d (c :: cs) k) =
      .Apply (.Apply .__eo_List_cons (.DtCons s d k)) (eoList (ctorTerms s d cs (k + 1))) from rfl]
    rw [__eo_list_find_rec.eq_4 _ _ _ _ _ (by simp) (by simp), eo_eq (by simp) (by simp)]
    cases i with
    | zero => simp only [Nat.add_zero, decide_true, eo_ite_true, Nat.cast_zero, Int.add_zero]
    | succ i =>
      have hne : Term.DtCons s d (k + (i + 1)) ≠ .DtCons s d k := by
        intro h
        have h' := (Term.DtCons.inj h).2.2
        change k + (i + 1) = k at h'
        omega
      rw [decide_eq_false hne, eo_ite_false]
      change __eo_list_find_rec (eoList (ctorTerms s d cs (k + 1))) (.DtCons s d (k + (i + 1)))
        (.Numeral (n + 1)) = _
      rw [show k + (i + 1) = k + 1 + i by omega, ih _ i _ (by simp at h; omega)]
      rw [show (n + 1 + (i : Int)) = n + (↑(i + 1) : Int) by omega]

private theorem nth_ctor (s : native_String) (d : DatatypeDecl) (cs : List DtCons)
    (k i : Nat) (h : i < cs.length) :
    __assoc_nil_nth .__eo_List_cons (eoList (ctorTerms s d cs k)) (.Numeral (i : Int)) =
      .DtCons s d (k + i) := by
  induction cs generalizing k i with
  | nil => simp at h
  | cons c cs ih =>
    rw [show eoList (ctorTerms s d (c :: cs) k) =
      .Apply (.Apply .__eo_List_cons (.DtCons s d k)) (eoList (ctorTerms s d cs (k + 1))) from rfl]
    cases i with
    | zero =>
      change __assoc_nil_nth .__eo_List_cons (.Apply (.Apply .__eo_List_cons (.DtCons s d k)) _)
        (.Numeral 0) = .DtCons s d k
      rw [__assoc_nil_nth.eq_4 _ _ _ _ (by simp), eo_eq (by simp) (by simp), decide_eq_true rfl, eo_ite_true]
    | succ i =>
      have hn : (↑(i + 1) : Int) ≠ 0 := by omega
      rw [__assoc_nil_nth.eq_5 _ _ _ (by simp) (by simp) (by simp)
          (fun _ _ _ _ hz => hn (Term.Numeral.inj hz)),
        __eo_l_1___assoc_nil_nth.eq_3 _ _ _ _ _ (by simp) (by simp),
        eo_eq (by simp) (by simp), decide_eq_true rfl]
      change __eo_requires (.Boolean true) (.Boolean true) (__assoc_nil_nth .__eo_List_cons
        (eoList (ctorTerms s d cs (k + 1))) (.Numeral ((i + 1 : Nat) - 1 : Int))) = _
      rw [requires_true, show ((i + 1 : Nat) - 1 : Int) = (i : Int) by omega, ih _ i (by simp at h; omega)]
      rw [Nat.add_assoc, Nat.add_comm 1 i]

private def selectorTerm (s : String) (d : DtDecl) (i j : Nat) : Term :=
  .DtSel (native_string_lit s) d.toEo i j

private theorem resolveField (f : TypeNode) (d : DtDecl) (c : DtCons) :
    __eo_dtc_resolve (.cons f.toEo c.toEo) d.toEo =
      .cons (f.resolveIn d).toEo (__eo_dtc_resolve c.toEo d.toEo) := by
  cases f <;> rfl

private theorem firstSelectors (s : String) (d : DtDecl) (i : Nat) (c : DtCons) (cs : Datatype) (j : Nat) :
    __eo_datatype_cons_selectors_rec (native_string_lit s) d.toEo i
      (.sum (__eo_dtc_resolve c.toEo d.toEo) cs) 0 j =
      eoList ((List.range' j c.toList.length).map (selectorTerm s d i)) := by
  cases c with
  | unit => simp [DtCons.toEo, DtCons.toList, __eo_dtc_resolve, __eo_datatype_cons_selectors_rec, eoList]
  | cons f c =>
    rw [DtCons.toEo, resolveField, __eo_datatype_cons_selectors_rec.eq_2,
      firstSelectors s d i c cs (j+1)]
    rw [mk_apply (by simp) (eoList_ne _)]
    simp only [DtCons.toList, List.length_cons, List.range'_succ, List.map_cons, eoList, selectorTerm]
termination_by structural c

private theorem nthSelectors (s : String) (d : DtDecl) (i : Nat) (dt : Dt) (k : Nat) (c : DtCons)
    (h : dt.toList[k]? = some c) :
    __eo_datatype_cons_selectors_rec (native_string_lit s) d.toEo i (__eo_dt_resolve dt.toEo d.toEo) k 0 =
      eoList ((List.range' 0 c.toList.length).map (selectorTerm s d i)) := by
  cases dt with
  | null => simp [Dt.toList] at h
  | sum ct dt =>
    cases k with
    | zero =>
      have he : ct = c := Option.some.inj h
      subst ct
      rw [Dt.toEo, __eo_dt_resolve]
      exact firstSelectors s d i c _ 0
    | succ k =>
      rw [Dt.toEo, __eo_dt_resolve, __eo_datatype_cons_selectors_rec.eq_3]
      exact nthSelectors s d i dt k c h
termination_by structural dt

theorem selectors {s : String} {d : DtDecl} {dt : Dt} {i : Nat} {c : DtCons}
    (hd : d.lookup? s = some dt) (hc : dt.toList[i]? = some c) :
    __eo_dt_selectors (.DtCons (native_string_lit s) d.toEo i) = eoList ((List.range' 0 c.toList.length).map (selectorTerm s d i)) := by
  change __eo_datatype_cons_selectors_rec (native_string_lit s) d.toEo i (__eo_dd_resolve _ _) i 0 = _
  rw [__eo_dd_resolve, DtTester.lookup_eq, hd]
  exact nthSelectors s d i dt i c hc

private theorem mkInstRec (xs : List Term) {x t : Term} (hx : x ≠ .Stuck) (ht : t ≠ .Stuck) :
    __mk_dt_inst_rec (eoList xs) x t = (xs.map (fun sel => Term.Apply sel x)).foldl Term.Apply t := by
  induction xs generalizing t with
  | nil => exact __mk_dt_inst_rec.eq_3 _ _ hx ht
  | cons sel xs ih =>
    change __mk_dt_inst_rec (.Apply (.Apply .__eo_List_cons sel) (eoList xs)) x t = _
    rw [__mk_dt_inst_rec.eq_4 _ _ _ _ hx ht]
    exact ih (by simp)

private theorem inst_program (s : String) (d : DtDecl) (dt : Dt) (i : Nat) (x : Term) (c : DtCons)
    (hx : x ≠ .Stuck) (hd : d.lookup? s = some dt) (hi : dt.toList[i]? = some c) :
    __mk_dt_inst (.DatatypeType (native_string_lit s) d.toEo) (.DtCons (native_string_lit s) d.toEo i) x =
      ((List.range' 0 c.toList.length).map (fun j => Term.Apply (selectorTerm s d i j) x)).foldl
        Term.Apply (.DtCons (native_string_lit s) d.toEo i) := by
  let name := native_string_lit s
  have hlt : i < dt.toList.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hc : __eo_dt_constructors (.DatatypeType name d.toEo) = eoList (ctorTerms name d.toEo dt.toList 0) := by
    change __eo_datatype_constructors_rec name d.toEo (__eo_dd_lookup name d.toEo) 0 = _
    rw [lookup_eq, hd]
    exact constructor_list _ _ _ _
  rw [__mk_dt_inst] <;> (try solve | exact hx | simp)
  rw [show __dt_get_selectors (.DatatypeType name d.toEo) (.DtCons name d.toEo i) =
      __eo_dt_selectors (.DtCons name d.toEo i) from rfl, selectors hd hi,
    show __dt_get_constructors (.DatatypeType name d.toEo) = __eo_dt_constructors (.DatatypeType name d.toEo) from rfl,
    hc, __eo_list_find, list_ok, requires_true]
  rw [show __eo_list_find_rec (eoList (ctorTerms name d.toEo dt.toList 0)) (.DtCons name d.toEo i) (.Numeral 0) =
      .Numeral (i : Int) by simpa only [Nat.zero_add, Int.zero_add] using find_ctor name d.toEo dt.toList 0 i 0 hlt]
  rw [show __assoc_nil_nth .__eo_List_cons (eoList (ctorTerms name d.toEo dt.toList 0)) (.Numeral (i : Int)) =
      .DtCons name d.toEo i by simpa only [Nat.zero_add] using nth_ctor name d.toEo dt.toList 0 i hlt]
  rw [mkInstRec _ hx (by simp), List.map_map]
  rfl

private theorem type_of [LogosFacts] {s : String} {d : DtDecl} {t : Node}
    (h : varTy (.datatype s d) = some t.smtTypeF) :
    t.smtType ≠ .None ∧ __eo_typeof t.toEo = .DatatypeType (native_string_lit s) d.toEo := by
  let T : Term := .DatatypeType (native_string_lit s) d.toEo
  rw [smtTypeF_eq, varTy, TypeNode.sortTyping_eq] at h
  change (if __smtx_type_wf (__eo_to_smt_type T) = true then some (__eo_to_smt_type T) else none) =
    some t.smtType at h
  split at h
  · rename_i hwf
    have hty := Option.some.inj h
    have hn : t.smtType ≠ .None := by
      intro hnone
      have hnone_wf : __smtx_type_wf SmtType.None = false := by
        simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, native_and]
      rw [hty, hnone, hnone_wf] at hwf
      cases hwf
    exact ⟨hn, LogosFacts.eo_typeof_of_smt _ T hn hwf hty.symm⟩
  · cases h

private theorem lhs_toEo (s : String) (d : DtDecl) (i : Nat) (t : Node) :
    (lhs s d i t).toEo = .Apply (.UOp1 .is (.DtCons (native_string_lit s) d.toEo i)) t.toEo := by
  rw [lhs, Node.toEo_app]
  simp [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, ctor, Node.toEo, Const.toEo]

private theorem instCons_toEo (s : String) (d : DtDecl) (i : Nat) (t : Node)
    {dt : Dt} {c : DtCons} (hd : d.lookup? s = some dt) (hc : dt.toList[i]? = some c) :
    (instCons s d i t).toEo =
      ((List.range' 0 c.toList.length).map (fun j => Term.Apply (selectorTerm s d i j) t.toEo)).foldl
        Term.Apply (.DtCons (native_string_lit s) d.toEo i) := by
  simp [instCons, constructor?, hd, hc, Node.toEo_app, Op.eoShape, nodeEoShape, AppShape.toEo,
    Arity.accepts, ctor, Node.toEo, Const.toEo, List.range_eq_range', List.map_map, Function.comp_def, selectorTerm]

private theorem foldApplyNe (xs : List Term) (t : Term) (ht : t ≠ .Stuck) :
    xs.foldl Term.Apply t ≠ .Stuck := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x xs ih => exact ih _ (by simp)

theorem provesEq [LogosFacts] {inst : Bool} {s : String} {d : DtDecl} {i : Nat} {t n m : Node}
    (h : Ok inst s d i t n m) : ProvesEq (cmds inst n m) n m := by
  obtain ⟨rfl, rfl, hshape, htype, hl, hr⟩ := h
  have ht := (type_of (typedAs_sound htype)).2
  have hx : t.toEo ≠ .Stuck := by
    intro h
    rw [h] at ht
    cases ht
  have heq : termTy (eqFormula (lhs s d i t) (rhs inst s d i t)) = .Bool := by
    have hl := checkedBool_sound hl
    have hr := checkedBool_sound hr
    rw [termTy, typeof_eqFormula, hl, hr]
    rfl
  cases hd : d.lookup? s with
  | none => cases inst <;> simp [ShapeOk, constructor?, hd] at hshape
  | some dt =>
    have hlookup : __eo_dd_lookup (native_string_lit s) d.toEo = dt.toEo := by
      rw [lookup_eq, hd]
      rfl
    unfold cmds
    refine provesEq_one ?_ ?_ heq
    · cases inst <;> exact cmdTranslationOk_of_args ⟨by change termTy _ ≠ _; rw [heq]; simp, trivial⟩
    · cases inst with
      | false =>
        have hcount : dt.toList.length = 1 := by simpa [ShapeOk, hd, Dt.numConstructors] using hshape
        have hlen : __eo_list_len .__eo_List_cons
            (__dt_get_constructors (.DatatypeType (native_string_lit s) d.toEo)) = .Numeral 1 := by
          change __eo_list_len .__eo_List_cons (__eo_datatype_constructors_rec _ _ (__eo_dd_lookup _ _) 0) = _
          rw [hlookup]
          cases dt with
          | null => simp [Dt.toList] at hcount
          | sum c rest =>
            cases rest with
            | null => rfl
            | sum c' rest => simp [Dt.toList] at hcount
        change __eo_prog_dt_collapse_tester_singleton (eqFormula _ _) = _
        rw [eqFormula, lhs_toEo, show (rhs false s d i t).toEo = .Boolean true by
          simp [rhs, mkTrue, Node.toEo, Const.toEo]]
        change __eo_requires (__eo_list_len .__eo_List_cons (__dt_get_constructors (__eo_typeof t.toEo)))
          (.Numeral 1) _ = _
        rw [ht, hlen]
        rfl
      | true =>
        have hi : (dt.toList[i]?).isSome = true := by simpa [ShapeOk, constructor?, hd] using hshape
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
        have hInst : __mk_dt_inst (.DatatypeType (native_string_lit s) d.toEo)
            (.DtCons (native_string_lit s) d.toEo i) t.toEo = (instCons s d i t).toEo := by
          rw [inst_program s d dt i _ c hx hd hc, instCons_toEo s d i t hd hc]
        have hNe : (instCons s d i t).toEo ≠ .Stuck := by
          rw [instCons_toEo s d i t hd hc]
          exact foldApplyNe _ _ (by simp)
        change __eo_prog_dt_inst (eqFormula _ _) = _
        rw [eqFormula, lhs_toEo, show rhs true s d i t = eqNode t (instCons s d i t) from rfl,
          toEo_eq, eqFormula]
        rw [show __eo_prog_dt_inst (eoApp2 .eq (.Apply (.UOp1 .is (.DtCons (native_string_lit s) d.toEo i))
          t.toEo) (eoApp2 .eq t.toEo (instCons s d i t).toEo)) =
          __eo_requires (__mk_dt_inst_prem (.Apply (.UOp1 .is (.DtCons (native_string_lit s) d.toEo i)) t.toEo)
            t.toEo) (instCons s d i t).toEo _ by rfl]
        rw [__mk_dt_inst_prem] <;> try assumption
        rw [eo_eq hx hx, decide_eq_true rfl, requires_true, ht, hInst]
        simp [__eo_requires, native_ite, native_teq, native_not, hNe, eoApp2]

private theorem mkSplit_toEo (s : String) (d : DtDecl) (t : Node) (hx : t.toEo ≠ .Stuck)
    (cs : List DtCons) (i : Nat) :
    __mk_dt_split (eoList (ctorTerms (native_string_lit s) d.toEo cs i)) t.toEo =
      AciProof.chain .or (.Boolean false) ((List.range' i cs.length).map fun j => (lhs s d j t).toEo) := by
  induction cs generalizing i with
  | nil =>
    change __mk_dt_split Term.__eo_List_nil t.toEo = .Boolean false
    exact __mk_dt_split.eq_2 _ hx
  | cons c cs ih =>
    simp only [ctorTerms, List.length_cons, List.range'_succ, List.map_cons]
    change __mk_dt_split (.Apply (.Apply .__eo_List_cons (.DtCons _ _ _)) (eoList _)) t.toEo = _
    rw [__mk_dt_split.eq_3 _ _ _ hx, ih, lhs_toEo]
    rw [AciProof.mk_apply (by simp) (AciProof.chain_ne AciProof.isOp_or.list _)]
    rfl

theorem split_provesEq [LogosFacts] {s d t n m} (h : (StaticProc.dtSplit s d t).Ok n m) :
    ProvesEq ((StaticProc.dtSplit s d t).cmds n m) n m := by
  obtain ⟨rfl, rfl, h⟩ := h
  simp only [splitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcount, htype⟩, hbool⟩ := h
  obtain ⟨hn, ht⟩ := type_of (typedAs_sound htype)
  have hx := toEo_ne_stuck (by rwa [smtTypeF_eq] : t.smtTypeF ≠ .None)
  have hbool := checkedBool_sound hbool
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨hn, trivial⟩) ?_ hbool
  cases hd : d.lookup? s with
  | none => simp [hd] at hcount
  | some dt =>
    have hlen : 2 ≤ dt.toList.length := by simpa [hd, Dt.numConstructors] using hcount
    have hc : __dt_get_constructors (.DatatypeType (native_string_lit s) d.toEo) =
        eoList (ctorTerms (native_string_lit s) d.toEo dt.toList 0) := by
      change __eo_datatype_constructors_rec _ _ (__eo_dd_lookup _ _) 0 = _
      rw [lookup_eq, hd]
      exact constructor_list _ _ _ _
    let ts := (List.range' 0 dt.toList.length).map fun i => (lhs s d i t).toEo
    have hts : 2 ≤ ts.length := by simpa [ts] using hlen
    have hnodes : (splitTesters s d t).toList.map Node.toEo = ts := by
      simp [splitTesters, hd, Dt.numConstructors, List.range_eq_range', List.map_map, ts, Function.comp_def]
    have hsize : 2 ≤ (splitTesters s d t).size := by simpa [← hnodes] using hts
    show __eo_prog_dt_split t.toEo = _
    rw [__eo_prog_dt_split.eq_2 _ hx, ht, hc, mkSplit_toEo _ _ _ hx,
      AciProof.singleton_elim AciProof.isOp_or.list]
    rw [split, AciProof.toEo_chain_const rfl hsize, hnodes]
    have form_eq (rs : List Term) (hr : 2 ≤ rs.length) :
        AciProof.form .or (.Boolean false) rs = AciProof.chain .or (.Boolean false) rs := by
      cases rs with
      | nil => simp at hr
      | cons a as => cases as with
        | nil => simp at hr
        | cons b bs => rfl
    exact form_eq ts hts

end Telos.DtTester
