import Telos.Core.Theory.Datatypes.Rewrite
import TelosProofs.Core.Theory.Datatypes.DtTester
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! Translations of constructor applications, tuples and their selectors. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

theorem typedAs_wellTyped {t : Node} {T : TypeNode} (h : typedAs t T = true) : t.WellTyped := by
  have hw := (varTy_sound (beq_iff_eq.mp h)).2
  change t.smtType ≠ .None
  rw [← smtTypeF_eq]
  intro hn
  rw [hn] at hw
  simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, native_and] at hw

theorem typeOf [LogosFacts] {n : Node} {T : TypeNode} (h : varTy T = some n.smtTypeF) :
    __eo_typeof n.toEo = T.toEo := by
  obtain ⟨ht, hw⟩ := varTy_sound h
  have hn : n.smtTypeF ≠ .None := by
    intro he
    rw [he] at hw
    simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, native_and] at hw
  rw [smtTypeF_eq] at ht hn hw
  exact LogosFacts.eo_typeof_of_smt _ _ hn (by rwa [ht]) ht.symm

def ctorTerm (s : String) (d : DtDecl) (i : Nat) : Term :=
  .DtCons (native_string_lit s) d.toEo i

def selTerm (s : String) (d : DtDecl) (i j : Nat) : Term :=
  .DtSel (native_string_lit s) d.toEo i j

theorem consEo (s : String) (d : DtDecl) (i : Nat) (cs : Array Node) :
    (Node.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype s d) i))) cs).toEo =
      (cs.toList.map Node.toEo).foldl Term.Apply (ctorTerm s d i) := by
  simp [toEo_app, Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo, ctorTerm]

theorem tupleEo (a r : Node) : (mkNode .TUPLE #[a, r]).toEo = eoApp2 .tuple a.toEo r.toEo := by
  simp [mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, eoApp2]

theorem unitEo : (mkNode .TUPLE_UNIT #[]).toEo = .UOp .tuple_unit := by
  simp [mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]

theorem tupleElems_spec {t : Node} {xs : List Node} (h : tupleElems? t = some xs) :
    t = mkTupleNode xs := by
  fun_induction tupleElems? t generalizing xs
  · cases h
    rfl
  · rename_i a r ih
    cases hr : tupleElems? r with
    | none => rw [hr] at h; cases h
    | some ys =>
      rw [hr] at h
      obtain rfl : a :: ys = xs := Option.some.inj h
      rw [ih hr]
      rfl
  · cases h

theorem resolveField (f : TypeNode) (d : DtDecl) (c : DtCons) :
    __eo_dtc_resolve (.cons f.toEo c.toEo) d.toEo =
      .cons (f.resolveIn d).toEo (__eo_dtc_resolve c.toEo d.toEo) := by
  cases f <;> rfl

private theorem firstSelectors (s : String) (d : DtDecl) (i : Nat) (c : DtCons) (cs : Datatype) (j : Nat) :
    __eo_datatype_cons_selectors_rec (native_string_lit s) d.toEo i
      (.sum (__eo_dtc_resolve c.toEo d.toEo) cs) 0 j =
      eoList ((List.range' j c.toList.length).map (selTerm s d i)) := by
  cases c with
  | unit => simp [DtCons.toEo, DtCons.toList, __eo_dtc_resolve, __eo_datatype_cons_selectors_rec, eoList]
  | cons f c =>
    rw [DtCons.toEo, resolveField, __eo_datatype_cons_selectors_rec.eq_2,
      firstSelectors s d i c cs (j+1)]
    rw [mk_apply (by simp) (eoList_ne _)]
    simp only [DtCons.toList, List.length_cons, List.range'_succ, List.map_cons, eoList, selTerm]
termination_by structural c

private theorem nthSelectors (s : String) (d : DtDecl) (i : Nat) (dt : Dt) (k : Nat) (c : DtCons)
    (h : dt.toList[k]? = some c) :
    __eo_datatype_cons_selectors_rec (native_string_lit s) d.toEo i (__eo_dt_resolve dt.toEo d.toEo) k 0 =
      eoList ((List.range' 0 c.toList.length).map (selTerm s d i)) := by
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
    __eo_dt_selectors (ctorTerm s d i) = eoList ((List.range' 0 c.toList.length).map (selTerm s d i)) := by
  change __eo_datatype_cons_selectors_rec (native_string_lit s) d.toEo i (__eo_dd_resolve _ _) i 0 = _
  rw [__eo_dd_resolve, DtTester.lookup_eq, hd]
  exact nthSelectors s d i dt i c hc

theorem constructorExists {s : String} {d : DtDecl} {i : Nat}
    (h : ((TypeNode.datatype s d).dtFields? i).isSome = true) :
    ∃ dt c, d.lookup? s = some dt ∧ dt.toList[i]? = some c := by
  unfold TypeNode.dtFields? TypeNode.dtConstructors? at h
  cases hd : d.lookup? s with
  | none => simp [hd, bind, Option.bind] at h
  | some dt =>
    cases hc : dt.toList[i]? with
    | none => simp [hd, hc, bind, Option.bind] at h
    | some c => exact ⟨dt, c, rfl, hc⟩

def ctorOk (f : Term) : Term :=
  __eo_ite (__eo_is_eq f (.UOp .tuple)) (.Boolean true)
    (__eo_ite (__eo_is_eq f (.UOp .tuple_unit)) (.Boolean true) (__eo_is_ok (__eo_dt_selectors f)))

theorem ctorTermOk {s : String} {d : DtDecl} {i : Nat}
    (h : ((TypeNode.datatype s d).dtFields? i).isSome = true) :
    ctorOk (ctorTerm s d i) = .Boolean true := by
  obtain ⟨dt, c, hd, hc⟩ := constructorExists h
  rw [ctorOk, selectors hd hc]
  simp [ctorTerm, __eo_is_eq, native_and, native_teq, native_not, eo_ite_false, __eo_is_ok, eoList_ne]

@[simp] theorem tupleCtorOk : ctorOk (.UOp .tuple) = .Boolean true := by decide
@[simp] theorem unitCtorOk : ctorOk (.UOp .tuple_unit) = .Boolean true := by decide

def appHead : Term → Term
  | .Apply f _ => appHead f
  | t => t

theorem spineNeStuck {f : Term} (hf : f ≠ .Stuck) (xs : List Term) :
    xs.foldl Term.Apply f ≠ .Stuck := by
  induction xs generalizing f with
  | nil => exact hf
  | cons a xs ih => exact ih (by simp)

theorem consApp_spec {t : Node} {T : TypeNode} {i : Nat} {cs : Array Node} (h : consApp? t = some (T, i, cs)) :
    t = .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons T i))) cs := by
  unfold consApp? at h
  split at h <;> cases h
  rfl

theorem fieldsSpec {s : String} {d : DtDecl} {i : Nat} {fs : List TypeNode}
    (h : (TypeNode.datatype s d).dtFields? i = some fs) :
    ∃ dt c, d.lookup? s = some dt ∧ dt.toList[i]? = some c ∧ c.toList.map (TypeNode.resolveIn d) = fs := by
  obtain ⟨dt, c, hd, hc⟩ := constructorExists (s := s) (d := d) (i := i) (by simp [h])
  refine ⟨dt, c, hd, hc, ?_⟩
  simpa [TypeNode.dtFields?, TypeNode.dtConstructors?, hd, hc] using h

theorem tupleFieldsSpec {T : TypeNode} {fs : List TypeNode} (h : T.tupleFields? = some fs) :
    T = TypeNode.mkTuple fs := by
  fun_induction TypeNode.tupleFields? T generalizing fs
  · cases h
    rfl
  · rename_i head tail ih
    cases hf : tail.tupleFields? with
    | none => rw [hf] at h; cases h
    | some rest =>
      rw [hf] at h
      obtain rfl : head :: rest = fs := Option.some.inj h
      rw [ih hf]
      rfl
  · cases h

theorem tupleSort_spec {t : Node} {T : TypeNode} {fs : List TypeNode}
    (h : tupleSort? t = some (T, fs)) : typedAs t T = true ∧ T = TypeNode.mkTuple fs := by
  unfold tupleSort? at h
  cases ht : t.typeHint with
  | none => simp [ht, bind, Option.bind] at h
  | some U =>
    cases hf : U.tupleFields? with
    | none => simp [ht, hf, bind, Option.bind] at h
    | some gs =>
      simp only [ht, hf, bind, Option.bind] at h
      split at h
      next he =>
        cases h
        exact ⟨he, tupleFieldsSpec hf⟩
      next => cases h

theorem sortNotStuck (T : TypeNode) : T.toEo ≠ .Stuck := by cases T <;> simp [TypeNode.toEo]

theorem listFindAt {vs : List Term} {x : Term} {i : Nat} (hn : vs.Nodup)
    (h : vs[i]? = some x) (hs : ∀ v ∈ vs, v ≠ .Stuck) :
    __eo_list_find .__eo_List_cons (eoList vs) x = .Numeral (i : Int) := by
  rw [__eo_list_find, isList, requires_true]
  have go (vs : List Term) (i : Nat) (k : Int) (hn : vs.Nodup) (h : vs[i]? = some x)
      (hs : ∀ v ∈ vs, v ≠ .Stuck) :
      __eo_list_find_rec (eoList vs) x (.Numeral k) = .Numeral (k + i) := by
    induction vs generalizing i k with
    | nil => simp at h
    | cons v vs ih =>
      have hx := hs x (List.mem_of_getElem? h)
      have hv := hs v (by simp)
      rw [eoList, __eo_list_find_rec.eq_4 _ _ _ _ _ hx (by simp), eo_eq hv hx]
      cases i with
      | zero =>
        have he : v = x := Option.some.inj h
        rw [decide_eq_true he.symm, eo_ite_true]
        simp
      | succ i =>
        have ht := List.nodup_cons.mp hn
        have he : v ≠ x := fun he => ht.1 (he ▸ List.mem_of_getElem? h)
        rw [decide_eq_false (Ne.symm he), eo_ite_false]
        change __eo_list_find_rec (eoList vs) x (.Numeral (k + 1)) = _
        rw [ih _ _ ht.2 h (fun y hy => hs y (List.mem_cons_of_mem _ hy))]
        rw [show (k + 1 + (i : Int)) = k + (↑(i + 1) : Int) by omega]
  simpa using go vs i 0 hn h hs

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

theorem selectorsFold (T f : Term) (hT : T ≠ .Stuck) (hf : f ≠ .Stuck) (args : List Term) :
    __dt_get_selectors_of_app T (args.foldl Term.Apply f) = __dt_get_selectors_of_app T f := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih =>
    rw [List.foldl_cons, ih _ (by simp)]
    exact __dt_get_selectors_of_app.eq_3 _ _ _ hT

theorem argsFold (f : Term) (args seen : List Term) (hf : f ≠ .Stuck)
    (h : ∀ tail, __get_arg_list_rec f (eoList tail) = eoList (seen ++ tail)) :
    ∀ tail, __get_arg_list_rec (args.foldl Term.Apply f) (eoList tail) = eoList ((seen ++ args) ++ tail) := by
  induction args generalizing f seen with
  | nil => simpa using h
  | cons a args ih =>
    intro tail
    rw [List.foldl_cons]
    have ha : ∀ tail, __get_arg_list_rec (.Apply f a) (eoList tail) = eoList ((seen ++ [a]) ++ tail) := by
      intro tail
      rw [__get_arg_list_rec.eq_3 _ _ _ (eoList_ne _), List.append_assoc]
      exact h (a :: tail)
    rw [ih _ (seen ++ [a]) (by simp) ha, List.append_assoc]
    simp

theorem ctorArgs (s : String) (d : DtDecl) (i : Nat) (cs : List Term) :
    __dt_arg_list (cs.foldl Term.Apply (ctorTerm s d i)) = eoList cs := by
  have hh : ∀ {f} (xs : List Term), appHead (xs.foldl Term.Apply f) = appHead f := by
    intro f xs
    induction xs generalizing f with
    | nil => rfl
    | cons a xs ih => exact ih (f := .Apply f a)
  rw [__dt_arg_list.eq_3 _ (spineNeStuck (by simp [ctorTerm]) cs)
    (fun a r he => by have hp := congrArg appHead he; simp [hh, appHead, ctorTerm] at hp)]
  change __get_arg_list_rec _ (eoList []) = _
  simpa using argsFold _ cs [] (by simp [ctorTerm])
    (fun tail => __get_arg_list_rec.eq_4 _ _ (by simp [ctorTerm]) (by simp [ctorTerm]) (eoList_ne _)) []

theorem tupleArgs (cs : List Node) :
    __dt_arg_list (mkTupleNode cs).toEo = eoList (cs.map Node.toEo) := by
  have go (cs : List Node) : __tuple_arg_list (mkTupleNode cs).toEo = eoList (cs.map Node.toEo) := by
    induction cs with
    | nil =>
      change __tuple_arg_list (mkNode .TUPLE_UNIT #[]).toEo = _
      rw [unitEo]
      rfl
    | cons a cs ih =>
      change __tuple_arg_list (mkNode .TUPLE #[a, mkTupleNode cs]).toEo = _
      rw [tupleEo, eoApp2, __tuple_arg_list.eq_1, ih, mk_apply (by simp) (eoList_ne _)]
      rfl
  cases cs with
  | nil =>
    change __dt_arg_list (mkNode .TUPLE_UNIT #[]).toEo = _
    rw [unitEo]
    rfl
  | cons a cs =>
    rw [← go]
    change __dt_arg_list (mkNode .TUPLE #[a, mkTupleNode cs]).toEo =
      __tuple_arg_list (mkNode .TUPLE #[a, mkTupleNode cs]).toEo
    rw [tupleEo, eoApp2, __dt_arg_list.eq_2]

end Telos.DtRewrite
