import TelosProofs.Core.Theory.Quantifiers.VarElimEq
import TelosProofs.Core.Theory.Datatypes.DtTester

/-! Logos accepts splitting a datatype binder into constructor cases. -/

open Eo Smtm SmtEval

namespace Telos.QuantRewrite

open Node AciProof QuantFreeVars QuantBinderProof

private def constructorType (result : Term) (fields : List TypeNode) : Term :=
  fields.foldr (fun t r => .DtcAppType t.toEo r) result

private theorem resolveField (f : TypeNode) (d : DtDecl) (c : DtCons) :
    __eo_dtc_resolve (.cons f.toEo c.toEo) d.toEo =
      .cons (f.resolveIn d).toEo (__eo_dtc_resolve c.toEo d.toEo) := by
  cases f <;> rfl

private theorem firstConstructorType (s : String) (d : DtDecl) (c : DtCons) (cs : Datatype) :
    __eo_typeof_dt_cons_rec (.DatatypeType (native_string_lit s) d.toEo)
      (.sum (__eo_dtc_resolve c.toEo d.toEo) cs) 0 =
      constructorType (.DatatypeType (native_string_lit s) d.toEo) (c.toList.map (TypeNode.resolveIn d)) := by
  cases c with
  | unit => simp [DtCons.toEo, DtCons.toList, __eo_dtc_resolve, __eo_typeof_dt_cons_rec, constructorType]
  | cons f c =>
    rw [DtCons.toEo, resolveField]
    rw [__eo_typeof_dt_cons_rec.eq_3 _ _ _ _ (by simp), firstConstructorType s d c cs]
    rfl
termination_by structural c

private theorem ctorTypeAt (s : String) (d : DtDecl) (dt : Dt) (i : Nat) (c : DtCons)
    (h : dt.toList[i]? = some c) :
    __eo_typeof_dt_cons_rec (.DatatypeType (native_string_lit s) d.toEo)
      (__eo_dt_resolve dt.toEo d.toEo) i =
      constructorType (.DatatypeType (native_string_lit s) d.toEo) (c.toList.map (TypeNode.resolveIn d)) := by
  cases dt with
  | null => simp [Dt.toList] at h
  | sum ct dt =>
    cases i with
    | zero =>
      have he : ct = c := Option.some.inj h
      subst ct
      exact firstConstructorType s d c _
    | succ i =>
      simpa only [Dt.toEo, __eo_dt_resolve, __eo_typeof_dt_cons_rec] using ctorTypeAt s d dt i c h
termination_by structural dt

private def applyHead : Term → Term
  | .Apply f _ => applyHead f
  | t => t

private theorem typeofCtorApply (f a : Term) {s : native_String} {d : DatatypeDecl} {i : Nat}
    (h : applyHead f = .DtCons s d i) :
    __eo_typeof (.Apply f a) = __eo_typeof_apply (__eo_typeof f) (__eo_typeof a) := by
  cases f
  case DtCons => rfl
  case Apply f _ =>
    cases f
    case DtCons => rfl
    case Apply f _ =>
      cases f
      case DtCons => rfl
      case Apply f _ =>
        cases f
        case DtCons => rfl
        case Apply => rfl
        all_goals cases h
      all_goals cases h
    all_goals cases h
  all_goals cases h

private theorem sortNeStuck (T : TypeNode) : T.toEo ≠ .Stuck := by
  cases T <;> simp [TypeNode.toEo]

private theorem typeofApplied (args : List Node) (fields : List TypeNode)
    (h : args.mapM boundSort = some fields) {f : Term}
    {s : native_String} {d : DatatypeDecl} {i : Nat}
    (hh : applyHead f = .DtCons s d i)
    (ht : __eo_typeof f = constructorType (.DatatypeType s d) fields) :
    __eo_typeof ((args.map Node.toEo).foldl Term.Apply f) = .DatatypeType s d := by
  induction args generalizing fields f with
  | nil =>
    simp [List.mapM_nil, pure] at h
    subst fields
    exact ht
  | cons a args ih =>
    cases a <;> simp only [List.mapM_cons, boundSort, bind, Option.bind] at h
    all_goals try contradiction
    rename_i n T
    cases hf : args.mapM boundSort with
    | none => simp [hf] at h
    | some ts =>
      have he : T :: ts = fields := by simpa [hf, bind, Option.bind, pure] using h
      subst fields
      change __eo_typeof ((args.map Node.toEo).foldl Term.Apply (.Apply f (Node.boundVar n T).toEo)) = _
      apply ih ts hf (f := .Apply f (Node.boundVar n T).toEo) hh
      rw [typeofCtorApply _ _ hh, ht, Node.toEo]
      change __eo_typeof_apply (.DtcAppType T.toEo _) T.toEo = _
      rw [__eo_typeof_apply.eq_3 _ _ _ (sortNeStuck T), requires_self (sortNeStuck T)]
      rfl

private theorem sortArgs {args : List Node} {fields : List TypeNode} (h : args.mapM boundSort = some fields) :
    ∀ v ∈ args, isBoundVar v = true := by
  induction args generalizing fields with
  | nil => simp
  | cons a args ih =>
    cases a <;> simp only [List.mapM_cons, boundSort, bind, Option.bind] at h
    all_goals try contradiction
    rename_i n T
    cases he : args.mapM boundSort with
    | none => simp [he] at h
    | some ts =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · exact ih he v hv

private theorem boundDatatypeType (name s : String) (d : DtDecl) :
    __eo_typeof (Node.boundVar name (.datatype s d)).toEo = .DatatypeType (native_string_lit s) d.toEo := by
  rw [Node.toEo, TypeNode.toEo]
  rfl

private abbrev ctor (s : String) (d : DtDecl) (i : Nat) : Term :=
  .DtCons (native_string_lit s) d.toEo i

private theorem splitConstructorEo (s : String) (d : DtDecl) (i : Nat) (args : List Node) :
    (splitConstructor (.datatype s d) i args).toEo = (args.map Node.toEo).foldl Term.Apply (ctor s d i) := by
  simp [splitConstructor, toEo_app, Op.eoShape, nodeEoShape, Arity.accepts, AppShape.toEo, Node.toEo, Const.toEo]

private theorem splitConstructorType {s : String} {d : DtDecl} {dt : Dt} {i : Nat} {c : DtCons} {args : List Node}
    (hd : d.lookup? s = some dt) (hc : dt.toList[i]? = some c)
    (ha : args.mapM boundSort = some (c.toList.map (TypeNode.resolveIn d))) :
    __eo_typeof ((args.map Node.toEo).foldl Term.Apply (ctor s d i)) = .DatatypeType (native_string_lit s) d.toEo := by
  apply typeofApplied _ _ ha rfl
  change __eo_typeof_dt_cons_rec (.DatatypeType (native_string_lit s) d.toEo)
    (__eo_dd_resolve (native_string_lit s) d.toEo) i = _
  rw [__eo_dd_resolve, DtTester.lookup_eq, hd]
  exact ctorTypeAt s d dt i c hc

private abbrev substOne (x r f : Term) : Term :=
  __substitute_simul_rec (.Boolean false) f (eoList [x]) (eoList [r]) .__eo_List_nil

private structure BranchData (x c F G : Term) (args : List Term) : Prop where
  xNe : x ≠ .Stuck
  cNe : c ≠ .Stuck
  fNe : F ≠ .Stuck
  gNe : G ≠ .Stuck
  fieldsNe : ∀ a ∈ args, a ≠ .Stuck
  fresh : ∀ a ∈ args, __contains_atomic_term_list_free_rec F (eoList [a]) .__eo_List_nil = .Boolean false
  typeOk : __eo_typeof (args.foldl Term.Apply c) = __eo_typeof x
  typeNe : __eo_typeof x ≠ .Stuck
  substOk : substOne x (args.foldl Term.Apply c) F = G

private theorem branchData {s : String} {d : DtDecl} {dt : Dt} {i : Nat} {c : DtCons} {args : List Node}
    {F G : Node} (name : String) (hd : d.lookup? s = some dt) (hc : dt.toList[i]? = some c)
    (ha : args.mapM boundSort = some (c.toList.map (TypeNode.resolveIn d)))
    (h : splitBranchBodyOk (.datatype s d) i (.boundVar name (.datatype s d)) F args G = true) :
    BranchData (Node.boundVar name (.datatype s d)).toEo (ctor s d i) F.toEo G.toEo (args.map Node.toEo) := by
  simp only [splitBranchBodyOk, Bool.and_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨hf, hc'⟩, hr⟩ := h
  have hx : isBoundVar (.boundVar name (.datatype s d)) = true := rfl
  have hvars := sortArgs ha
  refine ⟨boundNeStuck hx, by simp, QuantFreeVars.neStuck hf, QuantSubstitute.resultNeStuck hc' hr,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact boundNeStuck (hvars v hv)
  · intro a hm
    exact QuantFreeVars.sound hf (fun v hv => binderTargets hvars v ((List.mem_singleton.mp hv).symm ▸ hm)) []
  · rw [boundDatatypeType]
    exact splitConstructorType hd hc ha
  · rw [boundDatatypeType]
    simp
  · rw [← splitConstructorEo]
    exact QuantSubstitute.sound hx hc' hr

private theorem listFindMissing {y : Term} {ys : List Term} (hy : y ≠ .Stuck)
    (hs : ∀ v ∈ ys, v ≠ .Stuck) (hn : y ∉ ys) :
    __eo_list_find .__eo_List_cons (eoList ys) y = .Numeral (-1) := by
  rw [__eo_list_find, isList, requires_true, findMissing hy ys (fun v hv => ⟨hs v hv, fun he => hn (he.symm ▸ hv)⟩)]

private theorem BranchData.finish {x c F G : Term} (h : BranchData x c F G []) :
    __eo_requires (__eo_typeof c) (__eo_typeof x) (__eo_eq (substOne x c F) G) = .Boolean true := by
  have ht : __eo_typeof c = __eo_typeof x := h.typeOk
  have hs : substOne x c F = G := h.substOk
  rw [ht, requires_self h.typeNe, hs, eo_eq_self h.gNe]

private theorem pushFields {x c F G : Term} {args : List Term}
    (h : BranchData x c F G args) (hn : args.Nodup) :
    __is_quant_dt_split_conj x c .__eo_List_nil F (eoApp2 .forall (eoList args) G) = .Boolean true := by
  induction args generalizing c with
  | nil =>
    change __is_quant_dt_split_conj x c .__eo_List_nil F
      (.Apply (.Apply (.UOp .forall) .__eo_List_nil) G) = _
    rw [__is_quant_dt_split_conj.eq_7 _ _ _ _ _ h.xNe h.cNe (by simp) h.fNe (by simp) (by simp),
      __eo_l_1___is_quant_dt_split_conj.eq_6 _ _ _ _ h.xNe h.cNe h.fNe]
    exact h.finish
  | cons a args ih =>
    have hn' := List.nodup_cons.mp hn
    have ha := h.fieldsNe a (by simp)
    have ht := fun v hv => h.fieldsNe v (List.mem_cons_of_mem _ hv)
    change __is_quant_dt_split_conj x c .__eo_List_nil F
      (.Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons a) (eoList args))) G) = _
    rw [__is_quant_dt_split_conj.eq_7 _ _ _ _ _ h.xNe h.cNe (by simp) h.fNe (by simp) (by simp),
      __eo_l_1___is_quant_dt_split_conj.eq_5 _ _ _ _ _ _ h.xNe h.cNe h.fNe]
    change __eo_requires (__eo_list_find .__eo_List_cons (eoList args) a) (.Numeral (-1))
      (__eo_requires (__contains_atomic_term_list_free_rec F (eoList [a]) .__eo_List_nil) (.Boolean false)
        (__is_quant_dt_split_conj x (.Apply c a) .__eo_List_nil F (eoApp2 .forall (eoList args) G))) = _
    rw [listFindMissing ha ht hn'.1, requires_self (by simp), h.fresh a (by simp), requires_self (by simp)]
    exact ih ⟨h.xNe, by simp, h.fNe, h.gNe, ht, fun v hv => h.fresh v (List.mem_cons_of_mem _ hv),
      h.typeOk, h.typeNe, h.substOk⟩ hn'.2

private theorem stripBinders {x c F G : Term} (ys : List Term) {args : List Term}
    (h : BranchData x c F G args) (hy : ∀ y ∈ ys, y ≠ .Stuck) (hn : (ys ++ args).Nodup) :
    __is_quant_dt_split_conj x c (eoList ys) F (eoApp2 .forall (eoList (ys ++ args)) G) = .Boolean true := by
  induction ys with
  | nil => exact pushFields h hn
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp (show (y :: (ys ++ args)).Nodup from hn)
    have hne := hy y (by simp)
    have htail (v : Term) (hv : v ∈ ys) := hy v (List.mem_cons_of_mem _ hv)
    have hall : ∀ v ∈ ys ++ args, v ≠ .Stuck := fun v hv =>
      (List.mem_append.mp hv).elim (htail v) (h.fieldsNe v)
    change __is_quant_dt_split_conj x c (.Apply (.Apply .__eo_List_cons y) (eoList ys)) F
      (.Apply (.Apply (.UOp .forall) (.Apply (.Apply .__eo_List_cons y) (eoList (ys ++ args)))) G) = _
    rw [__is_quant_dt_split_conj.eq_6 _ _ _ _ _ _ _ _ h.xNe h.cNe h.fNe, eo_eq_self hne, eo_ite_true]
    change __eo_requires (__eo_list_find .__eo_List_cons (eoList (ys ++ args)) y) (.Numeral (-1))
      (__is_quant_dt_split_conj x c (eoList ys) F (eoApp2 .forall (eoList (ys ++ args)) G)) = _
    rw [listFindMissing hne hall hnd.1, requires_self (by simp)]
    exact ih htail hnd.2

private theorem branchRaw {x c F : Term} {g : Node} (h : BranchData x c F g.toEo [])
    (hg : hasBinaryHead .FORALL g = false) :
    __is_quant_dt_split_conj x c .__eo_List_nil F g.toEo = .Boolean true := by
  rw [__is_quant_dt_split_conj.eq_7 _ _ _ _ _ h.xNe h.cNe (by simp) h.fNe h.gNe (by simp),
    __eo_l_1___is_quant_dt_split_conj.eq_7 _ _ _ _ h.xNe h.cNe h.fNe h.gNe
      (fun y zs G => not_binderHead (Or.inl rfl) hg (.Apply (.Apply .__eo_List_cons y) zs) G)
      (fun G => not_binderHead (Or.inl rfl) hg .__eo_List_nil G)]
  exact h.finish

private theorem branchCorrect {s : String} {d : DtDecl} {dt : Dt} {i : Nat} {c : DtCons} {ys : List Node}
    {F G : Node} (name : String) (hd : d.lookup? s = some dt) (hc : dt.toList[i]? = some c)
    (hy : ∀ y ∈ ys, isBoundVar y = true)
    (h : splitBranchOk (.datatype s d) i (.boundVar name (.datatype s d)) F ys
      (c.toList.map (TypeNode.resolveIn d)) G = true) :
    __is_quant_dt_split_conj (Node.boundVar name (.datatype s d)).toEo (ctor s d i)
        (eoList (ys.map Node.toEo)) F.toEo G.toEo = .Boolean true ∧ F.toEo ≠ .Stuck ∧ G.toEo ≠ .Stuck := by
  unfold splitBranchOk at h
  split at h
  next he =>
    obtain ⟨hy', hf⟩ := Bool.and_eq_true_iff.mp he
    obtain rfl := List.isEmpty_iff.mp hy'
    have ha : ([] : List Node).mapM boundSort = some (c.toList.map (TypeNode.resolveIn d)) := by
      rw [List.isEmpty_iff.mp hf]
      rfl
    obtain ⟨hg, hb⟩ := Bool.and_eq_true_iff.mp h
    have ok := branchData name hd hc ha hb
    exact ⟨branchRaw ok (by simpa using hg), ok.fNe, ok.gNe⟩
  next =>
    split at h
    next vs b rest =>
      dsimp only at h
      simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hl, hp⟩, ha⟩, hn⟩, hb⟩ := h
      let args := vs.toList.drop ys.length
      have hvs : ys ++ args = vs.toList := by
        rw [← hp]
        exact List.take_append_drop ys.length vs.toList
      have hvars : ∀ v ∈ vs.toList, isBoundVar v = true := by
        rw [← hvs]
        exact fun v hv => (List.mem_append.mp hv).elim (hy v) (sortArgs ha v)
      have hdistinct := nodupBinderTerms hvars (distinctBinders_sound hn).1
      rw [← hvs, List.map_append] at hdistinct
      have ok := branchData name hd hc ha hb
      have hys : ∀ v ∈ ys.map Node.toEo, v ≠ .Stuck := by
        intro v hv
        obtain ⟨y, hm, rfl⟩ := List.mem_map.mp hv
        exact boundNeStuck (hy y hm)
      rw [binderEo (Or.inl rfl) _ _ _ (of_decide_eq_true hl), ← hvs, List.map_append]
      exact ⟨stripBinders _ ok hys hdistinct, ok.fNe, by simp [binderOp, eoApp2]⟩
    next => cases h

private theorem splitChain {s : String} {d : DtDecl} {dt : Dt} {ys : List Node} {F : Node}
    (name : String) (hd : d.lookup? s = some dt) (hy : ∀ y ∈ ys, isBoundVar y = true)
    (hn : F.toEo ≠ .Stuck) (i : Nat) (cs : List DtCons) (gs : List Node)
    (hc : ∀ j c, cs[j]? = some c → dt.toList[i + j]? = some c)
    (h : splitBranchesOk s d (.boundVar name (.datatype s d)) F ys i cs gs = true) :
    __is_quant_dt_split (Node.boundVar name (.datatype s d)).toEo
      (eoList (DtTester.ctorTerms (native_string_lit s) d.toEo cs i))
      (eoList (ys.map Node.toEo)) F.toEo (eoRightAssocNil .and (.Boolean true) (gs.map Node.toEo)) =
        .Boolean true := by
  induction cs generalizing i gs with
  | nil =>
    cases gs with
    | nil => exact __is_quant_dt_split.eq_6 _ _ _ (by simp [Node.toEo]) (eoList_ne _) hn
    | cons g gs => cases h
  | cons c cs ih =>
    cases gs with
    | nil => cases h
    | cons g gs =>
      obtain ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp h
      have hj : dt.toList[i]? = some c := by simpa using hc 0 c rfl
      have hc' : ∀ j c, cs[j]? = some c → dt.toList[i + 1 + j]? = some c := by
        intro j c he
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact hc (j + 1) c he
      change __is_quant_dt_split _ (.Apply (.Apply .__eo_List_cons (ctor s d i))
        (eoList (DtTester.ctorTerms (native_string_lit s) d.toEo cs (i+1)))) (eoList (ys.map Node.toEo)) _
        (.Apply (.Apply (.UOp .and) g.toEo) (eoRightAssocNil .and (.Boolean true) (gs.map Node.toEo))) = _
      rw [__is_quant_dt_split.eq_5 _ _ _ _ _ _ _ (by simp [Node.toEo]) (eoList_ne _) hn,
        (branchCorrect name hd hj hy hg).1, requires_true]
      exact ih (i+1) gs hc' hs

private theorem constructorsEo {s name : String} {d : DtDecl} {dt : Dt} (hd : d.lookup? s = some dt) :
    __dt_get_constructors (__eo_typeof (Node.boundVar name (.datatype s d)).toEo) =
      eoList (DtTester.ctorTerms (native_string_lit s) d.toEo dt.toList 0) := by
  rw [boundDatatypeType]
  rw [__dt_get_constructors.eq_5 _ (by simp) (by simp) (by simp) (by simp)]
  change __eo_datatype_constructors_rec _ _ (__eo_dd_lookup (native_string_lit s) d.toEo) 0 = _
  rw [DtTester.lookup_eq, hd]
  exact DtTester.constructor_list _ _ _ _

theorem dtSplit_step {n m : Node} (h : dtSplitOk n m = true) :
    __eo_prog_quant_dt_split (eqFormula n m) = eqFormula n m := by
  unfold dtSplitOk at h
  split at h
  next name s d ys F rest =>
    simp only [Bool.and_eq_true_iff] at h
    obtain ⟨⟨hlen, hys⟩, h⟩ := h
    let x := Node.boundVar name (.datatype s d)
    have hy := List.all_eq_true.mp hys
    have he : __is_quant_dt_split x.toEo (__dt_get_constructors (__eo_typeof x.toEo))
        (eoList (ys.map Node.toEo)) F.toEo m.toEo = .Boolean true := by
      split at h
      next dt hd =>
        rw [constructorsEo hd]
        split at h
        next c hc =>
          obtain ⟨hn, hb⟩ := Bool.and_eq_true_iff.mp h
          have hix : dt.toList[0]? = some c := by rw [hc]; rfl
          obtain ⟨hr, hf, hg⟩ := branchCorrect name hd hix hy hb
          rw [hc]
          change __is_quant_dt_split x.toEo (.Apply (.Apply .__eo_List_cons (ctor s d 0)) .__eo_List_nil) _ _ _ = _
          rw [__is_quant_dt_split.eq_7 _ _ _ _ _ _ (boundNeStuck (by rfl)) (eoList_ne _) hf hg
            (not_andHead (by simpa using hn)), requires_self (by simp), hr]
        next c c' cs hc =>
          split at h
          next b b' bs =>
            obtain ⟨hb, _⟩ := Bool.and_eq_true_iff.mp h
            have hi : dt.toList[0]? = some c := by rw [hc]; rfl
            have hf := (branchCorrect name hd hi hy hb).2.1
            change __is_quant_dt_split _ _ _ _ (mkNode .AND (b :: b' :: bs).toArray).toEo = _
            have hw : (mkNode .AND (b :: b' :: bs).toArray).toEo =
                eoRightAssocNil .and (.Boolean true) ((b :: b' :: bs).map Node.toEo) := by
              simp [mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval]
            rw [hw, hc]
            exact splitChain name hd hy hf 0 _ _ (by intro j ct hj; simpa [hc] using hj) h
          next => cases h
        next => cases h
      next => cases h
    rw [eqFormula, binderEo (Or.inl rfl) _ _ _ (of_decide_eq_true hlen)]
    change __eo_prog_quant_dt_split
      (eoApp2 .eq (eoApp2 .forall (eoList (x.toEo :: ys.map Node.toEo)) F.toEo) m.toEo) = _
    rw [eoApp2, eoApp2, eoList, __eo_prog_quant_dt_split.eq_1, he, requires_true]
    rfl
  next => cases h

end Telos.QuantRewrite
