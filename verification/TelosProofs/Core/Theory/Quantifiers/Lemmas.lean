import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Datatypes.Shape
import TelosProofs.Core.Theory.Quantifiers.Rewrite

/-! Native certificates for the scoped quantifier rules. -/

open Eo Smtm SmtEval

namespace Telos.QuantLemma

open Node QuantFreeVars QuantBinderProof ScopedLemma AciProof

private theorem instTypes_sound [LogosFacts] {vs ts : List Node} (h : instTypes vs ts = true) :
    vs.length = ts.length ∧ (∀ v ∈ vs, isBoundVar v = true) ∧
    EoListAllHaveSmtTranslation (eoList (ts.map Node.toEo)) ∧
    __is_instantiation (eoList (vs.map Node.toEo)) (eoList (ts.map Node.toEo)) = .Boolean true := by
  cases vs with
  | nil => cases ts <;> simp_all [instTypes, eoList, EoListAllHaveSmtTranslation, __is_instantiation]
  | cons v vs =>
    cases ts with
    | nil => cases v <;> simp [instTypes] at h
    | cons t ts =>
      cases v <;> simp only [instTypes, Bool.and_eq_true_iff] at h
      all_goals try contradiction
      rename_i x T
      obtain ⟨ht, hvs⟩ := h
      obtain ⟨hl, hv, htrans, hi⟩ := instTypes_sound hvs
      refine ⟨by simp [hl], ?_, ?_, ?_⟩
      · intro v hm
        rcases List.mem_cons.mp hm with rfl | hm
        · rfl
        · exact hv v hm
      · refine ⟨?_, htrans⟩
        exact typedAs_wellTyped ht
      · rw [List.map_cons, List.map_cons, eoList, eoList, Node.toEo, __is_instantiation,
          DtRewrite.typeOf (typedAs_sound ht), requires_self (DtRewrite.sortNotStuck T), hi]
termination_by vs.length

private theorem substRun {vs ts : List Node} {body F : Node} {rename : Bool}
    (hl : vs.length = ts.length) (hv : ∀ v ∈ vs, isBoundVar v = true)
    (hc : ∀ t ∈ ts, check {} t = true)
    (hrun : QuantSubstitute.runMany (bindings vs ts) body rename = some F) :
    __substitute_simul_rec (.Boolean rename) body.toEo (eoList (vs.map Node.toEo))
      (eoList (ts.map Node.toEo)) .__eo_List_nil = F.toEo := by
  have hvs : (vs.zip ts).map Prod.fst = vs := List.map_fst_zip hl.le
  have hts : (vs.zip ts).map Prod.snd = ts := List.map_snd_zip hl.ge
  have hv' : vs.map (QuantSubstitute.varTerm ∘ binderKey) = vs.map Node.toEo :=
    List.map_congr_left (fun v hm => (boundTerm (hv v hm)).symm)
  have hkeys : (bindings vs ts).map (fun p => QuantSubstitute.varTerm p.1) = vs.map Node.toEo := by
    have he := congrArg (List.map (QuantSubstitute.varTerm ∘ binderKey)) hvs
    simp only [List.map_map, Function.comp_def] at he
    rw [← hv']
    simpa only [bindings, List.map_map, Function.comp_def] using he
  have hterms : (bindings vs ts).map Prod.snd = ts := by
    simpa only [bindings, List.map_map, Function.comp_def] using hts
  have he := QuantSubstitute.soundMany (by rw [hterms]; exact hc) hrun
  have hterms' := congrArg (List.map Node.toEo) hterms
  simp only [List.map_map, Function.comp_def] at hterms'
  rw [hkeys, hterms'] at he
  exact he

private theorem subst {vs ts : List Node} {body F : Node}
    (hl : vs.length = ts.length) (hv : ∀ v ∈ vs, isBoundVar v = true)
    (hc : ∀ t ∈ ts, check {} t = true)
    (hs : substOk vs ts body F = true) :
    __substitute_simul_rec (.Boolean false) body.toEo (eoList (vs.map Node.toEo))
      (eoList (ts.map Node.toEo)) .__eo_List_nil = F.toEo := by
  rw [substOk, Option.any_eq_true] at hs
  obtain ⟨result, hrun, hmatch⟩ := hs
  rw [QuantRewrite.sameModuloPatterns_sound hmatch]
  exact substRun hl hv hc hrun

private theorem setof_same {xs : List Term} (h : xs.Nodup) : setofL xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp h
    rw [setofL, ih hs, List.filter_eq_self.mpr]
    intro t ht
    exact decide_eq_true (fun e => hx (e ▸ ht))

private theorem validVars_sound [LogosFacts] {vs : List Node} (h : validVars vs = true) :
    (∀ v ∈ vs, isBoundVar v = true) ∧
    __eo_translatable_list (eoList (vs.map Node.toEo)) = true ∧
    __eo_and (__is_var_list (eoList (vs.map Node.toEo)))
      (__eo_eq (__eo_list_setof .__eo_List_cons (eoList (vs.map Node.toEo)))
        (eoList (vs.map Node.toEo))) = .Boolean true := by
  simp only [validVars, Bool.and_eq_true_iff, List.all_eq_true] at h
  obtain ⟨ha, hd⟩ := h
  have hv := fun v hm => (ha v hm).1
  have hn := QuantRewrite.nodupBinderTerms hv (QuantRewrite.distinctBinders_sound hd).1
  have hb : ∀ t ∈ vs.map Node.toEo, t ≠ .Stuck := by
    intro t hm
    obtain ⟨v, hmem, rfl⟩ := List.mem_map.mp hm
    exact boundNeStuck (hv v hmem)
  refine ⟨hv, ?_⟩
  rw [eo_translatable_list_eq_true, setofBinders _ hb, setof_same hn, eo_eq_self (eoList_ne _)]
  clear hb hn hv hd
  induction vs with
  | nil => exact ⟨trivial, rfl⟩
  | cons v vs ih =>
    obtain ⟨hv, ht⟩ := ha v (by simp)
    obtain ⟨hs, hi⟩ := ih (fun t hm => ha t (List.mem_cons_of_mem _ hm))
    refine ⟨⟨?_, hs⟩, ?_⟩
    · exact checkedType_wellTyped ht
    · rw [List.map_cons, eoList, __is_var_list, boundTerm hv]
      exact hi

private theorem isRenaming {vs ts : List Node} (hv : ∀ v ∈ vs, isBoundVar v = true)
    (ht : ∀ t ∈ ts, isBoundVar t = true)
    (hs : vs.map QuantRewrite.boundSort = ts.map QuantRewrite.boundSort) :
    __is_renaming_rec (eoList (vs.map Node.toEo)) (eoList (ts.map Node.toEo)) = .Boolean true := by
  induction vs generalizing ts with
  | nil => cases ts <;> first | rfl | simp at hs
  | cons v vs ih =>
    cases ts with
    | nil => simp at hs
    | cons t ts =>
      obtain ⟨he, hs⟩ := List.cons.inj hs
      have hi := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
        (fun x hx => ht x (List.mem_cons_of_mem _ hx)) hs
      have vh := hv v (by simp)
      have th := ht t (by simp)
      cases v <;> simp only [isBoundVar] at vh <;> try contradiction
      cases t <;> simp only [isBoundVar] at th <;> try contradiction
      rename_i x T y U
      obtain rfl := Option.some.inj he
      rw [List.map_cons, List.map_cons, eoList, eoList, Node.toEo, Node.toEo, __is_renaming_rec,
        eo_eq_self (DtRewrite.sortNotStuck T), AciProof.requires_true, hi]

theorem alpha_provesEq [LogosFacts] {vs ts : List Node} {n m : Node}
    (h : (StaticProc.quantAlpha vs ts).Ok n m) :
    ProvesEq ((StaticProc.quantAlpha vs ts).cmds n m) n m := by
  obtain ⟨hr, ht⟩ := h
  have ht := Node.checked_bool ht
  unfold alpha? at hr
  split at hr
  next hg =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at hg
    obtain ⟨⟨⟨hvs, hts⟩, hs⟩, hc⟩ := hg
    obtain ⟨hv, hvt, hdv⟩ := validVars_sound hvs
    obtain ⟨hw, hwt, hdw⟩ := validVars_sound hts
    have hl : vs.length = ts.length := by simpa using congrArg List.length hs
    have htcheck : ∀ t ∈ ts, check {} t = true := by
      intro t hm
      have h := hw t hm
      cases t <;> simp only [isBoundVar] at h <;> try contradiction
      rw [check, scan]
      simp [children, Scope.accepts]
    have hty : HasBoolType (eqFormula n m) := by
      rw [← Template.toEo_eq]
      exact (smtTypeF_eq _).symm.trans ht
    have heq := hty
    unfold HasBoolType at heq
    rw [typeof_eqFormula] at heq
    obtain ⟨hn, he⟩ := typeof_eq_inv heq
    have hne : n.toEo ≠ .Stuck := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact hn)
    have hm : m.toEo ≠ .Stuck := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact he ▸ hn)
    refine Template.provesEq_one ?_ ?_ hty
    · change native_and (__eo_translatable_term n.toEo)
        (native_and (__eo_translatable_list _) (__eo_translatable_list _)) = true
      rw [(eo_translatable_term_eq_true _).mpr hn, hvt, hwt]
      rfl
    · have both : Targets (QuantRewrite.binderSet (vs ++ ts)) (vs.map Node.toEo ++ ts.map Node.toEo) := by
        rw [← List.map_append]
        exact binderTargets (by simp only [List.forall_mem_append]; exact ⟨hv, hw⟩)
      have noOld := noFree_sound hc (vs := vs.map Node.toEo)
        (fun v h => both v (List.mem_append_left _ h))
      have noNew := noFree_sound hc (vs := ts.map Node.toEo)
        (fun v h => both v (List.mem_append_right _ h))
      change __eo_prog_alpha_equiv _ _ _ = _
      rw [__eo_prog_alpha_equiv.eq_4 _ _ _ hne (eoList_ne _) (eoList_ne _), hdv, hdw,
        isRenaming hv hw hs, and_true', and_true',
        AciProof.requires_true, noOld,
        requires_self (by simp), noNew, requires_self (by simp),
        substRun hl hv htcheck hr, mk_apply (by simp) hm]
      rfl
  next => cases hr

private theorem skolemAt_toEo (q : Node) (i : Nat) :
    (skolemAt q i).toEo = .UOp2 ._at_quantifiers_skolemize q.toEo (.Numeral i) := by
  rw [skolemAt, skolem_toEo]
  simp [SkolemId.toEo, Node.toEo, Const.toEo]

private theorem mkSkolems (q : Node) (hq : q.toEo ≠ .Stuck) (xs : List Term) (i : Nat) :
    __mk_skolems (eoList xs) q.toEo (.Numeral i) =
      eoList ((skolems q i xs.length).map Node.toEo) := by
  induction xs generalizing i with
  | nil => exact __mk_skolems.eq_4 _ _ hq (by simp)
  | cons x xs ih =>
    rw [eoList, __mk_skolems.eq_3 _ _ _ _ hq (by simp)]
    change __eo_mk_apply (.Apply .__eo_List_cons (.UOp2 ._at_quantifiers_skolemize q.toEo (.Numeral i)))
      (__mk_skolems (eoList xs) q.toEo (.Numeral ((i : Int) + 1))) = _
    rw [show (i : Int) + 1 = ((i + 1 : Nat) : Int) by omega, ih (i + 1), mk_apply (by simp) (eoList_ne _)]
    simp only [skolems, List.length_cons, List.range'_succ, List.map_cons, eoList, skolemAt_toEo]

private theorem not_closed {q : Node} (hc : closed q = true) : closed (notNode q) = true := by
  rw [closed, scan]
  simp [notNode, mkNode, children, kindOk, Kind.hasTypedList, Kind.hasFixedList, fixedArityOk,
    appChildren, childScope?]
  split <;> exact hc

private theorem check_skolem {q : Node} (hc : closed q = true) (i : Nat) :
    check {} (skolemAt q i) = true := by
  rw [check, scan]
  simp only [skolemAt, children, SkolemId.numCacheVals, beq_self_eq_true, Array.size, List.length_cons, List.length_nil,
    ite_true, childScope?, Bool.true_or, Option.getD_some, skolemChildren, List.all_map,
    Function.comp_def]
  apply List.all_eq_true.mpr
  intro c _
  have hm := c.property
  simp at hm
  rcases hm with h | h
  · rw [h]; exact hc
  · rw [h, scan]; rfl

theorem instantiate_provesEq [LogosFacts] {q : Node} {ts : List Node} {F n m : Node}
    (h : (StaticProc.quantInstantiate q ts F).Ok n m) :
    ProvesEq ((StaticProc.quantInstantiate q ts F).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  unfold instantiateOk at hok
  split at hok
  next cs =>
    split at hok
    next vs body rest hp =>
      simp only [Bool.and_eq_true_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨hr, hq⟩, hf⟩, hc⟩, ht⟩, hcheck⟩, hs⟩ := hok
      obtain ⟨hlen, hvars, htrans, hinst⟩ := instTypes_sound ht
      obtain rfl : cs = ⟨.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩ :=
        Array.toList_inj.mp (QuantSubstitute.binderParts_shape hp)
      have hq := checkedBool_sound hq
      have hf := checkedBool_sound hf
      refine provesEq_scoped (r := .instantiate) ?_ hq hc ?_ hf
      · change __eo_translatable_list (eoList (ts.map Node.toEo)) = true
        exact (eo_translatable_list_eq_true _).mpr htrans
      · show __eo_prog_instantiate _ (Proof.pf _) = _
        have he := QuantRewrite.binderEo (Or.inl rfl) vs body rest (of_decide_eq_true hr)
        change _ = eoApp2 .forall _ _ at he
        rw [nth0, he, eoApp2, __eo_prog_instantiate.eq_2 _ _ _ (eoList_ne _), hinst,
          AciProof.requires_true]
        exact subst hlen hvars (List.all_eq_true.mp hcheck) hs
    next => cases hok
  next => cases hok

theorem skolemize_provesEq [LogosFacts] {q F n m : Node}
    (h : (StaticProc.quantSkolemize q F).Ok n m) :
    ProvesEq ((StaticProc.quantSkolemize q F).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  unfold skolemizeOk at hok
  split at hok
  next cs =>
    split at hok
    next vs body rest hp =>
      dsimp only at hok
      simp only [Bool.and_eq_true_iff] at hok
      obtain ⟨⟨⟨⟨⟨⟨hr, hq⟩, hf⟩, hc⟩, hav⟩, hd⟩, hs⟩ := hok
      have hv := List.all_eq_true.mp hav
      have hn := QuantRewrite.nodupBinderTerms hv (QuantRewrite.distinctBinders_sound hd).1
      obtain rfl : cs = ⟨.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩ :=
        Array.toList_inj.mp (QuantSubstitute.binderParts_shape hp)
      let q := Node.app (.kind .FORALL) ⟨.app (.kind .BOUND_VAR_LIST) vs :: body :: rest⟩
      have he := QuantRewrite.binderEo (Or.inl rfl) vs body rest (of_decide_eq_true hr)
      change q.toEo = eoApp2 .forall _ _ at he
      have hne : q.toEo ≠ .Stuck := by rw [he]; simp [eoApp2]
      have hc' : closed q = true := hc
      let xs := eoList (vs.toList.map Node.toEo)
      have hclosedTerm : __is_closed_rec (eoApp2 .forall xs body.toEo) .__eo_List_nil =
          .Boolean true := he ▸ closed_substitute hc'
      have hsk : __mk_skolems xs (eoApp2 .forall xs body.toEo) (.Numeral 0) =
          eoList ((skolems q 0 vs.size).map Node.toEo) := by
        rw [← he]
        simpa only [List.length_map, Array.length_toList, Int.natCast_zero] using
          mkSkolems q hne (vs.toList.map Node.toEo) 0
      have hq := checkedBool_sound hq
      have hf := checkedBool_sound hf
      refine provesEq_scoped (r := .skolemize) (args := .nil) rfl hq (not_closed hc) ?_ hf
      show __eo_prog_skolemize (Proof.pf (notNode q).toEo) = _
      rw [ScopedLemma.not_toEo, he, eoApp2, __eo_prog_skolemize.eq_1]
      change __eo_requires (__is_closed_rec (eoApp2 .forall _ _) _) _
        (__eo_requires _ _ (__substitute_simul_rec _ _ _ (__mk_skolems _ (eoApp2 .forall _ _) _) _)) = _
      have hbound : ∀ t ∈ vs.toList.map Node.toEo, t ≠ .Stuck := by
        intro t hm
        obtain ⟨v, hmem, rfl⟩ := List.mem_map.mp hm
        exact boundNeStuck (hv v hmem)
      rw [hclosedTerm, AciProof.requires_true, setofBinders _ hbound, setof_same hn,
        requires_self (eoList_ne _), hsk]
      have hlen : vs.toList.length = (skolems q 0 vs.size).length := by simp [skolems]
      have hcheck : ∀ t ∈ skolems q 0 vs.size, check {} t = true := by
        intro t hm
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        exact check_skolem hc i
      simpa only [ScopedLemma.not_toEo] using subst hlen hv hcheck hs
    next => cases hok
  next => cases hok

end Telos.QuantLemma
