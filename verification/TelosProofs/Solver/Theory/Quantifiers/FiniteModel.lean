import TelosProofs.Solver.Theory.Model
import Telos.Solver.Theory.Quantifiers.FiniteModel

open Eo Smtm SmtEval

namespace Telos.Solver

noncomputable def finiteSortDom (M : Model) : SmtUSortDom :=
  fun s => {r | ∃ i ∈ M.sortElements s, (i : ModelId) = r}

noncomputable def finiteSmtModel (M : Model) (env : Model.Env := []) : SmtModel :=
  { toSmtModelE { M with oobSeqNth := [] } env with usortDom := finiteSortDom M }

private theorem applyAll_withoutOobSeqNth (M : Model) (f : MVal) (args : List MVal) :
    ({ M with oobSeqNth := [] } : Model).applyAll f args = M.applyAll f args := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih =>
    have hf : ({ M with oobSeqNth := [] } : Model).apply f a = M.apply f a := rfl
    simp only [Model.applyAll, hf]
    split
    · exact ih _
    · rfl

theorem finiteSortDom_wf (M : Model) : usort_dom_wf (finiteSortDom M) := by
  intro s
  refine ⟨⟨0, by simp [Model.sortElements], by simp⟩, ?_⟩
  intro h
  have hfinite : (finiteSortDom M s).Finite := by
    have e : finiteSortDom M s = (fun i : Nat => (i : ModelId)) '' {i | i ∈ M.sortElements s} := by
      ext
      rfl
    rw [e]
    classical
    simpa using (M.sortElements s).toFinset.finite_toSet.image (fun i : Nat => (i : ModelId))
  exact (h hfinite).elim

theorem finiteValue_canonical [LogosFacts] {M : Model} : ∀ {v : MVal}, M.finiteValueOk v = true →
    __smtx_value_canonical (finiteSortDom M) (toVal v) = true
  | .bool _, _ | .fn .., _ | .int _, _ | .rat _, _ | .dtc .., _ => rfl
  | .uval s i, h => by
    simpa [toVal, __smtx_value_canonical, native_usort_mem, finiteSortDom] using
      (show ∃ j ∈ M.sortElements s, (j : ModelId) = (i : ModelId) from
        ⟨i, by simpa [Model.finiteValueOk] using h, rfl⟩)
  | .bv w v hv, _ => by simpa only [toVal, __smtx_value_canonical] using canonical_toVal (.bv w v hv)
  | .str w, _ => by
    simp only [toVal, __smtx_value_canonical, native_pack_string]
    exact pack_chars_canonical _ _ (clamp_all w)
  | .sempty T, _ => by
    simp [toVal, __smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical,
      __smtx_map_get_default, __smtx_typeof_value, __smtx_type_default, native_ite, native_and, native_veq]
  | .qempty T, _ => by simp [toVal, __smtx_value_canonical, __smtx_seq_canonical]
  | .app f a, h => by
    simp only [Model.finiteValueOk, Bool.and_eq_true] at h
    simp only [toVal, __smtx_value_canonical, native_and, finiteValue_canonical h.1,
      finiteValue_canonical h.2, Bool.and_self]
  | .qcons e s, h => by
    simp only [Model.finiteValueOk, Bool.and_eq_true] at h
    have he := finiteValue_canonical h.1
    have hs := finiteValue_canonical h.2
    simp only [toVal]
    split
    · split
      · rename_i q hq
        rw [hq] at hs
        simpa [__smtx_value_canonical, __smtx_seq_canonical, native_and, he] using hs
      · simp [__smtx_value_canonical, __smtx_seq_canonical, native_and, he]
    · simp [__smtx_value_canonical, __smtx_seq_canonical, native_and, he]
  | .aconst I d, h => by
    by_cases hw : (MVal.aconst I d).ty = badArrTy
    · rw [toVal_badArr_aconst hw]
      simp [badArr, __smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical,
        __smtx_is_finite_type, __smtx_type_bounded, native_ite, native_and]
    · obtain ⟨-, hok, hdN, hdB, hdef⟩ := aconst_ty hw
      have hd : M.finiteValueOk d = true := by
        cases I <;> simp_all [Model.finiteValueOk]
      have hc := finiteValue_canonical hd
      have hv : toVal (.aconst I d) = .Map (SmtMap.default (tyS I) (toVal d)) := by
        simp only [toVal, show ((MVal.aconst I d).ty != badArrTy) = true by simpa using hw, ↓reduceIte]
      rw [hv]
      simp only [__smtx_value_canonical, __smtx_map_canonical, hc, native_and, Bool.and_true]
      by_cases hdd : d.isTypeDefault = true
      · obtain ⟨h1, -⟩ := isTypeDefault_toVal hdd hdN hdB
        rw [__smtx_map_default_canonical, typeof_toVal, ← h1]
        simp [native_ite, native_veq]
      · have hi : __smtx_is_finite_type (finiteSortDom M) (tyS I) = false := by
          have hf : finiteArrIdx I = false := hdef.resolve_right hdd
          have ht : tyS I = I.asTy := by
            have hI : I.valid = true := by cases I <;> first | rfl | exact hok | contradiction
            rw [tyS_eq, (I.valid_sound hI).translation]
          rw [ht]
          cases I <;> simp_all [Model.finiteValueOk, arrIdxOk, finiteArrIdx, TypeNode.asTy,
            __smtx_is_finite_type, __smtx_type_bounded]
        simp [__smtx_map_default_canonical, hi, native_ite]

private theorem finiteLookup {M : Model} (h : M.finiteValuesOk = true)
    {x T v} (hv : M.lookup x T = some v) : M.finiteValueOk v = true := by
  unfold Model.finiteValuesOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, _, _, hmem | hmem⟩ := lookup_mem hv
  · exact (List.all_eq_true.1 h.1.1) _ hmem
  · exact (Array.all_eq_true_iff_forall_mem.1 h.1.2) _ hmem

theorem finiteSmtModel_wf [LogosFacts] {M : Model} (hc : M.constsOk = true) (ht : M.tablesOk = true)
    (h : M.finiteValuesOk = true) : model_wf (finiteSmtModel M) := by
  have hw := toSmtModel_wf (M := { M with oobSeqNth := [] }) hc ht
  have default (T : SmtType) (hT : __smtx_type_wf T = true) :=
    LogosFacts.type_default_ok (finiteSortDom M) (finiteSortDom_wf M) T hT
  refine ⟨hw.1, ?_, ?_, finiteSortDom_wf M⟩
  · intro isVar s T hT
    simp only [finiteSmtModel, toSmtModelE, Model.Env.lookup, Model.Env.lookupBy]
    split
    · exact (default T hT).2
    · split
      · rename_i v hk
        exact finiteValue_canonical (finiteLookup h hk)
      · simpa [defaultSymbol] using (default T hT).2
  · intro fid A B i hAB hi
    refine ⟨(hw.2.2.1 fid A B i hAB hi).1, ?_⟩
    have hB := type_wf_range hAB
    unfold native_eval_fun_apply
    split
    · exact (default B hB).2
    · simp only [model_fun_lookup, finiteSmtModel, toSmtModelE, tableFun]
      split
      · split
        · rename_i t htk
          have hs := h
          simp only [Model.finiteValuesOk, Bool.and_eq_true] at hs
          have htab := Array.all_eq_true_iff_forall_mem.1
            hs.2 t (Array.mem_of_getElem? htk)
          simp only [Bool.and_eq_true, List.all_eq_true] at htab
          split
          · split
            · rename_i a v hfind
              exact finiteValue_canonical
                (htab.2 _ (List.mem_of_find?_eq_some hfind)).2
            · exact finiteValue_canonical htab.1
          · exact (default B hB).2
        · exact (default B hB).2
      · exact (default B hB).2

private def finiteTypeTail : SmtType → Bool
  | .Bool | .USort _ => true
  | .DtcAppType _ R => finiteTypeTail R
  | _ => false

private theorem finiteTy_map (m : SmtMap) : finiteTypeTail (__smtx_typeof_map_value m) = false := by
  cases m with
  | default => rfl
  | cons _ _ m =>
    rw [__smtx_typeof_map_value]
    unfold native_ite
    split
    · exact finiteTy_map m
    · rfl
termination_by sizeOf m

private theorem finiteTy_seq (q : SmtSeq) : finiteTypeTail (__smtx_typeof_seq_value q) = false := by
  cases q with
  | empty => rfl
  | cons _ q =>
    rw [__smtx_typeof_seq_value]
    unfold native_ite
    split
    · exact finiteTy_seq q
    · rfl
termination_by sizeOf q

private theorem finiteTy_dt (T : SmtType) (h : finiteTypeTail T = false) (d : SmtDatatype) (i : Nat) :
    finiteTypeTail (__smtx_typeof_dt_cons_value_rec T d i) = false := by
  fun_induction __smtx_typeof_dt_cons_value_rec <;>
    simp_all [finiteTypeTail]

private theorem finiteTy_value (v : SmtValue) (h : finiteTypeTail (__smtx_typeof_value v) = true) :
    (∃ b, v = .Boolean b) ∨ (∃ s r, v = .UValue s r) := by
  cases v with
  | Boolean b => exact Or.inl ⟨b, rfl⟩
  | UValue s r => exact Or.inr ⟨s, r, rfl⟩
  | Map m => simp [__smtx_typeof_value, finiteTy_map] at h
  | Seq q => simp [__smtx_typeof_value, finiteTy_seq] at h
  | Set m =>
    simp only [__smtx_typeof_value, __smtx_map_to_set_type] at h
    split at h <;> simp [finiteTypeTail] at h
  | Binary n w =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> contradiction
  | Char c =>
    simp only [__smtx_typeof_value, native_ite] at h
    split at h <;> contradiction
  | DtCons s dd n =>
    rw [__smtx_typeof_value, finiteTy_dt _ rfl] at h
    contradiction
  | Apply f a =>
    simp only [__smtx_typeof_value, __smtx_typeof_apply_value] at h
    split at h
    · rename_i T U _ hT
      simp only [__smtx_typeof_guard, native_ite] at h
      split at h
      · simp [finiteTypeTail] at h
      · split at h
        · have hf : finiteTypeTail (__smtx_typeof_value f) = true := by rwa [hT]
          rcases finiteTy_value f hf with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> contradiction
        · simp [finiteTypeTail] at h
    · simp [finiteTypeTail] at h
  | _ => contradiction
termination_by sizeOf v

private theorem finiteDomain_exact [LogosFacts] {M : Model} {T : TypeNode} {vs : List MVal}
    (h : M.finiteDomain T = some vs) (w : SmtValue) :
    (__smtx_typeof_value w = tyS T ∧ __smtx_value_canonical (finiteSortDom M) w = true) ↔
      ∃ v ∈ vs, toVal v = w := by
  cases T <;> simp only [Model.finiteDomain, Option.some.injEq, reduceCtorEq] at h
  · change (__smtx_typeof_value w = .Bool ∧ _) ↔ _
    subst vs
    constructor
    · rintro ⟨ht, -⟩
      have hv := finiteTy_value w (by rw [ht]; rfl)
      rcases hv with ⟨b, rfl⟩ | ⟨s, i, rfl⟩
      · cases b <;> simp [toVal]
      · cases ht
    · rintro ⟨v, hv, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rename_i s
    change (__smtx_typeof_value w = .USort s ∧ _) ↔ _
    subst vs
    simp only [List.mem_map]
    constructor
    · rintro ⟨ht, hw⟩
      have hv := finiteTy_value w (by rw [ht]; rfl)
      rcases hv with ⟨b, rfl⟩ | ⟨s', r, rfl⟩
      · cases ht
      · cases ht
        classical
        have hmem : r ∈ finiteSortDom M s := of_decide_eq_true hw
        obtain ⟨i, hi, rfl⟩ := hmem
        exact ⟨.uval s i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨rfl, finiteValue_canonical (by simpa [Model.finiteValueOk] using hi)⟩

private theorem finiteSmtModel_push (M : Model) (env : Model.Env) (x : String)
    (T : TypeNode) (v : MVal) (ht : T.valid = true) :
    native_model_push (finiteSmtModel M env) (native_string_lit x) (tyS T) (toVal v) =
      finiteSmtModel M ((x, T, v) :: env) := by
  have h := congrArg (fun N : SmtModel => { N with usortDom := finiteSortDom M })
    (toSmtModelE_push { M with oobSeqNth := [] } env x T v ht)
  exact h

private theorem mapM_rel {α β : Type} {f : α → Option β} {P : α → β → Prop}
    (hp : ∀ a b, f a = some b → P a b) :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → List.Forall₂ P l out
  | [], out, h => by
    have e : some [] = some out := h
    cases e
    exact .nil
  | a :: l, _, h => by
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [List.mapM_cons, ha, hl] at h
      | some r =>
        simp [List.mapM_cons, ha, hl] at h
        subst_vars
        exact .cons (hp a b ha) (mapM_rel hp hl)

private theorem mapM_witness {α β : Type} {f : α → Option β} {l : List α} {out : List β} {b : β}
    (hm : l.mapM f = some out) : b ∈ out ↔ ∃ a ∈ l, f a = some b := by
  have hrel := mapM_rel (P := fun a b => f a = some b) (fun _ _ h => h) hm
  clear hm
  induction hrel with
  | nil => simp
  | @cons a r l rs h _ ih =>
    simp only [List.mem_cons, exists_eq_or_imp, ← ih, h, Option.some.injEq]
    rw [eq_comm]

private theorem mapM_defined {α β : Type} {f : α → Option β} {l : List α} {out : List β}
    (hm : l.mapM f = some out) {a : α} (ha : a ∈ l) : ∃ b, f a = some b := by
  have hrel := mapM_rel (P := fun a b => f a = some b) (fun _ _ h => h) hm
  clear hm
  induction hrel with
  | nil => cases ha
  | @cons x b l rs h _ ih =>
    rcases List.mem_cons.1 ha with rfl | hm
    · exact ⟨b, h⟩
    · exact ih hm

private theorem evalFiniteBinders_sound [LogosFacts] (M : Model) (all : Bool) (body : Node)
    (check : Model.Env → Option Bool)
    (hc : ∀ env b, check env = some b →
      __smtx_model_eval (finiteSmtModel M env) body.toSmt = .Boolean b) :
    ∀ (vs : List Node) (env : Model.Env) (b : Bool),
      M.evalFiniteBinders all check env vs = some b →
      __smtx_model_eval (finiteSmtModel M env)
        (__eo_to_smt_exists (eoList (vs.map Node.toEo)) (witnessGoal (!all) body)) =
        .Boolean (if all then !b else b)
  | [], env, b, h => by
    have hb := hc env b h
    cases all
    · exact hb
    · change __smtx_model_eval _ (.not body.toSmt) = .Boolean (!b)
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hb]
      rfl
  | .boundVar x T :: vs, env, b, h => by
    simp only [Model.evalFiniteBinders] at h
    cases hd : M.finiteDomain T with
    | none => simp [hd] at h
    | some vals =>
      have hvalid : T.valid = true := by
        cases T <;> first | rfl | contradiction
      let f := fun v => M.evalFiniteBinders all check ((x, T, v) :: env) vs
      cases hm : vals.mapM f with
      | none =>
        rw [hd] at h
        change (do let outcomes ← vals.mapM f; pure (if all then outcomes.all id else outcomes.any id)) = some b at h
        simp [hm] at h
      | some outcomes =>
        rw [hd] at h
        change (do let outcomes ← vals.mapM f; pure (if all then outcomes.all id else outcomes.any id)) = some b at h
        have hb : (if all then outcomes.all id else outcomes.any id) = b := by simpa [hm] using h
        let N := finiteSmtModel M env
        let F := __eo_to_smt_exists (eoList (vs.map Node.toEo)) (witnessGoal (!all) body)
        have he : ∀ v p, f v = some p →
            __smtx_model_eval (native_model_push N (native_string_lit x) (tyS T) (toVal v)) F =
              .Boolean (if all then !p else p) := by
          intro v p hp
          rw [finiteSmtModel_push _ _ _ _ _ hvalid]
          exact evalFiniteBinders_sound M all body check hc vs _ _ hp
        have hex : (∃ w, __smtx_typeof_value w = tyS T ∧
            __smtx_value_canonical (finiteSortDom M) w = true ∧
            __smtx_model_eval (native_model_push N (native_string_lit x) (tyS T) w) F = .Boolean true) ↔
            (!all) ∈ outcomes := by
          rw [mapM_witness hm]
          constructor
          · rintro ⟨w, hty, hcan, htrue⟩
            obtain ⟨v, hv, rfl⟩ := (finiteDomain_exact hd w).1 ⟨hty, hcan⟩
            obtain ⟨p, hp⟩ := mapM_defined hm hv
            have e := (he v p hp).symm.trans htrue
            have ep : p = !all := by cases all <;> cases p <;> simp_all
            exact ⟨v, hv, ep ▸ hp⟩
          · rintro ⟨v, hv, hp⟩
            obtain ⟨hty, hcan⟩ := (finiteDomain_exact hd (toVal v)).2 ⟨v, hv, rfl⟩
            exact ⟨toVal v, hty, hcan, by rw [he v _ hp]; cases all <;> rfl⟩
        have hr : ((!all) ∈ outcomes) ↔ (if all then !b else b) = true := by
          subst b
          cases all
          · simp [List.any_eq_true]
          · simp only [Bool.not_true, ↓reduceIte, Bool.not_eq_true']
            cases h : outcomes.all id
            · have e := List.all_eq_false.1 h
              simpa using e
            · have e := List.all_eq_true.1 h
              simp_all
        simp only [List.map_cons, eoList]
        rw [show (Node.boundVar x T).toEo = Term.Var (Term.String (native_string_lit x)) T.toEo by rw [Node.toEo]]
        simp only [__eo_to_smt_exists, ← tyS_eq]
        change __smtx_model_eval N (.exists (native_string_lit x) (tyS T) F) = _
        rw [__smtx_model_eval.eq_def]
        simp only
        split
        · rename_i hx
          rw [((hex.trans hr).1 hx)]
        · rename_i hx
          have hz : (if all then !b else b) = false := Bool.eq_false_of_not_eq_true
            (fun hh => hx ((hex.trans hr).2 hh))
          rw [hz]
  | .const _ :: _, _, _, h | .var .. :: _, _, _, h
  | .skolem .. :: _, _, _, h | .app .. :: _, _, _, h => by
    cases h

private theorem evalFiniteQuant_sound [LogosFacts] (M : Model) (env : Model.Env) (k : Kind)
    {vs : Array Node} {body : Node} {check : Model.Env → Option Bool}
    (hc : ∀ env b, check env = some b →
      __smtx_model_eval (finiteSmtModel M env) body.toSmt = .Boolean b)
    (hk : k = .FORALL ∨ k = .EXISTS) (hne : vs.isEmpty = false)
    {b : Bool} (h : M.evalFiniteBinders (k == .FORALL) check env vs.toList = some b) :
    __smtx_model_eval (finiteSmtModel M env)
      (Node.app (.kind k) #[Node.app (.kind .BOUND_VAR_LIST) vs, body]).toSmt = toVal (.bool b) := by
  have ih := evalFiniteBinders_sound M _ body check hc _ _ _ h
  have hbvl : (Node.app (.kind .BOUND_VAR_LIST) vs).toEo = eoList (vs.toList.map Node.toEo) := by
    rw [Node.toEo_app]
    rfl
  have hvs : ∃ a rest, vs.toList = a :: rest := by
    cases e : vs.toList with
    | nil => simp [Array.toList_eq_nil_iff.1 e] at hne
    | cons a rest => exact ⟨a, rest, rfl⟩
  obtain ⟨a, rest, hvs⟩ := hvs
  unfold Node.toSmt at ih ⊢
  rw [Node.toEo_app]
  simp only [List.map_cons, List.map_nil]
  rw [hbvl, hvs] at ⊢
  rw [hvs] at ih
  simp only [List.map_cons, eoList] at ih ⊢
  rcases hk with rfl | rfl
  · show __smtx_model_eval _ (__eo_to_smt (eoApp2 UserOp.forall _ _)) = _
    simp only [eoApp2, __eo_to_smt, toVal]
    rw [__smtx_model_eval.eq_def]
    simp only
    simp only [witnessGoal, show (Kind.FORALL == Kind.FORALL) = true from rfl] at ih
    change __smtx_model_eval _
      (__eo_to_smt_exists _ (SmtTerm.not (__eo_to_smt body.toEo))) = .Boolean (!b) at ih
    rw [ih]
    cases b <;> rfl
  · show __smtx_model_eval _ (__eo_to_smt (eoApp2 UserOp.exists _ _)) = _
    simp only [eoApp2, __eo_to_smt, toVal]
    exact ih

theorem evalFinite_sound [LogosFacts] (M : Model) :
    ∀ (n : Nat) (env : Model.Env) (t : Node) (v : MVal), M.evalFinite env n t = some v →
      __smtx_model_eval (finiteSmtModel M env) t.toSmt = toVal v
  | 0, _, _, _, h => by cases h
  | n + 1, env, t, v, heval => by
    have vals : ∀ {cs vs : List _}, cs.mapM (M.evalFinite env n) = some vs →
        ValsIn (finiteSmtModel M env) cs vs :=
      mapM_rel (fun a b h => evalFinite_sound M n env a b h)
    cases t with
    | const c =>
      cases c <;> simp only [Model.evalFinite, Option.some.injEq, reduceCtorEq] at heval
      subst v
      exact evalsTo_const _ _
    | var x T =>
      rw [toSmt_var, __smtx_model_eval.eq_def]
      simp only [finiteSmtModel, native_model_lookup, model_key, toSmtModelE, Bool.false_eq_true,
        ↓reduceIte]
      change (match M.lookup (keyName x) (tyS T) with | some w => toVal w | none => _) = toVal v
      rw [Model.const_lookup (M := M) (x := x) (T := T) (v := v) heval]
    | boundVar x T =>
      rw [toSmt_boundVar, __smtx_model_eval.eq_def]
      simp only [finiteSmtModel, native_model_var_lookup, toSmtModelE, ↓reduceIte,
        Model.Env.boundVar_lookup (env := env) (x := x) (T := T) (v := v) heval]
    | skolem => cases heval
    | app o cs =>
      cases o with
      | indexed => cases heval
      | node k f =>
        simp only [Model.evalFinite] at heval
        split at heval
        · cases heval
        · rename_i hne
          simp only [Bool.or_eq_true, not_or] at hne
          have hk : k = .APPLY_UF := by simpa using hne.1
          have hne := hne.2
          subst k
          cases f <;> try cases heval
          rename_i f T
          have hlen : 1 ≤ cs.size := by
            cases cs with
            | mk l => cases l <;> simp_all
          cases hf : M.const f T with
          | none => simp [hf] at heval
          | some head =>
            cases ha : cs.toList.mapM (M.evalFinite env n) with
            | none => simp [hf, ha] at heval
            | some args =>
              rw [toSmt_apply_uf f T cs hlen]
              apply applyAll_sound_withDom (finiteSortDom M)
                  args (cs.toList.map Node.toSmt) _ head v
                  ((List.forall₂_map_left_iff).2 (vals ha)) (Or.inl ⟨_, _, toSmt_var f T⟩)
              · rw [toSmt_var, __smtx_model_eval.eq_def]
                simp only [native_model_lookup, model_key, toSmtModelE, Bool.false_eq_true, ↓reduceIte]
                change (match M.lookup (keyName f) (tyS T) with | some w => toVal w | none => _) = toVal head
                rw [Model.const_lookup hf]
              · rw [applyAll_withoutOobSeqNth]
                simpa [hf, ha] using heval
      | kind k =>
        have op (ho : (do let vs ← cs.toList.mapM (M.evalFinite env n); Model.combine k cs vs) = some v) :
            __smtx_model_eval (finiteSmtModel M env) (Node.app (.kind k) cs).toSmt = toVal v := by
          cases ha : cs.toList.mapM (M.evalFinite env n) with
          | none => simp [ha] at ho
          | some args => exact combine_sound_in _ (vals ha) (by simpa [ha] using ho)
        have distinct (hk : k = .DISTINCT)
            (h : M.evalFinite env (n + 1) (Node.app (.kind k) cs) = some v) :
            __smtx_model_eval (finiteSmtModel M env) (Node.app (.kind k) cs).toSmt = toVal v := by
          subst k
          simp only [Model.evalFinite] at h
          split at h
          · cases h
          · rename_i ht
            have ht : Model.distinctTyped cs = true := by simpa using ht
            cases ha : cs.toList.mapM (M.evalFinite env n) with
            | none => simp [ha] at h
            | some args =>
              rw [ha] at h
              change (if 2 ≤ args.length && !(args.any (·.isRe)) then
                some (.bool (Model.distinctVals args)) else none) = some v at h
              split at h
              · rename_i hargs
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hargs
                cases h
                exact distinct_sound_in _ (vals ha) ht hargs.1 hargs.2
              · cases h
        have q (hk : k = .FORALL ∨ k = .EXISTS)
            (hq : (match cs.toList with
              | [.app (.kind .BOUND_VAR_LIST) vs, body] =>
                if vs.isEmpty then none else
                  (M.evalFiniteBinders (k == .FORALL) (fun e => Model.boolValue (M.evalFinite e n body))
                    env vs.toList).map MVal.bool
              | _ => none) = some v) :
            __smtx_model_eval (finiteSmtModel M env) (Node.app (.kind k) cs).toSmt = toVal v := by
          clear heval
          split at hq
          · rename_i vs body he
            have e : cs = #[Node.app (.kind .BOUND_VAR_LIST) vs, body] := Array.toList_inj.1 he
            subst cs
            split at hq
            · cases hq
            · rename_i hne
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hq
              exact evalFiniteQuant_sound M env k
                (fun e b h => evalFinite_sound M n e body (.bool b) (by
                  apply Model.boolValue_beq_true
                  simp [h])) hk (Bool.eq_false_of_not_eq_true hne) hb
          · cases hq
        cases k <;> first | exact op heval | exact distinct rfl heval | exact q (Or.inl rfl) heval |
          exact q (Or.inr rfl) heval | cases heval

theorem satisfiesFinite_sound [LogosFacts] {M : Model} {as : List Node}
    (h : M.satisfiesFinite as = true) :
    model_wf (finiteSmtModel M) ∧ TrueIn (finiteSmtModel M) (Preprocess.inputNode as).toEo := by
  simp only [Model.satisfiesFinite, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨ht, hc⟩, hv⟩, he⟩ := h
  refine ⟨finiteSmtModel_wf hc ht hv, ?_⟩
  unfold TrueIn Preprocess.inputNode Node.mkNode
  rw [toEo_and _ (by simp)]
  apply eval_andChain_true_in
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rcases (by simpa using ha : a ∈ as ∨ a = Node.mkTrue) with ha | rfl
  · exact evalFinite_sound M _ [] a (.bool true) (Model.boolValue_beq_true (he a ha))
  · exact evalsTo_const _ true

/-- **The interpretation of a model**: its uninterpreted sorts have just the
elements that it lists, or infinitely many (`Model.finite`). -/
noncomputable def Model.interp (M : Model) : SmtModel :=
  if M.finite then finiteSmtModel M else toSmtModel M

/-- The value computed for a term is its value in the interpretation. -/
theorem value_sound [LogosFacts] {M : Model} {t : Node} {v : MVal} (h : M.value t = some v) :
    __smtx_model_eval M.interp t.toSmt = toVal v := by
  unfold Model.value at h
  unfold Model.interp
  split at h
  · rename_i hf
    simpa only [hf, ↓reduceIte] using evalFinite_sound M _ [] t v h
  · rename_i hf
    simpa only [hf, Bool.false_eq_true, ↓reduceIte, toSmtModelE_nil] using
      (ev_sound M Model.fuel [] t {} (memoOk_empty M [])).2 v h

end Telos.Solver
