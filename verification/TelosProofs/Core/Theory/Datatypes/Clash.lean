import TelosProofs.Core.Theory.Datatypes.Opaque

/-! Logos accepts clashes reported by the native constructor comparison. -/

open Eo Smtm SmtEval

namespace Telos.DtRewrite

open Node AciProof QuantBinderProof

private theorem constCompare {a b : Const} {v : Bool} (h : constantClash a b = some v) :
    compareTerms (.const a : Node).toEo (.const b : Node).toEo = .Boolean v := by
  cases a <;> cases b <;> try cases h
  all_goals
    simp only [compareTerms, Node.toEo, Const.toEo] at *
    rw [eo_eq (by simp) (by simp)]
  · simp only [Term.Boolean.injEq, __eo_typeof]
    rw [__are_distinct_terms_type.eq_8 _ _ (by simp) (by simp)]
    rename_i a b
    cases a <;> cases b <;> rfl
  · simp only [Term.Numeral.injEq, __eo_typeof, __eo_lit_type_Numeral]
    rw [__are_distinct_terms_type.eq_4 _ _ (by simp) (by simp)]
    change __eo_ite (.Boolean _) (.Boolean false) (.Boolean true) = _
    rename_i a b
    by_cases he : a = b
    · subst b; rw [decide_eq_true rfl, eo_ite_true]; simp
    · rw [decide_eq_false (Ne.symm he), eo_ite_false]; simp [he]
  · simp only [Term.Rational.injEq, __eo_typeof, __eo_lit_type_Rational]
    rw [__are_distinct_terms_type.eq_5 _ _ (by simp) (by simp)]
    change __eo_ite (.Boolean _) (.Boolean false) (.Boolean true) = _
    rename_i a b
    by_cases he : a = b
    · subst b; rw [decide_eq_true rfl, eo_ite_true]; simp
    · rw [decide_eq_false (Ne.symm he), eo_ite_false]; simp [he]
  · simp only [Term.Binary.injEq, __eo_typeof, __eo_lit_type_Binary, __eo_len]
    rw [mk_apply (by simp) (by simp), __are_distinct_terms_type.eq_7 _ _ _ (by simp) (by simp)]
    change __eo_ite (.Boolean _) (.Boolean false) (.Boolean true) = _
    rename_i w a z b
    by_cases hw : w = z
    · by_cases hv : a = b
      · rw [decide_eq_true ⟨hw.symm, hv.symm⟩, eo_ite_true]
        simp [hw, hv]
      · rw [decide_eq_false (fun h : z = w ∧ b = a => hv h.2.symm), eo_ite_false]
        simp [hv]
    · rw [decide_eq_false (fun h : z = w ∧ b = a => hw h.1.symm), eo_ite_false]
      simp [hw]
  · simp only [Term.String.injEq, __eo_typeof, __eo_lit_type_String]
    rw [__are_distinct_terms_type.eq_6 _ _ (by simp) (by simp)]
    change __eo_ite (.Boolean _) (.Boolean false) (.Boolean true) = _
    rename_i a b
    by_cases he : a = b
    · subst b; rw [decide_eq_true rfl, eo_ite_true]; simp
    · rw [decide_eq_false (Ne.symm he), eo_ite_false]; simp [he]

private structure SpineCmp (f g : Term) (v : Bool) : Prop where
  computes : __dt_distinct_terms f g = .Boolean v
  different : v = true → f ≠ g

private theorem baseCmp {f g : Term} (hf : f ≠ .Stuck) (hg : g ≠ .Stuck)
    (nf : ∀ a b, f ≠ .Apply a b) (ng : ∀ a b, g ≠ .Apply a b)
    (hc : ctorOk f = .Boolean true) (hd : ctorOk g = .Boolean true) :
    SpineCmp f g (decide (f ≠ g)) := by
  refine ⟨?_, fun h => of_decide_eq_true h⟩
  rw [__dt_distinct_terms.eq_6 _ _ hf nf hg ng (fun a b _ _ he _ => nf a b he)]
  change __eo_requires (__eo_and (ctorOk f) (ctorOk g)) (.Boolean true) (__eo_not (__eo_eq f g)) = _
  rw [hc, hd]
  change __eo_requires (.Boolean true) (.Boolean true) (__eo_not (__eo_eq f g)) = _
  rw [requires_true, eo_eq hf hg]
  by_cases he : f = g
  · subst g
    rfl
  · rw [decide_eq_false (Ne.symm he), decide_eq_true he]
    rfl

private theorem extendCmp {f g a b : Term} {p q : Bool} (h : SpineCmp f g p)
    (he : p = false → compareTerms a b = .Boolean q) :
    SpineCmp (.Apply f a) (.Apply g b) (p || q) := by
  cases p
  · refine ⟨?_, ?_⟩
    · rw [__dt_distinct_terms.eq_3, h.computes, eo_ite_false]
      exact he rfl
    · intro hq hab
      obtain ⟨_, e⟩ := Term.Apply.inj hab
      subst b
      have hr := he rfl
      rcases eq_or_ne a .Stuck with rfl | hn
      · cases q <;> cases hq <;> cases hr
      · rw [compareTerms, eo_eq_self hn, eo_ite_true] at hr
        cases q <;> cases hq <;> cases hr
  · exact ⟨by rw [__dt_distinct_terms.eq_3, h.computes, eo_ite_true]; rfl,
      fun _ he => h.different rfl (Term.Apply.inj he).1⟩

private theorem resultCmp {a b T : Term} {v : Bool} (h : SpineCmp a b v)
    (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) (ht : __eo_typeof a = T)
    (hn : T ≠ .Stuck) (hi : T ≠ .UOp .Int) (hr : T ≠ .UOp .Real)
    (hs : T ≠ .Apply (.UOp .Seq) (.UOp .Char)) (hbv : ∀ w, T ≠ .Apply (.UOp .BitVec) w)
    (hbool : T ≠ .Bool) (hset : ∀ u, T ≠ .Apply (.UOp .Set) u) (hseq : ∀ u, T ≠ .Apply (.UOp .Seq) u) :
    compareTerms a b = .Boolean v := by
  rw [compareTerms, ht, __are_distinct_terms_type.eq_11 _ _ _ ha hb hn hi hr hs hbv hbool hset hseq, h.computes]
  have hk : __eo_is_ok (.Boolean v) = .Boolean true := by simp [__eo_is_ok, native_teq, native_not]
  rw [hk, eo_ite_true, eo_eq ha hb]
  cases v
  · cases decide (b = a) <;> rfl
  · rw [decide_eq_false (Ne.symm (h.different rfl)), eo_ite_false]

private inductive Spine (c : Term) : Term → Prop
  | head : Spine c c
  | step {f : Term} (hf : Spine c f) (a : Term) : Spine c (.Apply f a)

private theorem Spine.fold {c f : Term} (h : Spine c f) (as : List Term) :
    Spine c (as.foldl Term.Apply f) := by
  induction as generalizing f with
  | nil => exact h
  | cons a as ih => exact ih (.step h a)

private theorem clashSpines {f g a b : Term} (h : SpineCmp f g true)
    (hf : f ≠ .Stuck) (hg : g ≠ .Stuck)
    (nf : ∀ a b, f ≠ .Apply a b) (ng : ∀ a b, g ≠ .Apply a b)
    (ha : Spine f a) (hb : Spine g b) : SpineCmp a b true := by
  induction ha generalizing b with
  | head =>
    induction hb with
    | head => exact h
    | step _ _ ih =>
      exact ⟨by rw [__dt_distinct_terms.eq_4 _ _ _ hf nf, ih.computes], fun _ => nf _ _⟩
  | step hfa a ih =>
    cases hb with
    | head =>
      exact ⟨by rw [__dt_distinct_terms.eq_5 _ _ _ hg ng, (ih .head).computes],
        fun _ he => ng _ _ he.symm⟩
    | step hgb b => exact extendCmp (q := false) (ih hgb) (by simp)

private theorem foldCompare {domain : Node → Prop} (compare : {x : Node // domain x} → Node → Option Bool)
    (ih : ∀ a b v, compare a b = some v → compareTerms a.1.toEo b.toEo = .Boolean v)
    (as : List {x : Node // domain x}) (bs : List Node) (hl : as.length = bs.length)
    {f g : Term} {acc v : Bool} (hc : SpineCmp f g acc)
    (h : (as.zip bs).foldlM (fun found (a, b) => if found then some true else compare a b) acc = some v) :
    SpineCmp ((as.map fun a => a.1.toEo).foldl Term.Apply f) ((bs.map Node.toEo).foldl Term.Apply g) v := by
  induction as generalizing bs f g acc with
  | nil =>
    cases bs with
    | nil =>
      obtain rfl : acc = v := Option.some.inj h
      exact hc
    | cons b bs => simp at hl
  | cons a as step =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      rw [List.zip_cons_cons, List.foldlM_cons] at h
      have hl' : as.length = bs.length := by simpa using hl
      cases acc
      · change (compare a b).bind _ = some v at h
        obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
        exact step bs hl' (extendCmp hc (fun _ => ih _ _ _ hq)) hr
      · exact step bs hl' (extendCmp (q := false) hc (by simp)) h

theorem clashWith_sound [LogosFacts] {leaf : Node → Node → Option Bool}
    (hlf : ∀ a b v, leaf a b = some v → compareTerms a.toEo b.toEo = .Boolean v)
    (a b : Node) (v : Bool) (h : clashWith? leaf a b = some v) :
    compareTerms a.toEo b.toEo = .Boolean v := by
  by_cases he : (a == b) = true
  · rw [clashWith?.eq_def, ite_eq_left he] at h
    obtain rfl := beq_iff_eq.mp he
    split at h
    · cases h
    next hn =>
      cases h
      rw [compareTerms, eo_eq_self (Template.toEo_ne_stuck (fun ht => hn (beq_iff_eq.mpr ht))), eo_ite_true]
  · rw [clashWith?.eq_def, ite_eq_right he] at h
    split at h
    · exact constCompare h
    · rename_i T i as U j bs
      split at h
      next hh =>
        simp only [Bool.and_eq_true_iff, bne, Bool.not_eq_true', beq_iff_eq] at hh
        obtain ⟨⟨⟨⟨he, ht⟩, hb⟩, hi⟩, hj⟩ := hh
        subst U
        cases T <;> try cases hi
        rename_i s d
        have htype := typeOf (beq_iff_eq.mp ht)
        have ha := Template.toEo_ne_stuck (by rw [smtTypeF_eq]; exact typedAs_wellTyped ht)
        have hb := Template.toEo_ne_stuck
          (a := .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype s d) j))) bs)
          (fun he => by simp [he] at hb)
        rw [consEo] at htype ha hb
        rw [TypeNode.toEo] at htype
        rw [consEo, consEo]
        have finish (hc : SpineCmp ((as.toList.map Node.toEo).foldl Term.Apply (ctorTerm s d i))
            ((bs.toList.map Node.toEo).foldl Term.Apply (ctorTerm s d j)) v) :=
          resultCmp hc ha hb htype (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        have start := baseCmp (by simp [ctorTerm]) (by simp [ctorTerm]) (by simp [ctorTerm]) (by simp [ctorTerm])
          (ctorTermOk hi) (ctorTermOk hj)
        split at h
        next hd =>
          have hn : i ≠ j := by intro he; subst j; simp at hd
          cases h
          have hs : SpineCmp (ctorTerm s d i) (ctorTerm s d j) true := by
            simpa [ctorTerm, hn] using start
          exact finish (clashSpines hs (by simp [ctorTerm]) (by simp [ctorTerm]) (by simp [ctorTerm])
            (by simp [ctorTerm]) (Spine.head.fold _) (Spine.head.fold _))
        next hs =>
          have he : i = j := by by_contra hne; exact hs (by simp [hne])
          subst j
          split at h
          next hl =>
            have hlen : as.attach.toList.length = bs.toList.length := by simpa using (beq_iff_eq.mp hl)
            have zero : SpineCmp (ctorTerm s d i) (ctorTerm s d i) false := by simpa using start
            have out := foldCompare (fun x y => clashWith? leaf x.1 y) (fun x y v he => clashWith_sound hlf x.1 y v he)
              as.attach.toList bs.toList hlen zero h
            exact finish (by simpa only [Array.toList_attach, List.attachWith_map_val] using out)
          next => cases h
      next => cases h
    · rename_i x xs y ys
      cases hty : (Node.app (.kind .TUPLE) ⟨[x, xs]⟩).typeHint with
      | none => simp [hty, bind, Option.bind] at h
      | some T =>
        cases T <;> simp only [hty, bind, Option.bind] at h
        all_goals try contradiction
        rename_i f fs
        split at h
        next hh =>
          simp only [Bool.and_eq_true_iff, bne, Bool.not_eq_true'] at hh
          have htype := typeOf (beq_iff_eq.mp hh.1 : varTy (.tuple f fs) = some (mkNode .TUPLE #[x, xs]).smtTypeF)
          have body : SpineCmp (eoApp2 .tuple x.toEo xs.toEo) (eoApp2 .tuple y.toEo ys.toEo) v := by
            have start : SpineCmp (.UOp .tuple) (.UOp .tuple) false := by
              simpa using baseCmp (by simp) (by simp) (by simp) (by simp) tupleCtorOk tupleCtorOk
            obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
            have hx := extendCmp start (fun _ => clashWith_sound hlf x y q hq)
            cases q
            · exact extendCmp hx (fun _ => clashWith_sound hlf xs ys v hr)
            · cases hr
              exact extendCmp (q := false) hx (by simp)
          change compareTerms (mkNode .TUPLE #[x, xs]).toEo (mkNode .TUPLE #[y, ys]).toEo = _
          rw [tupleEo] at htype
          rw [TypeNode.toEo] at htype
          rw [tupleEo, tupleEo]
          exact resultCmp body (by simp [eoApp2]) (by simp [eoApp2]) htype
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        next => cases h
    · exact hlf _ _ _ h
termination_by sizeOf a
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem x.2; simp_all [Node.app.sizeOf_spec]; omega)
    | (simp_all [Node.app.sizeOf_spec]; omega)

theorem clashSound [LogosFacts] (a b : Node) (v : Bool) (h : clash? a b = some v) :
    compareTerms a.toEo b.toEo = .Boolean v :=
  clashWith_sound (leaf := opaqueComparison) (fun _ _ _ => opaqueComparison_sound) a b v h

theorem consClash_step [LogosFacts] {n m : Node} (h : shapeOk .consClash n m = true) :
    __eo_prog_dt_cons_eq_clash (eqFormula n m) = eqFormula n m := by
  change consClashOk n m = true at h
  unfold consClashOk at h
  split at h
  · rename_i a b
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    have he := clashSound a b true h
    change __eo_prog_dt_cons_eq_clash (eqFormula (eqNode a b) mkFalse) = _
    rw [eqFormula, Template.toEo_eq, eqFormula, mkFalse, Node.toEo, Const.toEo]
    simp only [eoApp2, __eo_prog_dt_cons_eq_clash.eq_1]
    unfold compareTerms at he
    rw [he, requires_true]
    rw [eqFormula, show (app (.kind .EQUAL) ⟨[a, b]⟩ : Node) = eqNode a b from rfl, Template.toEo_eq,
      eqFormula, Node.toEo, Const.toEo]
    rfl
  · cases h

end Telos.DtRewrite
