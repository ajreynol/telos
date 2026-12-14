import TelosProofs.Core.Step.Semantic
import TelosProofs.Core.DistinctCong
import TelosProofs.Core.Step.Tri
import Telos.Core.Step.Semantic

/-!
# `distinctElim` is an equivalence

The semantic step that stands for CPC's `distinct_elim`
(`Telos/Core/Step/Semantic.lean`): Logos translates `(distinct x₁ … xₙ)` as the
disequalities `(not (= xᵢ xⱼ))`, `i < j`, nested as
`(and (pairs x₁ rest) (distinct rest))` (`__eo_to_smt_distinct`), and
`blastDistinct` gives the same disequalities (`pairwiseDiseqs`), in a
conjunction (`andChain`) or alone. Both are `Bool` and true iff each
disequality is.

`distinctDup`, CPC's `distinct-false`, follows from the same translation: a
child that repeats gives a disequality of a term with itself, which is false
in every model, so the `distinct` is.
-/

open Eo Smtm SmtEval

namespace Telos

set_option linter.unusedSectionVars false
set_option linter.internalConstructors false

variable [LogosFacts]

/-! ## `distinctElim` -/

omit [LogosFacts] in
theorem toSmt_diseq (a b : Node) :
    (Node.notNode (Node.eqNode a b)).toSmt = SmtTerm.not (SmtTerm.eq a.toSmt b.toSmt) := by
  unfold Node.toSmt Node.notNode Node.eqNode Node.mkNode
  rw [toEo_notNode, toEo_eqNode]
  rfl

/-- The SMT terms of the disequalities of `ns`. -/
abbrev diseqAtoms (ns : List Node) : List SmtTerm := (pairwiseDiseqs ns).map Node.toSmt

omit [LogosFacts] in
theorem diseqAtoms_cons (y : Node) (ys : List Node) :
    diseqAtoms (y :: ys) =
      ys.map (fun z => SmtTerm.not (SmtTerm.eq y.toSmt z.toSmt)) ++ diseqAtoms ys := by
  simp [diseqAtoms, pairwiseDiseqs, List.map_append, List.map_map, Function.comp_def, toSmt_diseq]

/-- A `Bool` set of atoms, true in a model iff each of them is. -/
abbrev AllOf (t : SmtTerm) (as : List SmtTerm) : Prop :=
  (∀ a ∈ as, __smtx_typeof a = SmtType.Bool) ∧
  ∀ M, model_wf M →
    (__smtx_model_eval M t = SmtValue.Boolean true ↔ ∀ a ∈ as, __smtx_model_eval M a = SmtValue.Boolean true)

/-- `(and a b)` of `Bool` terms holds iff both hold. -/
theorem allOf_and {a b : SmtTerm} {as bs : List SmtTerm}
    (ha : __smtx_typeof a = SmtType.Bool) (hb : __smtx_typeof b = SmtType.Bool)
    (hA : AllOf a as) (hB : AllOf b bs) : AllOf (SmtTerm.and a b) (as ++ bs) := by
  refine ⟨fun x hx => ?_, fun M hM => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact hA.1 x hx
    · exact hB.1 x hx
  · obtain ⟨u, hu⟩ := LogosFacts.eval_bool M _ hM ha
    obtain ⟨v, hv⟩ := LogosFacts.eval_bool M _ hM hb
    have hA' := hA.2 M hM
    have hB' := hB.2 M hM
    rw [hu] at hA'
    rw [hv] at hB'
    rw [eval_and, hu, hv]
    simp only [__smtx_model_eval_and, native_and, SmtValue.Boolean.injEq, Bool.and_eq_true,
      List.mem_append]
    rw [SmtValue.Boolean.injEq] at hA' hB'
    rw [hA', hB']
    exact ⟨fun ⟨h₁, h₂⟩ x hx => hx.elim (h₁ x) (h₂ x), fun h => ⟨fun x hx => h x (.inl hx),
      fun x hx => h x (.inr hx)⟩⟩

/-- The nil of a well-typed list is `true` for `pairs` and `distinct`. -/
theorem nil_cases (x : Term) :
    (__eo_to_smt_distinct_pairs s (typedNil UserOp._at__at_TypedList_cons x) = SmtTerm.None ∧
      __eo_to_smt_distinct (typedNil UserOp._at__at_TypedList_cons x) = SmtTerm.None) ∨
    (__eo_to_smt_distinct_pairs s (typedNil UserOp._at__at_TypedList_cons x) = SmtTerm.Boolean true ∧
      __eo_to_smt_distinct (typedNil UserOp._at__at_TypedList_cons x) = SmtTerm.Boolean true) := by
  rcases typedNil_shape x with h | ⟨T, h⟩ <;> rw [h]
  · exact .inl ⟨by simp [__eo_to_smt_distinct_pairs], by simp [__eo_to_smt_distinct]⟩
  · exact .inr ⟨by simp [__eo_to_smt_distinct_pairs], by simp [__eo_to_smt_distinct]⟩

theorem allOf_true : AllOf (SmtTerm.Boolean true) [] :=
  ⟨by simp, fun M _ => by simp [eval_true]⟩

/-- The disequalities of `s` with the elements of a `Bool` `pairs`. -/
theorem pairs_allOf (x : Term) (s : SmtTerm) : ∀ ys : List Node,
    __smtx_typeof (__eo_to_smt_distinct_pairs s
      (TL (typedNil UserOp._at__at_TypedList_cons x) (ys.map Node.toEo))) = SmtType.Bool →
    AllOf (__eo_to_smt_distinct_pairs s (TL (typedNil UserOp._at__at_TypedList_cons x) (ys.map Node.toEo)))
      (ys.map fun z => SmtTerm.not (SmtTerm.eq s z.toSmt))
  | [], h => by
    simp only [List.map_nil, TL, eoRightAssocNil] at h ⊢
    rcases nil_cases (s := s) x with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;> rw [h₁] at h ⊢
    · exact absurd h (by rw [typeof_none]; simp)
    · exact allOf_true
  | y :: ys, h => by
    simp only [List.map_cons, TL, eoRightAssocNil, eoApp2, __eo_to_smt_distinct_pairs] at h ⊢
    have ⟨h₁, h₂⟩ := (typeof_and_bool _ _).1 h
    have ih := pairs_allOf x s ys h₂
    refine allOf_and (as := [_]) h₁ h₂ ⟨fun a ha => ?_, fun M _ => ?_⟩ ih
    · rw [List.mem_singleton] at ha; subst ha; exact h₁
    · simp only [List.mem_singleton, forall_eq]; rfl

/-- The disequalities of the elements of a `Bool` `distinct`. -/
theorem distinct_allOf (x : Term) : ∀ ns : List Node,
    __smtx_typeof (__eo_to_smt_distinct
      (TL (typedNil UserOp._at__at_TypedList_cons x) (ns.map Node.toEo))) = SmtType.Bool →
    AllOf (__eo_to_smt_distinct (TL (typedNil UserOp._at__at_TypedList_cons x) (ns.map Node.toEo)))
      (diseqAtoms ns)
  | [], h => by
    simp only [List.map_nil, TL, eoRightAssocNil] at h ⊢
    rcases nil_cases (s := SmtTerm.None) x with ⟨_, h₁⟩ | ⟨_, h₁⟩ <;> rw [h₁] at h ⊢
    · exact absurd h (by rw [typeof_none]; simp)
    · simpa [diseqAtoms, pairwiseDiseqs] using allOf_true
  | y :: ys, h => by
    simp only [List.map_cons, TL, eoRightAssocNil, eoApp2, __eo_to_smt_distinct] at h ⊢
    have ⟨h₁, h₂⟩ := (typeof_and_bool _ _).1 h
    rw [diseqAtoms_cons]
    exact allOf_and h₁ h₂ (pairs_allOf x _ ys h₁) (distinct_allOf x ys h₂)

omit [LogosFacts] in
theorem pairwiseDiseqs_ne_nil (cs : Array Node) (hsz : 2 ≤ cs.size) :
    pairwiseDiseqs cs.toList ≠ [] := by
  match h : cs.toList, hsz with
  | a :: b :: rest, _ => simp [pairwiseDiseqs]
  | [], hsz => simp [← Array.length_toList, h] at hsz
  | [_], hsz => simp [← Array.length_toList, h] at hsz

/-- A conjunction of `Bool` nodes (or the node itself) is `Bool`, and true iff
each of them is. -/
theorem conjOf_allOf : ∀ ds : List Node, ds ≠ [] →
    (∀ a ∈ ds.map Node.toSmt, __smtx_typeof a = SmtType.Bool) →
    (conjOf ds).smtType = SmtType.Bool ∧ AllOf (conjOf ds).toSmt (ds.map Node.toSmt)
  | [], h, _ => absurd rfl h
  | [d], _, hb => by
    have hdb : __smtx_typeof d.toSmt = SmtType.Bool := hb d.toSmt (by simp)
    show d.smtType = SmtType.Bool ∧ AllOf d.toSmt [d.toSmt]
    exact ⟨hdb, ⟨hb, fun M _ => by simp⟩⟩
  | d :: e :: rest, _, hb => by
    have hlen : 2 ≤ (d :: e :: rest).toArray.size := by simp
    have hT : ∀ x ∈ (d :: e :: rest).map Node.toEo, __smtx_typeof (__eo_to_smt x) = SmtType.Bool := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact hb _ (List.mem_map_of_mem hc)
    have hc : conjOf (d :: e :: rest) = Node.mkNode .AND (d :: e :: rest).toArray := rfl
    rw [hc]
    refine ⟨?_, hb, fun M hM => ?_⟩
    · unfold Node.smtType Node.toSmt Node.mkNode
      rw [toEo_and _ hlen, typeof_andChain]
      simpa using hT
    · unfold Node.toSmt Node.mkNode
      rw [toEo_and _ hlen, eval_andChain M hM _ (by simpa using hT)]
      simp

omit [LogosFacts] in
theorem toSmt_distinct (cs : Array Node) (hsz : 2 ≤ cs.size) :
    (Node.app (.kind .DISTINCT) cs).toSmt =
      native_ite (native_Teq (__eo_to_smt_typed_list_elem_type
          (TL (typedNil UserOp._at__at_TypedList_cons ((cs.toList.map Node.toEo).headD Term.Stuck))
            (cs.toList.map Node.toEo))) SmtType.None) SmtTerm.None
        (__eo_to_smt_distinct (TL (typedNil UserOp._at__at_TypedList_cons
          ((cs.toList.map Node.toEo).headD Term.Stuck)) (cs.toList.map Node.toEo))) := by
  have hl : 2 ≤ (cs.toList.map Node.toEo).length := by simpa using hsz
  unfold Node.toSmt
  rw [Node.toEo_app]
  simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, hl, ↓reduceIte, eoApp1]
  rfl

/-- **`distinctElim` is an equivalence.** -/
theorem SemProc.distinctElim_equiv (n m : Node) (h : SemProc.Ok .distinctElim n m)
    (hn : n.WellTyped) : n.Equiv m := by
  match n, h with
  | .app (.kind .DISTINCT) cs, ⟨hsz, hm⟩ =>
    subst hm
    have hT := toSmt_distinct cs hsz
    generalize ((cs.toList.map Node.toEo).headD Term.Stuck) = x at hT
    have hn' := hn
    unfold Node.WellTyped Node.smtType at hn'
    rw [hT] at hn'
    by_cases hc : __eo_to_smt_typed_list_elem_type
        (TL (typedNil UserOp._at__at_TypedList_cons x) (cs.toList.map Node.toEo)) = SmtType.None
    · simp [native_ite, native_Teq, hc, typeof_none] at hn'
    · simp only [native_ite, native_Teq, hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hT hn'
      -- the `distinct` is `Bool`: it is a conjunction
      have hdb : __smtx_typeof (__eo_to_smt_distinct
          (TL (typedNil UserOp._at__at_TypedList_cons x) (cs.toList.map Node.toEo))) = SmtType.Bool := by
        match hl : cs.toList, hsz with
        | a :: _ :: _, _ =>
          rw [hl] at hn'
          simp only [List.map_cons, TL, eoRightAssocNil, eoApp2, __eo_to_smt_distinct] at hn' ⊢
          exact (typeof_and_cases _ _).resolve_right hn'
        | [], hsz => simp [← Array.length_toList, hl] at hsz
        | [_], hsz => simp [← Array.length_toList, hl] at hsz
      have hA := distinct_allOf x cs.toList hdb
      have ⟨hmb, hB⟩ := conjOf_allOf _ (pairwiseDiseqs_ne_nil cs hsz) hA.1
      have hnb : (Node.app (.kind .DISTINCT) cs).smtType = SmtType.Bool := by
        unfold Node.smtType; rw [hT]; exact hdb
      refine (Node.equiv_iff _ _).2 ⟨hn, hnb.trans hmb.symm, fun M hM => ?_⟩
      obtain ⟨b, hb⟩ := LogosFacts.eval_bool M _ hM hdb
      obtain ⟨c, hc'⟩ := LogosFacts.eval_bool M _ hM hmb
      have e₁ := hA.2 M hM
      have e₂ := hB.2 M hM
      rw [hb, SmtValue.Boolean.injEq] at e₁
      rw [hc', SmtValue.Boolean.injEq] at e₂
      have hiff : b = true ↔ c = true := e₁.trans e₂.symm
      have : b = c := by
        cases b <;> cases c <;> simp at hiff ⊢
      rw [hT, hb, show blastDistinct cs = conjOf (pairwiseDiseqs cs.toList) from rfl, hc', this]
      exact LogosFacts.value_rel_refl _

/-! ## `distinctDup` -/

omit [LogosFacts] in
/-- A child that repeats gives the disequality of a node with itself. -/
theorem pairwiseDiseqs_dup : ∀ (l : List Node) (i j : Nat), i < j → j < l.length → l[i]? = l[j]? →
    ∃ x, Node.notNode (Node.eqNode x x) ∈ pairwiseDiseqs l
  | [], _, _, _, hj, _ => absurd hj (by simp)
  | _ :: _, _, 0, hij, _, _ => absurd hij (by omega)
  | y :: ys, 0, j + 1, _, _, he => by
    have hy : y ∈ ys := by
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at he
      exact List.mem_of_getElem? he.symm
    exact ⟨y, by simp only [pairwiseDiseqs, List.mem_append, List.mem_map]; exact .inl ⟨y, hy, rfl⟩⟩
  | y :: ys, i + 1, j + 1, hij, hj, he => by
    simp only [List.getElem?_cons_succ] at he
    obtain ⟨x, hx⟩ := pairwiseDiseqs_dup ys i j (by omega) (by simpa using hj) he
    exact ⟨x, by simp only [pairwiseDiseqs, List.mem_append]; exact .inr hx⟩

/-- The disequality of a term with itself is false in every model. -/
theorem eval_diseq_self (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.not (SmtTerm.eq a a)) = SmtValue.Boolean false := by
  rw [model_eval_not_eq, model_eval_eq_eq, eval_not_eq_false_iff]
  exact LogosFacts.value_rel_refl _

omit [LogosFacts] in
theorem toSmt_mkFalse : Node.mkFalse.toSmt = SmtTerm.Boolean false := by
  simp [Node.mkFalse, Node.toSmt, Node.toEo, Const.toEo]; rfl

/-- **`distinctDup` is an equivalence.** -/
theorem SemProc.distinctDup_equiv (i j : Nat) (n m : Node) (h : SemProc.Ok (.distinctDup i j) n m)
    (hn : n.WellTyped) : n.Equiv m := by
  match n, h with
  | .app (.kind .DISTINCT) cs, ⟨hij, hj, he, hm⟩ =>
    subst hm
    have hsz : 2 ≤ cs.size := by omega
    have hT := toSmt_distinct cs hsz
    generalize ((cs.toList.map Node.toEo).headD Term.Stuck) = x at hT
    have hn' := hn
    unfold Node.WellTyped Node.smtType at hn'
    rw [hT] at hn'
    by_cases hc : __eo_to_smt_typed_list_elem_type
        (TL (typedNil UserOp._at__at_TypedList_cons x) (cs.toList.map Node.toEo)) = SmtType.None
    · simp [native_ite, native_Teq, hc, typeof_none] at hn'
    · simp only [native_ite, native_Teq, hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hT hn'
      have hdb : __smtx_typeof (__eo_to_smt_distinct
          (TL (typedNil UserOp._at__at_TypedList_cons x) (cs.toList.map Node.toEo))) = SmtType.Bool := by
        match hl : cs.toList, hsz with
        | a :: _ :: _, _ =>
          rw [hl] at hn'
          simp only [List.map_cons, TL, eoRightAssocNil, eoApp2, __eo_to_smt_distinct] at hn' ⊢
          exact (typeof_and_cases _ _).resolve_right hn'
        | [], hsz => simp [← Array.length_toList, hl] at hsz
        | [_], hsz => simp [← Array.length_toList, hl] at hsz
      have hA := distinct_allOf x cs.toList hdb
      obtain ⟨y, hy⟩ := pairwiseDiseqs_dup cs.toList i j hij (by simpa using hj) (by simpa using he)
      have hnb : (Node.app (.kind .DISTINCT) cs).smtType = SmtType.Bool := by
        unfold Node.smtType; rw [hT]; exact hdb
      have hfb : Node.mkFalse.smtType = SmtType.Bool := by
        unfold Node.smtType; rw [show Node.mkFalse.toSmt = _ from toSmt_mkFalse]; exact typeof_false
      refine (Node.equiv_iff _ _).2 ⟨hn, hnb.trans hfb.symm, fun M hM => ?_⟩
      obtain ⟨b, hb⟩ := LogosFacts.eval_bool M _ hM hdb
      have e₁ := hA.2 M hM
      rw [hb, SmtValue.Boolean.injEq] at e₁
      have hbf : b = false := by
        cases b
        · rfl
        · exfalso
          have hyv := e₁.1 rfl _ (List.mem_map_of_mem hy)
          rw [toSmt_diseq, eval_diseq_self] at hyv
          simp at hyv
      rw [hT, hb, hbf, toSmt_mkFalse, eval_false]
      exact LogosFacts.value_rel_refl _

end Telos
