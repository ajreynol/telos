import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Step.StaticLearn
import TelosProofs.Core.Step.Tri
import TelosProofs.Core.Theory.Arith.ArithRed

/-! A diamond gives the same equality on either path. A bound shared by
both branches of a conditional holds regardless of its condition. -/

namespace Telos.StaticLearn

open Node Eo Smtm SmtEval ArithRedProof

private noncomputable abbrev val (M : SmtModel) (x : Node) := __smtx_model_eval M x.toSmt
private abbrev Holds (M : SmtModel) (x : Node) := val M x = SmtValue.Boolean true

private theorem andParts {M : SmtModel} {p q : Node} (h : Holds M (mkNode .AND #[p, q])) :
    Holds M p ∧ Holds M q := by
  have parts {a b : SmtValue} (e : __smtx_model_eval_and a b = .Boolean true) :
      a = .Boolean true ∧ b = .Boolean true := by
    cases a <;> try cases e
    cases b <;> simp_all [__smtx_model_eval_and, native_and]
  unfold Holds val Node.toSmt at h
  rw [toEo_and2] at h
  change __smtx_model_eval M (.and p.toSmt (.and q.toSmt (.Boolean true))) = _ at h
  rw [eval_and, eval_and] at h
  exact ⟨(parts h).1, (parts (parts h).2).1⟩

private theorem orParts {M : SmtModel} {p q : Node} (h : Holds M (mkNode .OR #[p, q])) :
    Holds M p ∨ Holds M q := by
  have parts {a b : SmtValue} (e : __smtx_model_eval_or a b = .Boolean true) :
      a = .Boolean true ∨ b = .Boolean true := by
    cases a <;> try cases e
    cases b <;> simp_all [__smtx_model_eval_or, native_or]
  have evalOr (a b : SmtTerm) : __smtx_model_eval M (.or a b) =
      __smtx_model_eval_or (__smtx_model_eval M a) (__smtx_model_eval M b) := by
    rw [__smtx_model_eval.eq_def]
  unfold Holds val Node.toSmt mkNode at h
  rw [Node.toEo_app] at h
  change __smtx_model_eval M (.or p.toSmt (.or q.toSmt (.Boolean false))) = _ at h
  rw [evalOr, evalOr, eval_false] at h
  rcases parts h with hp | hq
  · exact .inl hp
  · exact .inr ((parts hq).resolve_right (by simp))

private theorem holdsEq [LogosFacts] (M : SmtModel) (a b : Node) :
    Holds M (eqNode a b) ↔ SmtValueRel (val M a) (val M b) := by
  unfold Holds val Node.toSmt
  rw [toEo_eqN]
  exact trueIn_mkEq_iff M a.toEo b.toEo

private theorem path [LogosFacts] {M : SmtModel} {p x y : Node}
    (h : endpoints? p = some (x, y)) (hp : Holds M p) : SmtValueRel (val M x) (val M y) := by
  unfold endpoints? at h
  split at h
  · rename_i a b c d
    obtain ⟨h₁, h₂⟩ := andParts hp
    have hab := (holdsEq M a b).1 h₁
    have hcd := (holdsEq M c d).1 h₂
    simp only [beq_iff_eq] at h
    split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> try cases h
    all_goals subst_vars
    · exact LogosFacts.value_rel_trans _ _ _ (LogosFacts.value_rel_symm _ _ hab) hcd
    · exact LogosFacts.value_rel_trans _ _ _ (LogosFacts.value_rel_symm _ _ hab)
        (LogosFacts.value_rel_symm _ _ hcd)
    · exact LogosFacts.value_rel_trans _ _ _ hab hcd
    · exact LogosFacts.value_rel_trans _ _ _ hab (LogosFacts.value_rel_symm _ _ hcd)
  · cases h

private theorem diamond [LogosFacts] {M : SmtModel} {a b : Node}
    (h : diamond? a = some b) (ha : Holds M a) : Holds M b := by
  unfold diamond? at h
  split at h
  · rename_i p q
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨u, v⟩, hp, ⟨w, z⟩, hq, h⟩ := h
    dsimp only at h
    split at h
    next he =>
      obtain rfl := Option.some.inj h
      apply (holdsEq _ _ _).2
      rcases orParts ha with hl | hr
      · exact path hp hl
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact path hq hr
        · exact LogosFacts.value_rel_symm _ _ (path hq hr)
    next => cases h
  · cases h

private abbrev LeV (a b : SmtValue) := __smtx_model_eval_leq a b = SmtValue.Boolean true

private theorem trans {a b c : SmtValue} (h : LeV a b) (g : LeV b c) : LeV a c := by
  cases b <;> try cases g
  all_goals
    cases a <;> try cases h
    cases c <;> try cases g
    simp only [LeV, __smtx_model_eval_leq, SmtValue.Boolean.injEq, native_zleq, native_rleq,
      decide_eq_true_eq] at h g ⊢
    exact le_trans h g

private theorem numeral (M : SmtModel) {x y : Node} (h : le x y = true) :
    LeV (val M x) (val M y) := by
  unfold le at h
  split at h
  · simp only [LeV, val, Node.toSmt, Node.toEo, Const.toEo, __eo_to_smt]
    rw [__smtx_model_eval.eq_def, __smtx_model_eval.eq_def]
    exact congrArg SmtValue.Boolean h
  · simp only [LeV, val, Node.toSmt, Node.toEo, Const.toEo, __eo_to_smt]
    rw [__smtx_model_eval.eq_def, __smtx_model_eval.eq_def]
    simp only [__smtx_model_eval_leq, native_rleq, native_rat_to_real, SmtValue.Boolean.injEq]
    apply decide_eq_true
    exact_mod_cast of_decide_eq_true h
  · cases h

private def Bound (lower : Bool) (x m : SmtValue) : Prop :=
  if lower then LeV m x else LeV x m

private theorem comparison (M : SmtModel) (lower : Bool) (x m : Node) :
    Holds M (mkNode (if lower then .GEQ else .LEQ) #[x, m]) ↔ Bound lower (val M x) (val M m) := by
  unfold Holds val Node.toSmt
  cases lower
  · rw [ite_eq_right (by decide), toEo_k2 rfl]
    change __smtx_model_eval M (.leq x.toSmt m.toSmt) = _ ↔ _
    rw [__smtx_model_eval.eq_def]
    rfl
  · rw [ite_eq_left rfl, toEo_k2 rfl]
    change __smtx_model_eval M (.geq x.toSmt m.toSmt) = _ ↔ _
    rw [__smtx_model_eval.eq_def]
    rfl

private theorem ofFits (M : SmtModel) {lower : Bool} {x m : Node} (h : fits lower x m) :
    Bound lower (val M x) (val M m) := by
  cases lower <;> exact numeral M h

private theorem ofFact {M : SmtModel} {lower : Bool} {x m a : Node}
    (h : fact lower x m a) (ha : Holds M a) : Bound lower (val M x) (val M m) := by
  unfold fact at h
  split at h
  · rename_i r b k
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := h
    have hb := (comparison M lower b k).1 ha
    have hw := ofFits M hk
    cases lower
    · exact trans hb hw
    · exact trans hw hb
  · cases h

private theorem ofBranch {M : SmtModel} {lower : Bool} {x m a : Node}
    (h : branch lower x m a) (ha : Holds M a) : Bound lower (val M x) (val M m) := by
  unfold branch at h
  rcases Bool.or_eq_true_iff.mp h with hn | hf
  · exact ofFits M hn
  split at hf
  · obtain ⟨hp, hq⟩ := andParts ha
    rcases Bool.or_eq_true_iff.mp hf with hl | hr
    · exact ofFact hl hp
    · exact ofFact hr hq
  · exact ofFact hf ha

private theorem ofBounds [LogosFacts] {M : SmtModel} (hM : model_wf M) {a b : Node}
    (h : bounds a b) (ha : Holds M a) : Holds M b := by
  unfold bounds at h
  split at h
  · rename_i r c x y m
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hr, hc⟩, hx⟩, hy⟩ := h
    let lower := r == Kind.GEQ
    have er : (if lower then Kind.GEQ else .LEQ) = r := by
      rcases hr with rfl | rfl <;> rfl
    have e : Holds M (mkNode (if lower then .GEQ else .LEQ) #[iteNode c x y, m]) := by
      apply (comparison M lower _ _).2
      have hc := Node.checkedBool_sound hc
      obtain ⟨v, hv⟩ := LogosFacts.eval_bool M c.toSmt hM hc
      have hi : val M (iteNode c x y) = __smtx_model_eval_ite (.Boolean v) (val M x) (val M y) := by
        unfold val Node.toSmt
        rw [toEo_iteN]
        change __smtx_model_eval M (.ite c.toSmt x.toSmt y.toSmt) = _
        rw [__smtx_model_eval.eq_def]
        change __smtx_model_eval_ite (__smtx_model_eval M c.toSmt) (val M x) (val M y) = _
        rw [hv]; rfl
      rw [hi]
      cases v
      · exact ofBranch hy ha
      · exact ofBranch hx ha
    rw [er] at e
    exact e
  · cases h

private theorem implication [LogosFacts] {M : SmtModel} (hM : model_wf M) {a b : Node}
    (ht : (mkNode .IMPLIES #[a, b]).smtType = .Bool)
    (h : Holds M a → Holds M b) : Holds M (mkNode .IMPLIES #[a, b]) := by
  have e : (mkNode .IMPLIES #[a, b]).toSmt = SmtTerm.imp a.toSmt b.toSmt := by
    unfold Node.toSmt
    rw [toEo_k2 rfl]; rfl
  unfold smtType at ht
  rw [e, __smtx_typeof.eq_def] at ht
  have ty : __smtx_typeof a.toSmt = .Bool ∧ __smtx_typeof b.toSmt = .Bool := by
    by_cases h₁ : __smtx_typeof a.toSmt = .Bool <;> by_cases h₂ : __smtx_typeof b.toSmt = .Bool <;>
      simp [native_ite, native_Teq, h₁, h₂] at ht ⊢
  obtain ⟨u, hu⟩ := LogosFacts.eval_bool M a.toSmt hM ty.1
  obtain ⟨v, hv⟩ := LogosFacts.eval_bool M b.toSmt hM ty.2
  unfold Holds val
  rw [e, __smtx_model_eval.eq_def]
  change __smtx_model_eval_imp (__smtx_model_eval M a.toSmt) (__smtx_model_eval M b.toSmt) = _
  rw [hu, hv]
  cases u
  · cases v <;> rfl
  · have he : SmtValue.Boolean v = .Boolean true := hv.symm.trans (h hu)
    rw [he]; rfl

theorem equiv [LogosFacts] {l : Node} (h : check l) : mkTrue.Equiv l := by
  unfold check at h
  obtain ⟨ht, h⟩ := Bool.and_eq_true_iff.mp h
  have ht := Node.checkedBool_sound ht
  refine (Node.equiv_iff _ _).2 ⟨?_, ?_, fun M hM => ?_⟩
  · simp [WellTyped, smtType, toSmt_mkTrue, typeof_true]
  · rw [toSmt_mkTrue, typeof_true]
    exact ht.symm
  have hl : Holds M l := by
    split at h
    · apply implication hM ht
      intro ha
      rcases Bool.or_eq_true_iff.mp h with hd | hb
      · exact diamond (eq_of_beq hd) ha
      · exact ofBounds hM hb ha
    · cases h
  unfold Holds val at hl
  rw [toSmt_mkTrue, eval_true, hl]
  exact LogosFacts.value_rel_refl _

end Telos.StaticLearn
