import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Theory.Arith.NumericList
import TelosProofs.Core.Congruence
import TelosProofs.Core.Step.Static
import TelosProofs.Core.Step.Semantic
import TelosProofs.Core.ChildTyping
import TelosProofs.Core.Step.Tri
import TelosProofs.Core.Step.Learn
import TelosProofs.Core.PremStep
import TelosProofs.Core.Theory.Arith.SumUb
import TelosProofs.Core.Theory.Strings.ContainsConcat
import TelosProofs.Core.Theory.Strings.ContainsSplitChar
import TelosProofs.Core.Theory.Strings.IndexofStrip
import TelosProofs.Core.Theory.Strings.LenUnify
import TelosProofs.Core.Theory.Strings.SeqEmpty
import TelosProofs.Core.Theory.Strings.SeqNe
import TelosProofs.Core.Theory.Strings.StrConcat
import TelosProofs.Core.Theory.Strings.SubstrConcatTail
import TelosProofs.Core.Theory.Strings.SubstrInclude

/-!
# Certified steps are equivalences

`Certified.equiv` combines the soundness of the node checks with congruence
and the equivalences supplied by certified premises. For CPC command lists,
`LogosFacts.checker_sound` gives the equivalence from `ProvesEq`.
-/

open Eo Smtm

namespace Telos

theorem forall₂_set {α : Type} {R : α → α → Prop} :
    ∀ (l : List α) (i : Nat) (x : α) (hi : i < l.length),
      (∀ y ∈ l, R y y) → R l[i] x → List.Forall₂ R l (l.set i x)
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | y :: l, 0, x, _, hrefl, hx => by
    simpa using List.Forall₂.cons hx (List.forall₂_same.2 fun z hz => hrefl z (by simp [hz]))
  | y :: l, i + 1, x, hi, hrefl, hx => by
    simp only [List.set_cons_succ]
    exact List.Forall₂.cons (hrefl y (by simp))
      (forall₂_set l i x (by simpa using hi) (fun z hz => hrefl z (by simp [hz])) (by simpa using hx))

theorem forall₂_of_getElem {R : Node → Node → Prop} {cs ds : Array Node}
    (hsize : cs.size = ds.size) (h : ∀ i (hi : i < cs.size), R cs[i] (ds[i]'(hsize ▸ hi))) :
    List.Forall₂ R cs.toList ds.toList := by
  rw [List.forall₂_iff_get]
  exact ⟨by simpa using hsize, fun i h₁ h₂ => by simpa using h i (by simpa using h₁)⟩

/-- The sides of a Boolean equation are well typed, of the same type. -/
theorem wellTyped_of_eq {a b : Node} (h : (Node.eqNode a b).smtTypeF = .Bool) :
    a.WellTyped ∧ b.WellTyped := by
  rw [Node.smtTypeF_eq, show (Node.eqNode a b).smtType = __smtx_typeof (__eo_to_smt (eqFormula a b)) by
    rw [← Template.toEo_eq]; rfl, Node.typeof_eqFormula, typeof_eq_eq_bool_iff] at h
  exact ⟨h.1, by unfold Node.WellTyped; rw [← h.2]; exact h.1⟩

private theorem eq_smt (a b : Node) :
    (Node.eqNode a b).toSmt = SmtTerm.eq a.toSmt b.toSmt := by
  unfold Node.toSmt Node.eqNode Node.mkNode
  rw [toEo_eqNode]
  rfl

private theorem member_eval (M : SmtModel) (x a : Node) :
    __smtx_model_eval M (SetsLemma.member x a).toSmt =
      __smtx_model_eval_set_member (__smtx_model_eval M x.toSmt) (__smtx_model_eval M a.toSmt) := by
  have he : (SetsLemma.member x a).toSmt = SmtTerm.set_member x.toSmt a.toSmt := by
    unfold Node.toSmt SetsLemma.member Node.mkNode
    rw [Template.toEo_spine2 (k := .SET_MEMBER) (op := .set_member) rfl]
    rfl
  rw [he, __smtx_model_eval.eq_def]

private theorem member_congr (v s t : SmtValue) (h : SmtValueRel s t) :
    __smtx_model_eval_set_member v s = __smtx_model_eval_set_member v t := by
  unfold SmtValueRel __smtx_model_eval_eq at h
  split at h
  · rfl
  · simp only [native_veq, SmtValue.Boolean.injEq, decide_eq_true_eq] at h
    rw [h]

section
variable [LogosFacts]

/-- Equal sets give the same membership result for every witness. -/
theorem setNe_equiv {a b x : Node} (ht : (Node.eqNode a b).smtTypeF = .Bool)
    (hp : (Node.eqNode (SetsLemma.member x a) (SetsLemma.member x b)).Equiv Node.mkFalse) :
    (Node.eqNode a b).Equiv Node.mkFalse := by
  rw [Node.smtTypeF_eq] at ht
  refine (Node.equiv_iff _ _).2 ⟨?_, ?_, fun M hM => ?_⟩
  · change (Node.eqNode a b).smtType ≠ .None
    rw [ht]
    simp
  · rw [toSmt_mkFalse, typeof_false]
    exact ht
  · have h := ((Node.equiv_iff _ _).1 hp).2.2 M hM
    rw [eq_smt, model_eval_eq_eq, member_eval, member_eval, toSmt_mkFalse, eval_false] at h
    rw [eq_smt, model_eval_eq_eq, toSmt_mkFalse, eval_false]
    obtain ⟨v, hv⟩ := eval_eq_boolean (__smtx_model_eval M a.toSmt) (__smtx_model_eval M b.toSmt)
    rw [hv]
    cases v
    · exact LogosFacts.value_rel_refl _
    · rw [member_congr _ _ _ hv] at h
      have he := LogosFacts.value_rel_refl
        (__smtx_model_eval_set_member (__smtx_model_eval M x.toSmt) (__smtx_model_eval M b.toSmt))
      unfold SmtValueRel at he
      rw [he] at h
      simp [SmtValueRel, __smtx_model_eval_eq, native_veq] at h

/-- **A conjunct of a valid lemma is valid**: if `true` is equivalent to
`(and cs)`, it is to each `cs[j]` (CPC's `true_elim` and `and_elim`). -/
theorem true_conjunct_equiv {cs : Array Node} (j : Nat) (hj : j < cs.size)
    (h : Node.mkTrue.Equiv (.app (.kind .AND) cs)) : Node.mkTrue.Equiv cs[j] := by
  have hwa : (Node.app (.kind .AND) cs).WellTyped := h.wellTyped_right
  have h2 := nary_size (Or.inl rfl) hwa
  have hab := and_smtType_bool cs hwa
  have hcb := (and_bool_iff cs h2).1 hab
  obtain ⟨hwt, -, hev⟩ := (Node.equiv_iff _ _).1 h
  refine (Node.equiv_iff _ _).2 ⟨hwt, ?_, fun M hM => ?_⟩
  · rw [toSmt_mkTrue, typeof_true]; exact (hcb j hj).symm
  · have hr := hev M hM
    obtain ⟨b, hb⟩ := LogosFacts.eval_bool M _ hM hab
    rw [toSmt_mkTrue, eval_true] at hr ⊢
    rw [hb] at hr
    have hbt : b = true := by
      cases b
      · simp [SmtValueRel, __smtx_model_eval_eq, native_veq] at hr
      · rfl
    subst hbt
    have hc := ((and_true_iff cs h2 M hM hcb).1 hb) j hj
    unfold TrueIn at hc
    rw [show cs[j].toSmt = __eo_to_smt cs[j].toEo from rfl, hc]
    exact LogosFacts.value_rel_refl _

/-- **An equation that is a valid lemma is an equivalence**: if `true` is
equivalent to `(= a b)`, `a` is to `b` (CPC's `symm` and `true_elim`). -/
theorem true_eq_equiv {a b : Node} (h : Node.mkTrue.Equiv (Node.eqNode a b)) : a.Equiv b := by
  have hE := eq_smt a b
  obtain ⟨-, hty, hev⟩ := (Node.equiv_iff _ _).1 h
  rw [toSmt_mkTrue, typeof_true, hE, typeof_eq_eq, eq_comm, typeof_eq_eq_bool_iff] at hty
  refine (Node.equiv_iff _ _).2 ⟨hty.1, hty.2, fun M hM => ?_⟩
  have hr := hev M hM
  have hb : __smtx_typeof (SmtTerm.eq a.toSmt b.toSmt) = SmtType.Bool := by
    rw [typeof_eq_eq, typeof_eq_eq_bool_iff]; exact hty
  obtain ⟨c, hc⟩ := LogosFacts.eval_bool M _ hM hb
  rw [toSmt_mkTrue, eval_true, hE, hc] at hr
  rw [model_eval_eq_eq] at hc
  unfold SmtValueRel; rw [hc]
  cases c
  · simp [SmtValueRel, __smtx_model_eval_eq, native_veq] at hr
  · rfl

theorem ProvesEq.equiv {cs : CCmdList} {n m : Node} (h : ProvesEq cs n m) : n.Equiv m := by
  rw [Node.equiv_iff_termEquiv]
  exact LogosFacts.checker_sound cs _ h.1 h.2.1 h.2.2

/-- **Certified rewrites are equivalences.** -/
theorem Certified.equiv {n m : Node} (h : Certified n m) (hn : n.WellTyped) : n.Equiv m := by
  induction h with
  | refl n => exact Node.Equiv.refl n hn
  | symm ht _ _ ihc ih =>
    have hwt := Node.checkedType_wellTyped ht
    exact (ihc hwt).symm.trans (ih hwt)
  | @congrArg op cs m i c' hi hop hwt' _ _ ihc ih =>
    have hwt := hwt'.elim (fun hc => ChildTyping.children_wellTyped hc hn) Node.allChecked_sound
    have hci : cs[i].Equiv c' := ihc (hwt _ (Array.getElem_mem_toList hi))
    have hch : List.Forall₂ Node.Equiv cs.toList (cs.set i c').toList := by
      rw [Array.toList_set]
      exact forall₂_set _ i c' (by simpa using hi)
        (fun y hy => Node.Equiv.refl y (hwt y hy)) (by simpa using hci)
    have h₁ := Node.Equiv.congr (op.isChildCongruent_eq ▸ hop) hn hch
    exact h₁.trans (ih h₁.wellTyped_right)
  | @congr op cs ds m hsize hop hwt' _ _ ihc ih =>
    have hwt := hwt'.elim (fun hc => ChildTyping.children_wellTyped hc hn) Node.allChecked_sound
    have hch : List.Forall₂ Node.Equiv cs.toList ds.toList :=
      forall₂_of_getElem hsize fun i hi => ihc i hi (hwt _ (Array.getElem_mem_toList hi))
    have h₁ := Node.Equiv.congr (op.isChildCongruent_eq ▸ hop) hn hch
    exact h₁.trans (ih h₁.wellTyped_right)
  | static p h _ ih =>
    have h₁ := ProvesEq.equiv (StaticProc.provesEq p _ _ h)
    exact h₁.trans (ih h₁.wellTyped_right)
  | @semantic n k m p h _ ih =>
    have h₁ := SemProc.equiv p n k h hn
    exact h₁.trans (ih h₁.wellTyped_right)
  | @tri n k m P h _ _ ihrws ih =>
    obtain ⟨cs, ds, rfl, rfl⟩ := TriPlan.ok_shape h
    have h₁ := tri_equiv P cs ds h (fun r hr hw => ihrws r hr hw) hn
    exact h₁.trans (ih h₁.wellTyped_right)
  | @prem n k m r args ps h _ _ _ iha ihb ih =>
    have hps : ∀ p ∈ ps.map (fun p => (p.1, p.2.1)), p.1.Equiv p.2 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < ps.length := by simpa using hi
      have hwt := wellTyped_of_eq (Node.checked_bool (h.2.2 _ hp))
      simp only [List.getElem_map] at hwt ⊢
      exact (iha i hi' hwt.1).trans (ihb i hi' hwt.2).symm
    have h₁ := TRule.premOk_equiv h hps
    exact h₁.trans (ih h₁.wellTyped_right)
  | containsConcat c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | containsSplitChar c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | substrConcatTail c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | seqEmpty c hc _ _ ihp ih =>
    have h₁ := c.equiv hc fun p hp => ihp p hp (Node.checkedType_wellTyped (hc.2.2.2 _ hp))
    exact h₁.trans (ih h₁.wellTyped_right)
  | numericList c hc _ _ ihp ih =>
    have h₁ := c.equiv hc fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ihp i hi (Node.allChecked_sound hc.2.2 _ (List.mem_map_of_mem hp))
    exact h₁.trans (ih h₁.wellTyped_right)
  | strConcat c hc _ _ ihp ih =>
    have h₁ := c.equiv hc fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ihp i hi (Node.allChecked_sound hc.2.2 _ (List.mem_map_of_mem hp))
    exact h₁.trans (ih h₁.wellTyped_right)
  | substrInclude c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | reConstElim c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | reInterConflict c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | reConcatNullable c hc _ _ ihp ih =>
    have h₁ := c.equiv hc (ihp (c.premise_wellTyped hc))
    exact h₁.trans (ih h₁.wellTyped_right)
  | indexofStrip c hc _ _ _ _ _ ihe ihn ihb ihp ih =>
    have h₁ := c.equiv hc ihe ihn ihb ihp
    exact h₁.trans (ih h₁.wellTyped_right)
  | lenUnify c hc _ _ _ _ ihg ihz ihk ih =>
    have h₁ := c.equiv hc ihg ihz ihk
    exact h₁.trans (ih h₁.wellTyped_right)
  | @andElim cs m j hj _ _ ihc ih =>
    have h₁ := true_conjunct_equiv j hj (ihc hn)
    exact h₁.trans (ih h₁.wellTyped_right)
  | @ofEq a b m _ _ ihc ih =>
    have ht : Node.mkTrue.WellTyped := by
      show __smtx_typeof Node.mkTrue.toSmt ≠ _
      rw [toSmt_mkTrue, typeof_true]; simp
    have h₁ := true_eq_equiv (ihc ht)
    exact h₁.trans (ih h₁.wellTyped_right)
  | setNe x ht hp _ _ ihp ih =>
    have h₁ := setNe_equiv (Node.checked_bool ht) (ihp (Node.checkedType_wellTyped hp))
    exact h₁.trans (ih h₁.wellTyped_right)
  | seqNe ht he hp _ _ ihp ih =>
    have ht := Node.checked_bool ht
    obtain ⟨ha, hb⟩ := wellTyped_of_eq ht
    have h₁ := SeqNe.equiv ht ha hb he (ihp (Node.checkedType_wellTyped hp))
    exact h₁.trans (ih h₁.wellTyped_right)
  | arithSum s h _ _ _ ihl ihr ih =>
    have ht := h
    simp only [ArithSum.check, Bool.and_eq_true, Node.allCheckedBool_eq, List.all_cons] at ht
    have hl := Node.checkedBool_sound ht.2.1
    have hr := Node.checkedBool_sound ht.2.2.1
    have h₁ := ArithSum.equiv h (ihl (by simp [Node.WellTyped, hl]))
      (ihr (by simp [Node.WellTyped, hr]))
    exact h₁.trans (ih h₁.wellTyped_right)
  | @congrBody k vs body body' m pats hk hb _ _ ihb ih =>
    have hk' : k = .FORALL ∨ k = .EXISTS := by cases k <;> simp_all [Kind.isQuantifier]
    have h₁ := Node.Equiv.congr_binder hk' rfl hn (ihb (Node.checkedType_wellTyped hb))
    exact h₁.trans (ih h₁.wellTyped_right)

end

end Telos
