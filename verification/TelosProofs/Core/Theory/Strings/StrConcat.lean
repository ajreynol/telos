import Telos.Core.Theory.Strings.StrConcat
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Quantifiers.BinderList
import TelosProofs.Core.Congruence

/-! Certified facts about the selected string pieces are precisely the
premises requested by the five CPC concatenation rules. -/

open Eo Smtm SmtEval

namespace Telos.StrConcat

open Node Template AciProof QuantBinderProof
open LenConcat (lenNode toEo_len)

private abbrev tail (xs : List Node) := LenConcat.tail xs (.Seq .Char)

private theorem tail_tr {xs : List Node} (h : ∀ x ∈ xs, x.smtType = .Seq .Char) :
    eoHasSmtTranslation (tail xs) := by
  have ht : termTy (tail xs) = .Seq .Char :=
    LenConcat.tail_type_of_nil (termTy_string []) h
  show termTy _ ≠ .None
  rw [ht]; simp

private theorem catEo {xs : List Node} (hl : 2 ≤ xs.length)
    (ht : ∀ x ∈ xs, x.smtType = .Seq .Char) : (cat xs).toEo = tail xs :=
  LenConcat.toEo_concat_list hl ht

private theorem pieceEo (xs : List Node) (s : Node) (ys : List Node) :
    __eo_list_concat (.UOp .str_concat) (tail xs)
      (.Apply (.Apply (.UOp .str_concat) s.toEo) (tail ys)) = tail (xs ++ s :: ys) :=
  LenConcat.append_tail .Char xs (s :: ys)

private theorem stoiEo (s : Node) : (stoi s).toEo = .Apply (.UOp .str_to_int) s.toEo :=
  toEo_spine1 rfl _

private theorem leqEo (s t : Node) :
    (leq s t).toEo = .Apply (.Apply (.UOp .str_leq) s.toEo) t.toEo :=
  toEo_spine2 rfl _ _

private theorem boolEo (b : Bool) : (Node.const (.boolean b)).toEo = .Boolean b := by
  rw [Node.toEo]; rfl

private theorem intEo (i : Int) : (Node.const (.integer i)).toEo = .Numeral i := by
  rw [Node.toEo]; rfl

private def rule : StrConcat → CRule
  | .toInt .. => .str_to_int_concat_neg_one
  | .base left .. => if left then .str_leq_concat_base_1 else .str_leq_concat_base_2
  | .compare v .. => if v then .str_leq_concat_true else .str_leq_concat_false

private def args : StrConcat → CArgList
  | .toInt xs s ys => argListT [tail xs, s.toEo, tail ys]
  | .base true a b xs => argListT [a.toEo, tail xs, b.toEo]
  | .base false a b ys => argListT [a.toEo, b.toEo, tail ys]
  | .compare _ pre a b xs ys => argListT [tail pre, a.toEo, b.toEo, tail xs, tail ys]

private def facts (c : StrConcat) := c.premises.map fun p => eqFormula p.1 p.2

private def StepOk (c : StrConcat) : Prop :=
  cmdTranslationOk (.step c.rule c.args (idxList c.premises.length)) ∧
  __eo_cmd_step_proven (provenState c.facts) c.rule c.args (idxList c.premises.length) =
    eqFormula c.lhs c.rhs

private theorem toInt_step {xs ys : List Node} {s : Node} (h : (toInt xs s ys).Shape) :
    (toInt xs s ys).StepOk := by
  simp only [Shape, Strings, smtTypeF_eq] at h
  have he := catEo h.1 h.2
  simp only [List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨_, hx, hs, hy⟩ := h
  have hsS := toEo_ne_stuck (a := s) (by simp [smtTypeF_eq, hs])
  refine ⟨cmdTranslationOk_of_args ⟨tail_tr hx, show s.WellTyped by simp [WellTyped, hs],
    tail_tr hy, trivial⟩, ?_⟩
  show __eo_prog_str_to_int_concat_neg_one (tail xs) s.toEo (tail ys)
    (.pf (eqFormula (stoi s) negOne)) (.pf (eqFormula (eqNode (lenNode s) (.const (.integer 0))) mkFalse)) =
    eqFormula (stoi (cat (xs ++ s :: ys))) negOne
  simp only [toEo_eq, eqFormula, eoApp2, toEo_len, stoiEo, negOne, intEo, mkFalse, boolEo, he]
  rw [__eo_prog_str_to_int_concat_neg_one.eq_4 _ _ _ _ _ (LenConcat.tail_ne _) hsS
    (LenConcat.tail_ne _), eo_eq_self hsS]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, pieceEo, mk_apply (by simp) (LenConcat.tail_ne _)]
  rfl

private theorem base_step {left : Bool} {xs : List Node} {a b : Node}
    (h : (base left a b xs).Shape) : (base left a b xs).StepOk := by
  simp only [Shape, Strings, smtTypeF_eq, List.forall_mem_cons] at h
  obtain ⟨hne, ha, hb, hx⟩ := h
  have haS := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hbS := toEo_ne_stuck (a := b) (by simp [smtTypeF_eq, hb])
  have ht : a.WellTyped := by simp [WellTyped, ha]
  have hu : b.WellTyped := by simp [WellTyped, hb]
  have hl (s : Node) : 2 ≤ (s :: xs).length := by
    cases xs with
    | nil => exact (hne rfl).elim
    | cons => simp
  cases left
  · refine ⟨cmdTranslationOk_of_args ⟨ht, hu, tail_tr hx, trivial⟩, ?_⟩
    show __eo_prog_str_leq_concat_base_2 a.toEo b.toEo (tail xs)
      (.pf (eqFormula (lenNode a) (lenNode b))) (.pf (eqFormula (eqNode a b) mkFalse)) =
      eqFormula (leq a (cat (b :: xs))) (leq a b)
    simp only [toEo_eq, eqFormula, eoApp2, toEo_len, mkFalse, boolEo, leqEo,
      catEo (hl b) (List.forall_mem_cons.mpr ⟨hb, hx⟩)]
    rw [__eo_prog_str_leq_concat_base_2.eq_4 _ _ _ _ _ _ _ haS hbS (LenConcat.tail_ne _),
      eo_eq_self haS, eo_eq_self hbS]
    rfl
  · refine ⟨cmdTranslationOk_of_args ⟨ht, tail_tr hx, hu, trivial⟩, ?_⟩
    show __eo_prog_str_leq_concat_base_1 a.toEo (tail xs) b.toEo
      (.pf (eqFormula (lenNode a) (lenNode b))) (.pf (eqFormula (eqNode a b) mkFalse)) =
      eqFormula (leq (cat (a :: xs)) b) (leq a b)
    simp only [toEo_eq, eqFormula, eoApp2, toEo_len, mkFalse, boolEo, leqEo,
      catEo (hl a) (List.forall_mem_cons.mpr ⟨ha, hx⟩)]
    rw [__eo_prog_str_leq_concat_base_1.eq_4 _ _ _ _ _ _ _ haS (LenConcat.tail_ne _) hbS,
      eo_eq_self haS, eo_eq_self hbS]
    rfl

private theorem compare_step {v : Bool} {pre xs ys : List Node} {a b : Node}
    (h : (compare v pre a b xs ys).Shape) : (compare v pre a b xs ys).StepOk := by
  simp only [Shape, Strings, smtTypeF_eq, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨hl, hr, ha, hb, ⟨hp, hx⟩, hy⟩ := h
  have he := catEo hl (List.forall_mem_append.mpr ⟨hp, List.forall_mem_cons.mpr ⟨ha, hx⟩⟩)
  have hf := catEo hr (List.forall_mem_append.mpr ⟨hp, List.forall_mem_cons.mpr ⟨hb, hy⟩⟩)
  have haS := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hbS := toEo_ne_stuck (a := b) (by simp [smtTypeF_eq, hb])
  have ht : a.WellTyped := by simp [WellTyped, ha]
  have hu : b.WellTyped := by simp [WellTyped, hb]
  refine ⟨cmdTranslationOk_of_args ⟨tail_tr hp, ht, hu, tail_tr hx, tail_tr hy, trivial⟩
    (by cases v <;> rfl), ?_⟩
  cases v
  · show __eo_prog_str_leq_concat_false (tail pre) a.toEo b.toEo (tail xs) (tail ys)
      (.pf (eqFormula (lenNode a) (lenNode b))) (.pf (eqFormula (leq a b) mkFalse)) =
      eqFormula (leq (cat (pre ++ a :: xs)) (cat (pre ++ b :: ys))) mkFalse
    simp only [eqFormula, eoApp2, toEo_len, mkFalse, boolEo, leqEo, he, hf]
    rw [__eo_prog_str_leq_concat_false.eq_6 _ _ _ _ _ _ _ _ _
      (LenConcat.tail_ne _) haS hbS (LenConcat.tail_ne _) (LenConcat.tail_ne _), eo_eq_self haS, eo_eq_self hbS]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true, pieceEo, pieceEo]
    simp (disch := first | exact LenConcat.tail_ne _ | simp) only [mk_apply]
  · show __eo_prog_str_leq_concat_true (tail pre) a.toEo b.toEo (tail xs) (tail ys)
      (.pf (eqFormula (lenNode a) (lenNode b))) (.pf (eqFormula (eqNode a b) mkFalse))
      (.pf (eqFormula (leq a b) mkTrue)) =
      eqFormula (leq (cat (pre ++ a :: xs)) (cat (pre ++ b :: ys))) mkTrue
    simp only [toEo_eq, eqFormula, eoApp2, toEo_len, mkTrue, mkFalse, boolEo, leqEo, he, hf]
    rw [__eo_prog_str_leq_concat_true.eq_6 _ _ _ _ _ _ _ _ _ _ _
      (LenConcat.tail_ne _) haS hbS (LenConcat.tail_ne _) (LenConcat.tail_ne _), eo_eq_self haS, eo_eq_self hbS]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true, pieceEo, pieceEo]
    simp (disch := first | exact LenConcat.tail_ne _ | simp) only [mk_apply]

theorem equiv [LogosFacts] {c : StrConcat} (h : c.Ok)
    (hp : ∀ p ∈ c.premises, p.1.Equiv p.2) : c.lhs.Equiv c.rhs := by
  have hs : c.StepOk := by
    cases c with
    | toInt => exact toInt_step h.1
    | base => exact base_step h.1
    | compare => exact compare_step h.1
  obtain ⟨htrans, hstep⟩ := hs
  have hv : ∀ p ∈ c.facts, Valid p := by
    simp only [facts, List.mem_map]
    rintro _ ⟨p, hm, rfl⟩
    exact (Node.equiv_iff_termEquiv _ _).mp (hp p hm)
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [← toEo_eq]
    exact (smtTypeF_eq _).symm.trans h.2.1
  have he := LogosFacts.step_sound _ _ _ _ hv htrans (by rw [hstep]; exact hbool)
  rw [hstep] at he
  exact (Node.equiv_iff_termEquiv _ _).mpr he

end Telos.StrConcat
