import Telos.Core.Theory.Strings.SeqEmpty
import TelosProofs.Core.Theory.Strings.ListRewrite
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! The sort passed to each polymorphic rule produces the empty sequence used on nodes. -/

open Eo Smtm SmtEval

namespace Telos.SeqEmpty

open Node Template AciProof ArithRedProof QuantBinderProof StrConcat

private def terms (c : SeqEmpty) :=
  argListT (c.args.map Node.toEo ++ [TypeNode.eoOfSmt c.s.smtType])

private def facts (c : SeqEmpty) :=
  c.premise.toList.map fun p => eqFormula p.1 p.2

private theorem translatable {c : SeqEmpty} (h : ∀ a ∈ c.args, a.WellTyped)
    (hsort : __eo_translatable_type (TypeNode.eoOfSmt c.s.smtType) = true) :
    cmdTranslationOk (.step c.template.rule.toCpc c.terms (idxList c.facts.length)) := by
  have ht (x : Node) (hx : x ∈ c.args) : __eo_translatable_term x.toEo = true :=
    (eo_translatable_term_eq_true _).mpr (h x hx)
  obtain ⟨s, empty, op⟩ := c
  cases op <;> simp only [args, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    simp_all [terms, args, template, TRule.rule, RuleId.toCpc, cmdTranslationOk, argListT, native_and_eq_true]

private theorem boolEo (b : Bool) : (Node.const (.boolean b)).toEo = .Boolean b := by
  rw [Node.toEo]; rfl

private theorem intEo (i : Int) : (Node.const (.integer i)).toEo = .Numeral i := by
  rw [Node.toEo]; rfl

private theorem step {c : SeqEmpty} {X : Term} (h : ∀ a ∈ c.args, a.WellTyped)
    (hs : TypeNode.eoOfSmt c.s.smtType = .Apply (.UOp .Seq) X)
    (he : __seq_empty (.Apply (.UOp .Seq) X) = c.empty.toEo) (hne : c.empty.toEo ≠ .Stuck) :
    __eo_cmd_step_proven (provenState c.facts) c.template.rule.toCpc c.terms (idxList c.facts.length) =
      eqFormula c.lhs c.rhs := by
  have ht (x : Node) (hx : x ∈ c.args) : x.toEo ≠ .Stuck :=
    toEo_ne_stuck (by rw [smtTypeF_eq]; exact h x hx)
  obtain ⟨s, empty, op⟩ := c
  cases op
  case' range i n =>
    change __eo_prog_str_substr_empty_range s.toEo i.toEo n.toEo
      (TypeNode.eoOfSmt s.smtType) (.pf (eqFormula (mkNode .GEQ #[zero, n]) mkTrue)) = _
  case' start i n =>
    change __eo_prog_str_substr_empty_start s.toEo i.toEo n.toEo
      (TypeNode.eoOfSmt s.smtType) (.pf (eqFormula (mkNode .GEQ #[i, LenConcat.lenNode s]) mkTrue)) = _
  case' negative i n =>
    change __eo_prog_str_substr_empty_start_neg s.toEo i.toEo n.toEo
      (TypeNode.eoOfSmt s.smtType) (.pf (eqFormula (mkNode .LT #[i, zero]) mkTrue)) = _
  case' nested i n j m =>
    change __eo_prog_str_substr_substr_start_geq_len s.toEo i.toEo n.toEo j.toEo m.toEo
      (TypeNode.eoOfSmt s.smtType) (.pf (eqFormula (mkNode .GEQ #[j, n]) mkTrue)) = _
  case' short i =>
    change __eo_prog_str_substr_char_start_eq_len s.toEo i.toEo
      (TypeNode.eoOfSmt s.smtType) (.pf (eqFormula (mkNode .GEQ #[one, LenConcat.lenNode s]) mkTrue)) = _
  case' containsChar t =>
    change __eo_prog_str_contains_char s.toEo t.toEo
      (TypeNode.eoOfSmt s.smtType) (.pf (eqFormula (LenConcat.lenNode s) one)) = _
  case' lenZero =>
    change __eo_prog_str_len_eq_zero_base s.toEo (TypeNode.eoOfSmt s.smtType) = _
  case' indexSelf i =>
    change __eo_prog_str_indexof_self s.toEo i.toEo (TypeNode.eoOfSmt s.smtType) = _
  all_goals
    simp only [args, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] at ht
    simp only [hs, lhs, rhs, eqFormula, eoApp2, toEo_eq, zero, one, intEo, mkTrue, boolEo, LenConcat.toEo_len,
      orNode, ScopedLemma.or2_toEo, substr, indexOf, contains,
      toEo_k2 (k := .GEQ) (op := .geq) rfl, toEo_k2 (k := .LT) (op := .lt) rfl,
      toEo_k2 (k := .STRING_CONTAINS) (op := .str_contains) rfl,
      toEo_k3 (k := .STRING_SUBSTR) (op := .str_substr) rfl,
      toEo_k3 (k := .STRING_INDEXOF) (op := .str_indexof) rfl]
    repeat obtain ⟨_, ht⟩ := ht
    simp (disch := solve | assumption | simp) only
      [__eo_prog_str_substr_empty_range.eq_4,
      __eo_prog_str_substr_empty_start.eq_4, __eo_prog_str_substr_empty_start_neg.eq_4,
      __eo_prog_str_substr_substr_start_geq_len.eq_6, __eo_prog_str_substr_char_start_eq_len.eq_3,
      __eo_prog_str_contains_char.eq_3, __eo_prog_str_len_eq_zero_base.eq_2, __eo_prog_str_indexof_self.eq_3,
      eo_eq_self, he, mk_apply, requires_true]
    all_goals rfl

theorem equiv [LogosFacts] {c : SeqEmpty} (h : c.Ok) (hp : ∀ p ∈ c.premise, p.1.Equiv p.2) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨hn, hb, ha, _⟩ := h
  obtain ⟨hn, hN, _⟩ := ConcatEq.nilFor_sound hn
  have hb := checkedBool_sound hb
  have ha := allChecked_sound ha
  obtain ⟨E, hs⟩ : ∃ E, c.s.smtType = .Seq E := by
    cases ht : c.s.smtType <;> simp [ht, ConcatEq.nilOf] at hn ⊢
  rw [hs] at hn hN
  obtain ⟨hsort, X, hX, he⟩ := (ConcatEq.nilFacts hn hN).sort hs hN
  have hstep := step ha (hs ▸ hX) he (toEo_ne_stuck (by rw [smtTypeF_eq, hN]; simp))
  have hv : ∀ p ∈ c.facts, Valid p := by
    simp only [facts, List.mem_map, Option.mem_toList]
    rintro _ ⟨p, hm, rfl⟩
    exact (Node.equiv_iff_termEquiv _ _).mp (hp p hm)
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by rw [← toEo_eq]; exact hb
  have hvalid := LogosFacts.step_sound _ _ _ _ hv (translatable ha hsort) (by rw [hstep]; exact hbool)
  rw [hstep] at hvalid
  exact (Node.equiv_iff_termEquiv _ _).mpr hvalid

end Telos.SeqEmpty
