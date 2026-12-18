import Telos.Core.Theory.Strings.StrConcat
import TelosProofs.Core.Theory.Strings.ListRewrite
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Quantifiers.BinderList
import TelosProofs.Core.Congruence

/-! Certified facts about the selected string pieces are precisely the
premises requested by the CPC concatenation rules. -/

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
  | .split .. => .str_contains_cnst_split_leq_one
  | .strip .. => .str_indexof_strip_char_pre
  | .indexFirst .. => .str_indexof_contains_pre
  | .replaceFirst .. => .str_replace_find_first_concat
  | .replacePrefix .. => .str_replace_prefix

private def args : StrConcat → CArgList
  | .toInt xs s ys => argListT [tail xs, s.toEo, tail ys]
  | .base true a b xs => argListT [a.toEo, tail xs, b.toEo]
  | .base false a b ys => argListT [a.toEo, b.toEo, tail ys]
  | .compare _ pre a b xs ys => argListT [tail pre, a.toEo, b.toEo, tail xs, tail ys]
  | .split a b xs s | .strip a b xs s | .replacePrefix a b xs s =>
    argListT [a.toEo, b.toEo, LenConcat.tail xs a.smtType, s.toEo]
  | .indexFirst a xs s i => argListT [a.toEo, LenConcat.tail xs a.smtType, s.toEo, i.toEo]
  | .replaceFirst a xs s r pre post =>
    argListT [a.toEo, LenConcat.tail xs a.smtType, s.toEo, r.toEo, pre.toEo, post.toEo]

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

open ArithRedProof
open LenConcat (concatOf tail_ne)

/-- The type of the empty terminator is needed even when the matched list is empty. -/
private theorem pieces [LogosFacts] {a b : Node} {xs : List Node}
    (h : LenConcat.checkTyped a b xs = true) :
    ∃ E, a.smtType = .Seq E ∧ b.smtType = .Seq E ∧
      termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E ∧ ∀ x ∈ xs, x.smtType = .Seq E := by
  obtain ⟨E, N, ha, hn, hN, hb, hx⟩ := LenConcat.checkTyped_sound h
  exact ⟨E, ha, hb, by rw [← (ConcatEq.nilFacts hn hN).toEo, termTy_toEo, hN], hx⟩

private theorem seqTr {t : Term} {E : SmtType} (h : termTy t = .Seq E) :
    eoHasSmtTranslation t := by
  show termTy t ≠ .None
  rw [h]; simp

private theorem seqNe {x : Node} {E : SmtType} (h : x.smtType = .Seq E) : x.toEo ≠ .Stuck :=
  toEo_ne_stuck (by simp [smtTypeF_eq, h])

private theorem catForm {a : Node} {E : SmtType} {xs : List Node} (ha : a.smtType = .Seq E)
    (hne : xs ≠ []) : (cat (a :: xs)).toEo =
      .Apply (.Apply (.UOp .str_concat) a.toEo) (LenConcat.tail xs (.Seq E)) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons => exact LenConcat.toEo_concat ha

private theorem catPair {a : Node} (b : Node) (xs : List Node) {E : SmtType} (ha : a.smtType = .Seq E) :
    (cat (a :: b :: xs)).toEo = .Apply (.Apply (.UOp .str_concat) a.toEo)
      (.Apply (.Apply (.UOp .str_concat) b.toEo) (LenConcat.tail xs (.Seq E))) :=
  LenConcat.toEo_concat ha

private theorem restNe {b : Node} {xs : List Node} {E : SmtType} (hb : b.smtType = .Seq E) :
    (concatOf b xs).toEo ≠ .Stuck := by
  cases xs with
  | nil => exact seqNe hb
  | cons c xs =>
    change (cat (b :: c :: xs)).toEo ≠ _
    rw [catPair c xs hb]; simp

private theorem single {b : Node} {E : SmtType} (xs : List Node) (hb : b.smtType = .Seq E) :
    __eo_list_singleton_elim (.UOp .str_concat) (.Apply (.Apply (.UOp .str_concat) b.toEo)
      (LenConcat.tail xs (.Seq E))) = (concatOf b xs).toEo := LenConcat.singleton hb

private theorem split_step [LogosFacts] {a b s : Node} {xs : List Node}
    (h : (split a b xs s).Shape) : (split a b xs s).StepOk := by
  obtain ⟨E, ha, hb, hn, hxs⟩ := pieces (a := a) (b := b) (xs := s :: xs) h
  obtain ⟨hs, hx⟩ := List.forall_mem_cons.mp hxs
  have ht := LenConcat.tail_type_of_nil hn hx
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hb, seqTr (by rw [ha]; exact ht), seqTr hs, trivial⟩, ?_⟩
  show __eo_prog_str_contains_cnst_split_leq_one a.toEo b.toEo (LenConcat.tail xs a.smtType) s.toEo
    (.pf (eqFormula (lenNode a) one)) (.pf (eqFormula (mkNode .LEQ #[lenNode s, one]) mkTrue)) =
      eqFormula (contains (cat (a :: b :: xs)) s) (orNode (eqNode a s) (contains (concatOf b xs) s))
  simp only [ha, eqFormula, orNode, ScopedLemma.or2_toEo, toEo_eq, eoApp2, toEo_len,
    one, intEo, mkTrue, boolEo, contains, toEo_k2 (op := .str_contains) (k := .STRING_CONTAINS) rfl,
    toEo_k2 (op := .leq) (k := .LEQ) rfl, catPair b xs ha]
  rw [__eo_prog_str_contains_cnst_split_leq_one.eq_5 _ _ _ _ _ _ (seqNe ha) (seqNe hb)
    (tail_ne _) (seqNe hs), eo_eq_self (seqNe ha), eo_eq_self (seqNe hs)]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, single xs hb]
  simp (disch := first | exact restNe hb | exact seqNe hs | simp) only [mk_apply]

private theorem strip_step [LogosFacts] {a b s : Node} {xs : List Node}
    (h : (strip a b xs s).Shape) : (strip a b xs s).StepOk := by
  obtain ⟨E, ha, hb, hn, hxs⟩ := pieces (a := a) (b := b) (xs := s :: xs) h
  obtain ⟨hs, hx⟩ := List.forall_mem_cons.mp hxs
  have ht := LenConcat.tail_type_of_nil hn hx
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hb, seqTr (by rw [ha]; exact ht), seqTr hs, trivial⟩, ?_⟩
  show __eo_prog_str_indexof_strip_char_pre a.toEo b.toEo (LenConcat.tail xs a.smtType) s.toEo
    (.pf (eqFormula (lenNode a) one))
    (.pf (eqFormula (mkNode .STRING_PREFIX #[s, cat (a :: b :: xs)]) mkFalse))
    (.pf (eqFormula (contains (cat (a :: b :: xs)) s) mkTrue)) =
      eqFormula (indexOf (cat (a :: b :: xs)) s zero) (add one (indexOf (concatOf b xs) s zero))
  have hplus : ∀ t, (add one t).toEo = .Apply (.Apply (.UOp .plus) one.toEo)
      (.Apply (.Apply (.UOp .plus) t.toEo) (.Numeral 0)) := fun _ =>
        LenConcat.toEo_add (a := one) (by rw [← termTy_toEo, one, intEo, termTy_numeral])
  simp only [eqFormula, hplus]
  simp only [ha, eoApp2, toEo_len, one, zero, intEo, mkTrue, mkFalse, boolEo,
    contains, indexOf, toEo_k2 (op := .str_contains) (k := .STRING_CONTAINS) rfl,
    toEo_k2 (op := .str_prefixof) (k := .STRING_PREFIX) rfl,
    toEo_k3 (op := .str_indexof) (k := .STRING_INDEXOF) rfl, catPair b xs ha]
  have htS := tail_ne xs (E := E)
  rw [__eo_prog_str_indexof_strip_char_pre.eq_5 _ _ _ _ _ _ _ _ _ _ _ _ _
    (seqNe ha) (seqNe hb) htS (seqNe hs)]
  simp only [eo_eq_self (seqNe ha), eo_eq_self (seqNe hb), eo_eq_self htS, eo_eq_self (seqNe hs)]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, single xs hb]
  simp (disch := first | exact restNe hb | exact seqNe hs | simp) only [mk_apply]

private theorem replacePrefix_step [LogosFacts] {a b r : Node} {xs : List Node}
    (h : (replacePrefix a b xs r).Shape) : (replacePrefix a b xs r).StepOk := by
  obtain ⟨E, ha, hb, hn, hxs⟩ := pieces (a := a) (b := b) (xs := r :: xs) h
  obtain ⟨hr, hx⟩ := List.forall_mem_cons.mp hxs
  have ht := LenConcat.tail_type_of_nil hn hx
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hb, seqTr (by rw [ha]; exact ht), seqTr hr, trivial⟩, ?_⟩
  show __eo_prog_str_replace_prefix a.toEo b.toEo (LenConcat.tail xs a.smtType) r.toEo =
    eqFormula (replace (cat (a :: b :: xs)) a r) (cat (r :: b :: xs))
  rw [ha, __eo_prog_str_replace_prefix.eq_5 _ _ _ _ (seqNe ha) (seqNe hb) (tail_ne _) (seqNe hr),
    eqFormula, replace, toEo_k3 (op := .str_replace) rfl, catPair b xs ha, catPair b xs hr]
  rfl

private theorem indexFirst_step [LogosFacts] {a s i : Node} {xs : List Node}
    (h : (indexFirst a xs s i).Shape) : (indexFirst a xs s i).StepOk := by
  simp only [Shape, smtTypeF_eq] at h
  obtain ⟨hne, hc, hi⟩ := h
  obtain ⟨E, ha, hs, hn, hx⟩ := pieces hc
  have ht := LenConcat.tail_type_of_nil hn hx
  have hiS := toEo_ne_stuck (a := i) (by simp [smtTypeF_eq, hi])
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr (by rw [ha]; exact ht), seqTr hs,
    show i.WellTyped by simp [WellTyped, hi], trivial⟩, ?_⟩
  show __eo_prog_str_indexof_contains_pre a.toEo (LenConcat.tail xs a.smtType) s.toEo i.toEo
    (.pf (eqFormula (mkNode .GT #[lenNode s, zero]) mkTrue))
    (.pf (eqFormula (contains (substr a i (lenNode a)) s) mkTrue)) =
      eqFormula (indexOf (cat (a :: xs)) s i) (indexOf a s i)
  simp only [ha, eqFormula, eoApp2, toEo_len, zero, intEo, mkTrue, boolEo, contains, indexOf, substr,
    toEo_k2 (op := .str_contains) (k := .STRING_CONTAINS) rfl, toEo_k2 (op := .gt) (k := .GT) rfl,
    toEo_k3 (op := .str_substr) (k := .STRING_SUBSTR) rfl,
    toEo_k3 (op := .str_indexof) (k := .STRING_INDEXOF) rfl, catForm ha hne]
  rw [__eo_prog_str_indexof_contains_pre.eq_5 _ _ _ _ _ _ _ _ _ (seqNe ha) (tail_ne _) (seqNe hs) hiS]
  simp only [eo_eq_self (seqNe ha), eo_eq_self (seqNe hs), eo_eq_self hiS]
  rfl

private theorem replaceFirst_step [LogosFacts] {a s r pre post : Node} {xs : List Node}
    (h : (replaceFirst a xs s r pre post).Shape) : (replaceFirst a xs s r pre post).StepOk := by
  simp only [Shape] at h
  obtain ⟨hne, hc⟩ := h
  obtain ⟨E, ha, hs, hn, hx⟩ := pieces hc
  simp only [List.forall_mem_cons] at hx
  obtain ⟨hr, hp, hq, hx⟩ := hx
  have ht := LenConcat.tail_type_of_nil hn hx
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr (by rw [ha]; exact ht), seqTr hs,
    seqTr hr, seqTr hp, seqTr hq, trivial⟩, ?_⟩
  show __eo_prog_str_replace_find_first_concat a.toEo (LenConcat.tail xs a.smtType) s.toEo r.toEo
    pre.toEo post.toEo (.pf (eqFormula (mkNode .GEQ #[indexOf a s zero, zero]) mkTrue))
    (.pf (eqFormula pre (beforeMatch a s))) (.pf (eqFormula post (afterMatch a s))) =
      eqFormula (replace (cat (a :: xs)) s r) (cat (pre :: r :: post :: xs))
  have hi : (indexOf a s zero).smtType = .Int := by
    show termTy (indexOf a s zero).toEo = _
    rw [indexOf, toEo_k3 (op := .str_indexof) rfl, termTy_str_indexof, termTy_toEo, termTy_toEo, ha, hs]
    simp [zero, intEo, termTy_numeral, __smtx_typeof_str_indexof, native_ite, native_Teq]
  have hplus : (add (indexOf a s zero) (lenNode s)).toEo =
      .Apply (.Apply (.UOp .plus) (indexOf a s zero).toEo)
        (.Apply (.Apply (.UOp .plus) (lenNode s).toEo) (.Numeral 0)) := LenConcat.toEo_add hi
  simp only [eqFormula, afterMatch, substr, toEo_k3 (k := .STRING_SUBSTR) (op := .str_substr) rfl, hplus]
  simp only [ha, eoApp2, toEo_len, beforeMatch, zero, intEo, mkTrue, boolEo, indexOf, substr, replace,
    toEo_k2 (op := .geq) (k := .GEQ) rfl, toEo_k3 (op := .str_replace) (k := .STRING_REPLACE) rfl,
    toEo_k3 (op := .str_substr) (k := .STRING_SUBSTR) rfl,
    toEo_k3 (op := .str_indexof) (k := .STRING_INDEXOF) rfl, catForm ha hne, catPair r (post :: xs) hp]
  rw [__eo_prog_str_replace_find_first_concat.eq_7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (seqNe ha) (tail_ne _) (seqNe hs) (seqNe hr) (seqNe hp) (seqNe hq)]
  simp only [eo_eq_self (seqNe ha), eo_eq_self (seqNe hs), eo_eq_self (seqNe hp), eo_eq_self (seqNe hq)]
  rfl

theorem equiv [LogosFacts] {c : StrConcat} (h : c.Ok)
    (hp : ∀ p ∈ c.premises, p.1.Equiv p.2) : c.lhs.Equiv c.rhs := by
  have hs : c.StepOk := by
    cases c with
    | toInt => exact toInt_step h.1
    | base => exact base_step h.1
    | compare => exact compare_step h.1
    | split => exact split_step h.1
    | strip => exact strip_step h.1
    | indexFirst => exact indexFirst_step h.1
    | replaceFirst => exact replaceFirst_step h.1
    | replacePrefix => exact replacePrefix_step h.1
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
