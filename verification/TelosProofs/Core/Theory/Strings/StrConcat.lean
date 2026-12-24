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
  | .unify rev .. => if rev then .str_concat_unify_rev else .str_concat_unify
  | .unifyBase rev .. => if rev then .str_concat_unify_base_rev else .str_concat_unify_base
  | .clash rev .. => if rev then .str_concat_clash_rev else .str_concat_clash
  | .clash2 rev .. => if rev then .str_concat_clash2_rev else .str_concat_clash2
  | .convertCase lower .. => if lower then .str_to_lower_concat else .str_to_upper_concat
  | .nthFirst .. => .seq_nth_concat_unit
  | .nthAfter .. => .seq_nth_concat_unit_gen
  | .updateFirst .. => .str_update_concat_fit0
  | .replacePrefixConcat .. => .str_replace_prefix_concat
  | .toInt .. => .str_to_int_concat_neg_one
  | .base left .. => if left then .str_leq_concat_base_1 else .str_leq_concat_base_2
  | .compare v .. => if v then .str_leq_concat_true else .str_leq_concat_false
  | .split .. => .str_contains_cnst_split_leq_one
  | .strip .. => .str_indexof_strip_char_pre
  | .indexFirst .. => .str_indexof_contains_pre
  | .indexTooLong rev .. => if rev then .str_indexof_len_oob2 else .str_indexof_len_oob
  | .replaceFirst .. => .str_replace_find_first_concat
  | .replacePrefix .. => .str_replace_prefix
  | .indexFind .. => .str_indexof_contains_concat_pre
  | .replaceFind .. => .str_replace_find_pre
  | .replaceOne .. => .str_replace_one_pre
  | .stripInt front .. =>
    if front then .str_contains_strip_from_int_pre else .str_contains_strip_from_int_post

private def args : StrConcat → CArgList
  | .unify _ s a xs b ys =>
    argListT [s.toEo, a.toEo, LenConcat.tail xs s.smtType, b.toEo, LenConcat.tail ys s.smtType]
  | .unifyBase _ s a xs _ =>
    argListT [s.toEo, a.toEo, LenConcat.tail xs s.smtType, TypeNode.eoOfSmt s.smtType]
  | .clash _ a xs b ys =>
    argListT [a.toEo, LenConcat.tail xs a.smtType, b.toEo, LenConcat.tail ys a.smtType]
  | .clash2 _ a b ys => argListT [a.toEo, b.toEo, LenConcat.tail ys a.smtType]
  | .convertCase _ a b xs => argListT [a.toEo, b.toEo, tail xs]
  | .nthFirst x b xs => argListT [x.toEo, LenConcat.tail (b :: xs) b.smtType]
  | .nthAfter a xs x ys i =>
    argListT [a.toEo, LenConcat.tail xs a.smtType, x.toEo, LenConcat.tail ys a.smtType, i.toEo]
  | .updateFirst a xs i r => argListT [a.toEo, LenConcat.tail xs a.smtType, i.toEo, r.toEo]
  | .replacePrefixConcat a xs ys r =>
    argListT [a.toEo, LenConcat.tail xs a.smtType, LenConcat.tail ys a.smtType, r.toEo]
  | .toInt xs s ys => argListT [tail xs, s.toEo, tail ys]
  | .base true a b xs => argListT [a.toEo, tail xs, b.toEo]
  | .base false a b ys => argListT [a.toEo, b.toEo, tail ys]
  | .compare _ pre a b xs ys => argListT [tail pre, a.toEo, b.toEo, tail xs, tail ys]
  | .split a b xs s | .strip a b xs s | .replacePrefix a b xs s =>
    argListT [a.toEo, b.toEo, LenConcat.tail xs a.smtType, s.toEo]
  | .indexFirst a xs s i => argListT [a.toEo, LenConcat.tail xs a.smtType, s.toEo, i.toEo]
  | .indexTooLong _ a b s xs i => argListT [a.toEo, b.toEo, s.toEo, LenConcat.tail xs a.smtType, i.toEo]
  | .replaceFirst a xs s r pre post =>
    argListT [a.toEo, LenConcat.tail xs a.smtType, s.toEo, r.toEo, pre.toEo, post.toEo]
  | .indexFind xs s b ys =>
    argListT [LenConcat.tail xs s.smtType, s.toEo, LenConcat.tail ys s.smtType, b.toEo]
  | .replaceFind xs s ys r =>
    argListT [s.toEo, r.toEo, LenConcat.tail xs s.smtType, LenConcat.tail ys s.smtType]
  | .replaceOne xs a ys u s r =>
    argListT [a.toEo, s.toEo, r.toEo, LenConcat.tail xs a.smtType, LenConcat.tail ys a.smtType, u.toEo]
  | .stripInt true i b xs s => argListT [i.toEo, b.toEo, tail xs, s.toEo]
  | .stripInt false i b xs s => argListT [tail xs, b.toEo, i.toEo, s.toEo]

private def facts (c : StrConcat) := c.premises.map fun p => eqFormula p.1 p.2

private def StepOk (c : StrConcat) : Prop :=
  cmdTranslationOk (.step c.rule c.args (idxList c.premises.length)) ∧
  __eo_cmd_step_proven (provenState c.facts) c.rule c.args (idxList c.premises.length) =
    eqFormula c.lhs c.rhs

private theorem strings_sound {xs : List Node} (h : Strings xs) :
    ∀ x ∈ xs, x.smtType = .Seq .Char := by
  intro x hx
  rw [← smtTypeF_eq]
  exact allCheckedAs_sound (t := .string) (ns := xs) h _ hx

private theorem toInt_step {xs ys : List Node} {s : Node} (h : (toInt xs s ys).Shape) :
    (toInt xs s ys).StepOk := by
  simp only [Shape] at h
  have h := And.intro h.1 (strings_sound h.2)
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
  obtain ⟨hne, hs⟩ := h
  have h := strings_sound hs
  simp only [List.forall_mem_cons] at h
  obtain ⟨ha, hb, hx⟩ := h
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
  obtain ⟨hl, hr, hs⟩ := h
  have h := strings_sound hs
  simp only [List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨ha, hb, ⟨hp, hx⟩, hy⟩ := h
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
    (h : LenConcat.check a b xs = true) :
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

private theorem changeCaseEo (lower : Bool) (s : Node) :
    (changeCase lower s).toEo = .Apply (.UOp (if lower then .str_to_lower else .str_to_upper)) s.toEo := by
  cases lower <;> exact toEo_spine1 rfl _

private theorem changeCaseTy (lower : Bool) {s : Node} (hs : s.smtType = .Seq .Char) :
    (changeCase lower s).smtType = .Seq .Char := by
  rw [← termTy_toEo, changeCaseEo]
  cases lower <;> simp [termTy_str_to_lower, termTy_str_to_upper, termTy_toEo, hs, native_ite, native_Teq]

private theorem convertCase_step {lower : Bool} {a b : Node} {xs : List Node}
    (h : (convertCase lower a b xs).Shape) : (convertCase lower a b xs).StepOk := by
  have h := strings_sound h
  simp only [List.forall_mem_cons] at h
  obtain ⟨ha, hb, hx⟩ := h
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hb, tail_tr hx, trivial⟩
    (by cases lower <;> rfl), ?_⟩
  have hc := catPair (changeCase lower (concatOf b xs)) [] (changeCaseTy lower ha)
  cases lower
  case' false =>
    show __eo_prog_str_to_upper_concat a.toEo b.toEo (tail xs) =
      eqFormula (changeCase false (cat (a :: b :: xs)))
        (cat [changeCase false a, changeCase false (concatOf b xs)])
    rw [__eo_prog_str_to_upper_concat.eq_4 _ _ _ (seqNe ha) (seqNe hb) (tail_ne _)]
  case' true =>
    show __eo_prog_str_to_lower_concat a.toEo b.toEo (tail xs) =
      eqFormula (changeCase true (cat (a :: b :: xs)))
        (cat [changeCase true a, changeCase true (concatOf b xs)])
    rw [__eo_prog_str_to_lower_concat.eq_4 _ _ _ (seqNe ha) (seqNe hb) (tail_ne _)]
  all_goals
    rw [single xs hb, mk_apply (by simp) (restNe hb), eqFormula, hc, changeCaseEo, catPair b xs ha,
      changeCaseEo, changeCaseEo]
    rfl

private theorem updateFirst_step [LogosFacts] {a i r : Node} {xs : List Node}
    (h : (updateFirst a xs i r).Shape) : (updateFirst a xs i r).StepOk := by
  obtain ⟨hne, hc, hi⟩ := h
  have hi : i.smtType = .Int := checkedType_sound hi
  obtain ⟨E, ha, hr, hn, hx⟩ := pieces hc
  have ht := LenConcat.tail_type_of_nil hn hx
  have hiS := toEo_ne_stuck (a := i) (by simp [smtTypeF_eq, hi])
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr (by rw [ha]; exact ht),
    show i.WellTyped by simp [WellTyped, hi], seqTr hr, trivial⟩, ?_⟩
  show __eo_prog_str_update_concat_fit0 a.toEo (LenConcat.tail xs a.smtType) i.toEo r.toEo
    (.pf (eqFormula i zero)) (.pf (eqFormula (lenNode a) (lenNode r))) =
      eqFormula (update (cat (a :: xs)) i r) (concatOf r xs)
  simp only [ha, eqFormula, eoApp2, zero, intEo, toEo_len, update,
    toEo_k3 (op := .str_update) (k := .STRING_UPDATE) rfl, catForm ha hne]
  rw [__eo_prog_str_update_concat_fit0.eq_5 _ _ _ _ _ _ _ (seqNe ha) (tail_ne _) hiS (seqNe hr),
    eo_eq_self hiS, eo_eq_self (seqNe ha), eo_eq_self (seqNe hr)]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, single xs hr, mk_apply (by simp) (restNe hr)]

private theorem replacePrefixConcat_step [LogosFacts] {a r : Node} {xs ys : List Node}
    (h : (replacePrefixConcat a xs ys r).Shape) : (replacePrefixConcat a xs ys r).StepOk := by
  obtain ⟨E, ha, hr, hn, hxy⟩ := pieces (a := a) (b := r) (xs := xs ++ ys) h.2
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have ht := LenConcat.tail_type_of_nil hn hx
  have hu := LenConcat.tail_type_of_nil hn hy
  have hne : xs ≠ [] := h.1
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr (by rw [ha]; exact ht),
    seqTr (by rw [ha]; exact hu), seqTr hr, trivial⟩, ?_⟩
  show __eo_prog_str_replace_prefix_concat a.toEo (LenConcat.tail xs a.smtType)
      (LenConcat.tail ys a.smtType) r.toEo =
    eqFormula (replace (cat (a :: (xs ++ ys))) (cat (a :: xs)) r) (concatOf r ys)
  rw [ha, __eo_prog_str_replace_prefix_concat.eq_5 _ _ _ _ (seqNe ha) (tail_ne _) (tail_ne _) (seqNe hr),
    LenConcat.append_tail, single ys hr, eqFormula, replace, toEo_k3 (op := .str_replace) rfl,
    catForm ha hne, catForm ha (by simp [hne])]
  simp (disch := first | exact tail_ne _ | exact seqNe hr | exact restNe hr | simp) only [mk_apply, eoApp2]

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
  obtain ⟨hne, hc, hi⟩ := h
  have hi : i.smtType = .Int := checkedType_sound hi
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

private theorem indexTooLong_step [LogosFacts] {rev : Bool} {a b s i : Node} {xs : List Node}
    (h : (indexTooLong rev a b s xs i).Shape) : (indexTooLong rev a b s xs i).StepOk := by
  obtain ⟨hc, hi⟩ := h
  have hi : i.smtType = .Int := checkedType_sound hi
  obtain ⟨E, ha, hb, hn, hxs⟩ := pieces hc
  obtain ⟨hs, hx⟩ := List.forall_mem_cons.mp hxs
  have ht := LenConcat.tail_type_of_nil hn hx
  have hiS := toEo_ne_stuck (a := i) (by simp [smtTypeF_eq, hi])
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hb, seqTr hs, seqTr (by rw [ha]; exact ht),
    show i.WellTyped by simp [WellTyped, hi], trivial⟩ (by cases rev <;> rfl), ?_⟩
  cases rev
  case' false =>
    show __eo_prog_str_indexof_len_oob a.toEo b.toEo s.toEo (LenConcat.tail xs a.smtType) i.toEo
      (.pf (eqFormula (lenNode a) (lenNode b))) (.pf (eqFormula (mkNode .GT #[lenNode s, zero]) mkTrue)) =
        eqFormula (indexOf a (cat (b :: s :: xs)) i) negOne
  case' true =>
    show __eo_prog_str_indexof_len_oob2 a.toEo b.toEo s.toEo (LenConcat.tail xs a.smtType) i.toEo
      (.pf (eqFormula (lenNode a) (lenNode b))) (.pf (eqFormula (mkNode .GT #[lenNode s, zero]) mkTrue)) =
        eqFormula (indexOf a (cat (s :: b :: xs)) i) negOne
  all_goals
    simp only [ha, eqFormula, eoApp2, toEo_len, zero, negOne, intEo, mkTrue, boolEo, indexOf,
      toEo_k2 (op := .gt) (k := .GT) rfl, toEo_k3 (op := .str_indexof) (k := .STRING_INDEXOF) rfl]
    first
      | rw [catPair s xs hb, __eo_prog_str_indexof_len_oob.eq_6 _ _ _ _ _ _ _ _
          (seqNe ha) (seqNe hb) (seqNe hs) (tail_ne _) hiS]
      | rw [catPair b xs hs, __eo_prog_str_indexof_len_oob2.eq_6 _ _ _ _ _ _ _ _
          (seqNe ha) (seqNe hb) (seqNe hs) (tail_ne _) hiS]
    rw [eo_eq_self (seqNe ha), eo_eq_self (seqNe hb), eo_eq_self (seqNe hs)]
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

open LenConcat (append_tail tail_type_of_nil)

private theorem aroundEo {a : Node} {xs ys : List Node} {E : SmtType}
    (ha : a.smtType = .Seq E) (hx : ∀ x ∈ xs, x.smtType = .Seq E) :
    __eo_list_singleton_elim (.UOp .str_concat) (LenConcat.tail (xs ++ a :: ys) (.Seq E)) =
      (around xs a ys).toEo := by
  cases xs with
  | nil => exact single ys ha
  | cons b xs =>
    have hb := hx b (by simp)
    have hne : xs ++ a :: ys ≠ [] := by simp
    have h := single (xs ++ a :: ys) hb
    cases he : xs ++ a :: ys with
    | nil => contradiction
    | cons c cs =>
      rw [he] at h
      simp only [around, List.cons_append, he]
      exact h

private theorem aroundTy {a : Node} {xs ys : List Node} {E : SmtType}
    (hn : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E)
    (ha : a.smtType = .Seq E) (hx : ∀ x ∈ xs, x.smtType = .Seq E)
    (hy : ∀ y ∈ ys, y.smtType = .Seq E) : (around xs a ys).smtType = .Seq E := by
  have ht : ∀ x ∈ xs ++ a :: ys, x.smtType = .Seq E :=
    List.forall_mem_append.mpr ⟨hx, List.forall_mem_cons.mpr ⟨ha, hy⟩⟩
  by_cases hl : 2 ≤ (xs ++ a :: ys).length
  · have he : around xs a ys = cat (xs ++ a :: ys) := by
      cases xs with
      | nil => cases ys with
        | nil => simp at hl
        | cons => rfl
      | cons => rfl
    rw [he, ← termTy_toEo, cat, LenConcat.toEo_concat_list hl ht]
    exact tail_type_of_nil hn ht
  · cases xs <;> cases ys <;> first | exact ha | simp at hl

private theorem replaceEo (a s r : Node) :
    (replace a s r).toEo = .Apply (.Apply (.Apply (.UOp .str_replace) a.toEo) s.toEo) r.toEo :=
  ScopedLemma.toEo_spine3 rfl _ _ _

private theorem replaceTy {a s r : Node} {E : SmtType} (ha : a.smtType = .Seq E)
    (hs : s.smtType = .Seq E) (hr : r.smtType = .Seq E) : (replace a s r).smtType = .Seq E := by
  rw [← termTy_toEo, replaceEo, termTy_str_replace, termTy_toEo, termTy_toEo, termTy_toEo, ha, hs, hr]
  simp [__smtx_typeof_seq_op_3, native_ite, native_Teq]

private theorem appendPiece (E : SmtType) (xs : List Node) (a : Node) (ys : List Node) :
    __eo_list_concat (.UOp .str_concat) (LenConcat.tail xs (.Seq E))
      (.Apply (.Apply (.UOp .str_concat) a.toEo) (LenConcat.tail ys (.Seq E))) =
      LenConcat.tail (xs ++ a :: ys) (.Seq E) := append_tail E xs (a :: ys)

private theorem unitEo (x : Node) : (unitOf x).toEo = .Apply (.UOp .seq_unit) x.toEo :=
  toEo_spine1 rfl _

private theorem nthFirst_step [LogosFacts] {x b : Node} {xs : List Node}
    (h : (nthFirst x b xs).Shape) : (nthFirst x b xs).StepOk := by
  obtain ⟨E, hu, hb, hn, hx⟩ := pieces (a := unitOf x) (b := b) (xs := xs) h.1
  have ht : termTy (LenConcat.tail (b :: xs) (.Seq E)) = .Seq E :=
    tail_type_of_nil hn (List.forall_mem_cons.mpr ⟨hb, hx⟩)
  have hw : x.WellTyped := checkedType_wellTyped h.2
  refine ⟨cmdTranslationOk_of_args ⟨hw, seqTr (by rw [hb]; exact ht), trivial⟩, ?_⟩
  show __eo_prog_seq_nth_concat_unit x.toEo (LenConcat.tail (b :: xs) b.smtType) =
    eqFormula (nth (cat (unitOf x :: b :: xs)) zero) x
  rw [hb, __eo_prog_seq_nth_concat_unit.eq_3 _ _ (toEo_ne_stuck (a := x) (checked_ne_none h.2)) (tail_ne _),
    eqFormula, nth, toEo_k2 (op := .seq_nth) rfl, catForm hu (by simp), unitEo, zero, intEo]
  rfl

private theorem nthAfter_step [LogosFacts] {a x i : Node} {xs ys : List Node}
    (h : (nthAfter a xs x ys i).Shape) : (nthAfter a xs x ys i).StepOk := by
  obtain ⟨E, ha, _, hn, hxy⟩ := pieces (a := a) (b := unitOf x) (xs := xs ++ ys) h.1
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have ht := tail_type_of_nil hn hx
  have hu := tail_type_of_nil hn hy
  have hxS := toEo_ne_stuck (a := x) (checked_ne_none h.2.1)
  have hiS := toEo_ne_stuck (a := i) (by rw [show i.smtTypeF = .Int from checked_smtTypeF h.2.2]; simp)
  have hw : x.WellTyped := checkedType_wellTyped h.2.1
  have hi : i.WellTyped := by rw [WellTyped, ← smtTypeF_eq, show i.smtTypeF = .Int from checked_smtTypeF h.2.2]; simp
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr (by rw [ha]; exact ht), hw,
    seqTr (by rw [ha]; exact hu), hi, trivial⟩, ?_⟩
  show __eo_prog_seq_nth_concat_unit_gen a.toEo (LenConcat.tail xs a.smtType) x.toEo
      (LenConcat.tail ys a.smtType) i.toEo
      (.pf (eqFormula (lenNode (cat (a :: a :: xs))) (add (lenNode a) i))) =
    eqFormula (nth (cat (a :: (xs ++ unitOf x :: ys))) i) x
  have hp := appendPiece E xs (unitOf x) ys
  rw [unitEo] at hp
  have hplus : (add (lenNode a) i).toEo = .Apply (.Apply (.UOp .plus) (lenNode a).toEo)
      (.Apply (.Apply (.UOp .plus) i.toEo) (.Numeral 0)) := LenConcat.toEo_add (LenConcat.ty_len ha)
  simp only [ha, eqFormula, eoApp2, hplus, toEo_len,
    catPair a xs ha, nth, toEo_k2 (op := .seq_nth) (k := .SEQ_NTH) rfl,
    catForm ha (show xs ++ unitOf x :: ys ≠ [] by simp)]
  rw [__eo_prog_seq_nth_concat_unit_gen.eq_6 _ _ _ _ _ _ _ _ _ _ (seqNe ha) (tail_ne _) hxS
    (tail_ne _) hiS, eo_eq_self (seqNe ha), eo_eq_self (tail_ne _), eo_eq_self hiS]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, hp]
  simp (disch := first | exact tail_ne _ | exact hxS | exact hiS | simp) only [mk_apply]

private theorem appendLast (E : SmtType) (xs : List Node) (a : Node) :
    __eo_list_concat (.UOp .str_concat) (LenConcat.tail xs (.Seq E))
      (.Apply (.Apply (.UOp .str_concat) a.toEo) (typedNilOfType .str_concat (.Seq E))) =
      LenConcat.tail (xs ++ [a]) (.Seq E) := appendPiece E xs a []

private theorem appendPair (E : SmtType) (xs : List Node) (a b : Node) (ys : List Node) :
    __eo_list_concat (.UOp .str_concat) (LenConcat.tail xs (.Seq E))
      (.Apply (.Apply (.UOp .str_concat) a.toEo)
        (.Apply (.Apply (.UOp .str_concat) b.toEo) (LenConcat.tail ys (.Seq E)))) =
      LenConcat.tail (xs ++ a :: b :: ys) (.Seq E) := appendPiece E xs a (b :: ys)

private theorem indexFind_step [LogosFacts] {s b : Node} {xs ys : List Node}
    (h : (indexFind xs s b ys).Shape) : (indexFind xs s b ys).StepOk := by
  simp only [Shape] at h
  obtain ⟨E, N, hs, hn, hN, hb, hxy⟩ := LenConcat.checkTyped_sound h
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnil hx
  have hu := tail_type_of_nil hnil hy
  have hp := aroundTy (ys := []) hnil hs hx (by simp)
  have hl : (cat (xs ++ s :: b :: ys)).toEo = LenConcat.tail (xs ++ s :: b :: ys) (.Seq E) :=
    LenConcat.toEo_concat_list (by simp; omega) (List.forall_mem_append.mpr
      ⟨hx, List.forall_mem_cons.mpr ⟨hs, List.forall_mem_cons.mpr ⟨hb, hy⟩⟩⟩)
  refine ⟨cmdTranslationOk_of_args ⟨seqTr (by rw [hs]; exact ht), seqTr hs, seqTr (by rw [hs]; exact hu),
    seqTr hb, trivial⟩, ?_⟩
  show __eo_prog_str_indexof_contains_concat_pre (LenConcat.tail xs s.smtType) s.toEo
      (LenConcat.tail ys s.smtType) b.toEo =
    eqFormula (indexOf (cat (xs ++ s :: b :: ys)) s zero) (indexOf (around xs s []) s zero)
  simp only [hs, eqFormula, eoApp2, indexOf, zero, intEo,
    toEo_k3 (k := .STRING_INDEXOF) (op := .str_indexof) rfl, hl]
  rw [__eo_prog_str_indexof_contains_concat_pre.eq_5 _ _ _ _ (tail_ne _) (seqNe hs) (tail_ne _)
    (seqNe hb), F.nil _ ht, mk_apply (by simp) F.list.ne, appendPair, appendLast, aroundEo hs hx]
  simp (disch := first | exact tail_ne _ | exact seqNe hs | exact seqNe hp | simp) only [mk_apply]

private theorem replaceFind_step [LogosFacts] {s r : Node} {xs ys : List Node}
    (h : (replaceFind xs s ys r).Shape) : (replaceFind xs s ys r).StepOk := by
  simp only [Shape] at h
  obtain ⟨E, N, hs, hn, hN, hr, hxy⟩ := LenConcat.checkTyped_sound h.2
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnil hx
  have hu := tail_type_of_nil hnil hy
  have hp := aroundTy (ys := []) hnil hs hx (by simp)
  have hl : (cat (xs ++ s :: ys)).toEo = LenConcat.tail (xs ++ s :: ys) (.Seq E) :=
    LenConcat.toEo_concat_list h.1 (List.forall_mem_append.mpr ⟨hx, List.forall_mem_cons.mpr ⟨hs, hy⟩⟩)
  refine ⟨cmdTranslationOk_of_args ⟨seqTr hs, seqTr hr, seqTr (by rw [hs]; exact ht),
    seqTr (by rw [hs]; exact hu), trivial⟩, ?_⟩
  show __eo_prog_str_replace_find_pre s.toEo r.toEo (LenConcat.tail xs s.smtType)
      (LenConcat.tail ys s.smtType) =
    eqFormula (replace (cat (xs ++ s :: ys)) s r) (concatOf (replace (around xs s []) s r) ys)
  have hsingle := single ys (replaceTy hp hs hr)
  rw [replaceEo] at hsingle
  rw [hs, __eo_prog_str_replace_find_pre.eq_5 _ _ _ _ (seqNe hs) (seqNe hr) (tail_ne _) (tail_ne _),
    F.nil _ ht, mk_apply (by simp) F.list.ne, appendPiece, appendLast, aroundEo hs hx]
  simp (disch := first | exact tail_ne _ | exact seqNe hs | exact seqNe hr | exact seqNe hp |
    exact restNe (replaceTy hp hs hr) | simp) only [mk_apply, hsingle, eqFormula, eoApp2, replaceEo, hl]

private theorem replaceOne_step [LogosFacts] {a u s r : Node} {xs ys : List Node}
    (h : (replaceOne xs a ys u s r).Shape) : (replaceOne xs a ys u s r).StepOk := by
  simp only [Shape] at h
  obtain ⟨E, N, ha, hn, hN, hs, hxy⟩ := LenConcat.checkTyped_sound h
  obtain ⟨hr, hxy⟩ := List.forall_mem_cons.mp hxy
  obtain ⟨hu, hxy⟩ := List.forall_mem_cons.mp hxy
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnil hx
  have hys := tail_type_of_nil hnil hy
  have hp := aroundTy hnil ha hx hy
  have hrep := replaceTy hp hs hr
  have hrepNil := F.nil (replace (around xs a ys) s r).toEo hrep
  rw [replaceEo] at hrepNil
  have hl : (cat (xs ++ a :: (ys ++ [u]))).toEo = LenConcat.tail (xs ++ a :: (ys ++ [u])) (.Seq E) :=
    LenConcat.toEo_concat_list (by simp; omega) (List.forall_mem_append.mpr
      ⟨hx, List.forall_mem_cons.mpr ⟨ha, List.forall_mem_append.mpr ⟨hy, by simp [hu]⟩⟩⟩)
  refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hs, seqTr hr, seqTr (by rw [ha]; exact ht),
    seqTr (by rw [ha]; exact hys), seqTr hu, trivial⟩, ?_⟩
  show __eo_prog_str_replace_one_pre a.toEo s.toEo r.toEo (LenConcat.tail xs a.smtType)
      (LenConcat.tail ys a.smtType) u.toEo (.pf (eqFormula (mkNode .LEQ #[lenNode s, one]) mkTrue))
      (.pf (eqFormula (contains a u) mkTrue)) =
    eqFormula (replace (cat (xs ++ a :: (ys ++ [u]))) s r) (cat [replace (around xs a ys) s r, u])
  simp only [ha, eqFormula, eoApp2, toEo_len, one, intEo, catPair u [] hrep, replaceEo, hl,
    mkTrue, boolEo, contains, toEo_k2 (op := .str_contains) (k := .STRING_CONTAINS) rfl,
    toEo_k2 (op := .leq) (k := .LEQ) rfl]
  rw [__eo_prog_str_replace_one_pre.eq_7 _ _ _ _ _ _ _ _ _ (seqNe ha) (seqNe hs) (seqNe hr)
    (tail_ne _) (tail_ne _) (seqNe hu), eo_eq_self (seqNe hs), eo_eq_self (seqNe ha), eo_eq_self (seqNe hu)]
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, F.nil _ ht,
    mk_apply (by simp) F.list.ne, appendLast, mk_apply (by simp) (tail_ne _), appendPiece, appendPiece,
    aroundEo ha hx]
  simp (disch := first | exact tail_ne _ | exact seqNe hs | exact seqNe hr | exact seqNe hp | exact F.list.ne | simp)
    only [mk_apply, hrepNil]
  rfl

private theorem itosTy {i : Node} (hi : i.smtType = .Int) : (itos i).smtType = .Seq .Char := by
  rw [← termTy_toEo, itos, toEo_k1 (op := .str_from_int) rfl, termTy_str_from_int, termTy_toEo, hi]
  rfl

private theorem stripInt_step {front : Bool} {i b s : Node} {xs : List Node}
    (h : (stripInt front i b xs s).Shape) : (stripInt front i b xs s).StepOk := by
  obtain ⟨hi, h⟩ := h
  have hi : i.smtType = .Int := checkedType_sound hi
  have h := strings_sound h
  simp only [List.forall_mem_cons] at h
  obtain ⟨hb, hs, hx⟩ := h
  have hiS := toEo_ne_stuck (a := i) (by simp [smtTypeF_eq, hi])
  have hwt : i.WellTyped := by simp [WellTyped, hi]
  have ha := itosTy hi
  cases front
  · have hp := aroundTy (E := .Char) (ys := []) (termTy_string []) hb hx (by simp)
    have hl : (cat (xs ++ [b, itos i])).toEo = tail (xs ++ [b, itos i]) :=
      catEo (by simp) (List.forall_mem_append.mpr ⟨hx, by simp [ha, hb]⟩)
    have hcat : __eo_list_concat (.UOp .str_concat) (tail xs)
        (.Apply (.Apply (.UOp .str_concat) b.toEo)
          (.Apply (.Apply (.UOp .str_concat) (.Apply (.UOp .str_from_int) i.toEo)) (.String []))) =
        tail (xs ++ [b, itos i]) := by
      have he := appendPair .Char xs b (itos i) []
      rw [itos, toEo_k1 (op := .str_from_int) rfl] at he
      exact he
    have hend : __eo_list_concat (.UOp .str_concat) (tail xs)
        (.Apply (.Apply (.UOp .str_concat) b.toEo) (.String [])) = tail (xs ++ [b]) :=
      appendLast .Char xs b
    refine ⟨cmdTranslationOk_of_args ⟨tail_tr hx, seqTr hb, hwt, seqTr hs, trivial⟩, ?_⟩
    show __eo_prog_str_contains_strip_from_int_post (tail xs) b.toEo i.toEo s.toEo
      (.pf (eqFormula (boundary false s) mkFalse)) =
        eqFormula (contains (cat (xs ++ [b, itos i])) s) (contains (around xs b []) s)
    simp only [eqFormula, eoApp2, boundary, Bool.false_eq_true, ↓reduceIte, one, intEo, toEo_len,
      mkFalse, boolEo, contains, substr, toEo_k1 (k := .STRING_IS_DIGIT) (op := .str_is_digit) rfl,
      toEo_k2 (k := .SUB) (op := .neg) rfl, toEo_k3 (k := .STRING_SUBSTR) (op := .str_substr) rfl,
      toEo_k2 (k := .STRING_CONTAINS) (op := .str_contains) rfl, hl]
    rw [__eo_prog_str_contains_strip_from_int_post.eq_5 _ _ _ _ _ _ (tail_ne _) (seqNe hb) hiS
      (seqNe hs), eo_eq_self (seqNe hs)]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true, hcat, hend, aroundEo hb hx]
    simp (disch := first | exact tail_ne _ | exact seqNe hp | exact seqNe hs | simp) only [mk_apply]
  · refine ⟨cmdTranslationOk_of_args ⟨hwt, seqTr hb, tail_tr hx, seqTr hs, trivial⟩, ?_⟩
    show __eo_prog_str_contains_strip_from_int_pre i.toEo b.toEo (tail xs) s.toEo
      (.pf (eqFormula (boundary true s) mkFalse)) =
        eqFormula (contains (cat (itos i :: b :: xs)) s) (contains (concatOf b xs) s)
    simp only [eqFormula, eoApp2, boundary, ↓reduceIte, one, zero, intEo, mkFalse, boolEo, contains,
      substr, toEo_k1 (k := .STRING_IS_DIGIT) (op := .str_is_digit) rfl,
      toEo_k3 (k := .STRING_SUBSTR) (op := .str_substr) rfl,
      toEo_k2 (k := .STRING_CONTAINS) (op := .str_contains) rfl, catPair b xs ha]
    rw [__eo_prog_str_contains_strip_from_int_pre.eq_5 _ _ _ _ _ hiS (seqNe hb) (tail_ne _) (seqNe hs),
      eo_eq_self (seqNe hs), requires_true, single xs hb, itos, toEo_k1 (op := .str_from_int) rfl]
    simp (disch := first | exact restNe hb | exact seqNe hs | simp) only [mk_apply]

private theorem unify_step [LogosFacts] {rev : Bool} {s a b : Node} {xs ys : List Node}
    (h : (unify rev s a xs b ys).Shape) : (unify rev s a xs b ys).StepOk := by
  simp only [Shape] at h
  obtain ⟨E, N, hs, hn, hN, ha, hxy⟩ := LenConcat.checkTyped_sound h
  obtain ⟨hb, hxy⟩ := List.forall_mem_cons.mp hxy
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnil hx
  have hu := tail_type_of_nil hnil hy
  cases rev <;> refine ⟨cmdTranslationOk_of_args ⟨seqTr hs, seqTr ha, seqTr (by rw [hs]; exact ht),
    seqTr hb, seqTr (by rw [hs]; exact hu), trivial⟩, ?_⟩
  · show __eo_prog_str_concat_unify s.toEo a.toEo (LenConcat.tail xs s.smtType) b.toEo
      (LenConcat.tail ys s.smtType) = eqFormula (eqNode (cat (s :: a :: xs)) (cat (s :: b :: ys)))
        (eqNode (concatOf a xs) (concatOf b ys))
    simp only [hs, eqFormula, toEo_eq, eoApp2, catPair a xs hs, catPair b ys hs]
    rw [__eo_prog_str_concat_unify.eq_6 _ _ _ _ _ (seqNe hs) (seqNe ha) (tail_ne _) (seqNe hb) (tail_ne _),
      single xs ha, single ys hb]
    simp (disch := first | exact restNe ha | exact restNe hb | simp) only [mk_apply]
  · show __eo_prog_str_concat_unify_rev s.toEo a.toEo (LenConcat.tail xs s.smtType) b.toEo
      (LenConcat.tail ys s.smtType) = eqFormula (eqNode (cat (a :: (xs ++ [s]))) (cat (b :: (ys ++ [s]))))
        (eqNode (concatOf a xs) (concatOf b ys))
    simp only [hs, eqFormula, toEo_eq, eoApp2, catForm ha (show xs ++ [s] ≠ [] by simp),
      catForm hb (show ys ++ [s] ≠ [] by simp)]
    rw [__eo_prog_str_concat_unify_rev.eq_6 _ _ _ _ _ (seqNe hs) (seqNe ha) (tail_ne _) (seqNe hb)
      (tail_ne _), single xs ha, single ys hb, F.nil _ ha, F.nil _ hb, mk_apply (by simp) F.list.ne,
      appendLast, appendLast]
    simp (disch := first | exact tail_ne _ | exact restNe ha | exact restNe hb | simp) only [mk_apply]

private theorem unifyBase_step [LogosFacts] {rev : Bool} {s a empty : Node} {xs : List Node}
    (h : (unifyBase rev s a xs empty).Shape) : (unifyBase rev s a xs empty).StepOk := by
  obtain ⟨hty, he⟩ := h
  obtain ⟨E, N, hs, hn, hN, ha, hx⟩ := LenConcat.checkTyped_sound hty
  have he := (ConcatEq.nilFor_sound he).1
  rw [hs, hn] at he
  injection he with he
  subst empty
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnil hx
  obtain ⟨hsort, X, hX, hempty⟩ := F.sort hs hN
  have htrans : native_and (__eo_translatable_term s.toEo) (native_and (__eo_translatable_term a.toEo)
      (native_and (__eo_translatable_term (LenConcat.tail xs s.smtType))
        (__eo_translatable_type (TypeNode.eoOfSmt s.smtType)))) = true := by
    rw [hsort, hs, (eo_translatable_term_eq_true _).mpr (seqTr hs),
      (eo_translatable_term_eq_true _).mpr (seqTr ha), (eo_translatable_term_eq_true _).mpr (seqTr ht)]
    rfl
  cases rev <;> refine ⟨htrans, ?_⟩
  · show __eo_prog_str_concat_unify_base s.toEo a.toEo (LenConcat.tail xs s.smtType)
      (TypeNode.eoOfSmt s.smtType) = eqFormula (eqNode s (cat (s :: a :: xs))) (eqNode N (concatOf a xs))
    simp only [hs, hX, eqFormula, toEo_eq, eoApp2, catPair a xs hs]
    rw [__eo_prog_str_concat_unify_base.eq_4 _ _ _ _ (seqNe hs) (seqNe ha) (tail_ne _),
      hempty, single xs ha]
    simp (disch := first | exact restNe ha | exact seqNe hN | simp) only [mk_apply]
  · show __eo_prog_str_concat_unify_base_rev s.toEo a.toEo (LenConcat.tail xs s.smtType)
      (TypeNode.eoOfSmt s.smtType) = eqFormula (eqNode s (cat (a :: (xs ++ [s])))) (eqNode N (concatOf a xs))
    simp only [hs, hX, eqFormula, toEo_eq, eoApp2, catForm ha (show xs ++ [s] ≠ [] by simp)]
    rw [__eo_prog_str_concat_unify_base_rev.eq_4 _ _ _ _ (seqNe hs) (seqNe ha) (tail_ne _),
      hempty, single xs ha, F.nil _ ha, mk_apply (by simp) F.list.ne, appendLast]
    simp (disch := first | exact tail_ne _ | exact restNe ha | exact seqNe hN | simp) only [mk_apply]

private theorem catLast {a : Node} {E : SmtType} {xs : List Node} (ha : a.smtType = .Seq E)
    (h : xs ≠ []) (hx : ∀ x ∈ xs, x.smtType = .Seq E) :
    (cat (xs ++ [a])).toEo = LenConcat.tail (xs ++ [a]) (.Seq E) := by
  apply LenConcat.toEo_concat_list
  · cases xs <;> simp_all
  · exact List.forall_mem_append.mpr ⟨hx, by simp [ha]⟩

private theorem clash_step [LogosFacts] {rev : Bool} {a b : Node} {xs ys : List Node}
    (h : (clash rev a xs b ys).Shape) : (clash rev a xs b ys).StepOk := by
  obtain ⟨hxs, hys, hty⟩ := h
  obtain ⟨E, N, ha, hn, hN, hb, hxy⟩ := LenConcat.checkTyped_sound hty
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hxy
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnil hx
  have hu := tail_type_of_nil hnil hy
  cases rev <;> refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr (by rw [ha]; exact ht),
    seqTr hb, seqTr (by rw [ha]; exact hu), trivial⟩, ?_⟩
  · show __eo_prog_str_concat_clash a.toEo (LenConcat.tail xs a.smtType) b.toEo (LenConcat.tail ys a.smtType)
      (.pf (eqFormula (eqNode a b) mkFalse)) (.pf (eqFormula (lenNode a) (lenNode b))) =
      eqFormula (eqNode (cat (a :: xs)) (cat (b :: ys))) mkFalse
    simp only [ha, eqFormula, toEo_eq, eoApp2, mkFalse, boolEo, toEo_len, catForm ha hxs, catForm hb hys]
    rw [__eo_prog_str_concat_clash.eq_5 _ _ _ _ _ _ _ _ (seqNe ha) (tail_ne _) (seqNe hb) (tail_ne _),
      eo_eq_self (seqNe ha), eo_eq_self (seqNe hb)]
    rfl
  · show __eo_prog_str_concat_clash_rev a.toEo (LenConcat.tail xs a.smtType) b.toEo (LenConcat.tail ys a.smtType)
      (.pf (eqFormula (eqNode a b) mkFalse)) (.pf (eqFormula (lenNode a) (lenNode b))) =
      eqFormula (eqNode (cat (xs ++ [a])) (cat (ys ++ [b]))) mkFalse
    simp only [ha, eqFormula, toEo_eq, eoApp2, mkFalse, boolEo, toEo_len, catLast ha hxs hx, catLast hb hys hy]
    rw [__eo_prog_str_concat_clash_rev.eq_5 _ _ _ _ _ _ _ _ (seqNe ha) (tail_ne _) (seqNe hb) (tail_ne _),
      eo_eq_self (seqNe ha), eo_eq_self (seqNe hb), F.nil _ ht, F.nil _ hu,
      mk_apply (by simp) F.list.ne, mk_apply (by simp) F.list.ne, appendLast, appendLast]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true]
    simp (disch := first | exact tail_ne _ | simp) only [mk_apply]

private theorem clash2_step [LogosFacts] {rev : Bool} {a b : Node} {ys : List Node}
    (h : (clash2 rev a b ys).Shape) : (clash2 rev a b ys).StepOk := by
  obtain ⟨hys, hty⟩ := h
  obtain ⟨E, N, ha, hn, hN, hb, hy⟩ := LenConcat.checkTyped_sound hty
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by rw [← F.toEo, termTy_toEo, hN]
  have hu := tail_type_of_nil hnil hy
  cases rev <;> refine ⟨cmdTranslationOk_of_args ⟨seqTr ha, seqTr hb,
    seqTr (by rw [ha]; exact hu), trivial⟩, ?_⟩
  · show __eo_prog_str_concat_clash2 a.toEo b.toEo (LenConcat.tail ys a.smtType)
      (.pf (eqFormula (eqNode a b) mkFalse)) (.pf (eqFormula (lenNode a) (lenNode b))) =
      eqFormula (eqNode a (cat (b :: ys))) mkFalse
    simp only [ha, eqFormula, toEo_eq, eoApp2, mkFalse, boolEo, toEo_len, catForm hb hys]
    rw [__eo_prog_str_concat_clash2.eq_4 _ _ _ _ _ _ _ (seqNe ha) (seqNe hb) (tail_ne _),
      eo_eq_self (seqNe ha), eo_eq_self (seqNe hb)]
    rfl
  · show __eo_prog_str_concat_clash2_rev a.toEo b.toEo (LenConcat.tail ys a.smtType)
      (.pf (eqFormula (eqNode a b) mkFalse)) (.pf (eqFormula (lenNode a) (lenNode b))) =
      eqFormula (eqNode a (cat (ys ++ [b]))) mkFalse
    simp only [ha, eqFormula, toEo_eq, eoApp2, mkFalse, boolEo, toEo_len, catLast hb hys hy]
    rw [__eo_prog_str_concat_clash2_rev.eq_4 _ _ _ _ _ _ _ (seqNe ha) (seqNe hb) (tail_ne _),
      eo_eq_self (seqNe ha), eo_eq_self (seqNe hb), F.nil _ hu, mk_apply (by simp) F.list.ne, appendLast]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true]
    simp (disch := first | exact tail_ne _ | simp) only [mk_apply]

theorem equiv [LogosFacts] {c : StrConcat} (h : c.Ok)
    (hp : ∀ p ∈ c.premises, p.1.Equiv p.2) : c.lhs.Equiv c.rhs := by
  have hs : c.StepOk := by
    cases c with
    | unify => exact unify_step h.1
    | unifyBase => exact unifyBase_step h.1
    | clash => exact clash_step h.1
    | clash2 => exact clash2_step h.1
    | convertCase => exact convertCase_step h.1
    | nthFirst => exact nthFirst_step h.1
    | nthAfter => exact nthAfter_step h.1
    | updateFirst => exact updateFirst_step h.1
    | replacePrefixConcat => exact replacePrefixConcat_step h.1
    | toInt => exact toInt_step h.1
    | base => exact base_step h.1
    | compare => exact compare_step h.1
    | split => exact split_step h.1
    | strip => exact strip_step h.1
    | indexFirst => exact indexFirst_step h.1
    | indexTooLong => exact indexTooLong_step h.1
    | replaceFirst => exact replaceFirst_step h.1
    | replacePrefix => exact replacePrefix_step h.1
    | indexFind => exact indexFind_step h.1
    | replaceFind => exact replaceFind_step h.1
    | replaceOne => exact replaceOne_step h.1
    | stripInt => exact stripInt_step h.1
  obtain ⟨htrans, hstep⟩ := hs
  have hv : ∀ p ∈ c.facts, Valid p := by
    simp only [facts, List.mem_map]
    rintro _ ⟨p, hm, rfl⟩
    exact (Node.equiv_iff_termEquiv _ _).mp (hp p hm)
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [← toEo_eq]
    exact checkedBool_sound h.2.1
  have he := LogosFacts.step_sound _ _ _ _ hv htrans (by rw [hstep]; exact hbool)
  rw [hstep] at he
  exact (Node.equiv_iff_termEquiv _ _).mpr he

end Telos.StrConcat
