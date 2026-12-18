import Telos.Core.Theory.Strings.SeqEval
import TelosProofs.Core.Theory.Datatypes.Clash
import TelosProofs.Core.Theory.Sets.Values
import TelosProofs.Core.Theory.Strings.ConcatEq
import TelosProofs.Core.Theory.Strings.LenConcat

/-! Each successful node evaluation computes the right-hand side of CPC's `seq-eval-op`. -/

open Eo Smtm SmtEval

set_option linter.internalConstructors false

namespace Telos.SeqEval

open Node Template AciProof ConcatEq

open QuantBinderProof

private def nil (X : Term) : Term := .UOp1 .seq_empty (.Apply (.UOp .Seq) X)
private def seq (X : Term) (xs : List Node) : Term :=
  chain .str_concat (nil X) (xs.map toEo)

private theorem seq_cons (X : Term) (x : Node) (xs : List Node) :
    seq X (x :: xs) = .Apply (.Apply (.UOp .str_concat) x.toEo) (seq X xs) := rfl

private theorem seq_ne (X : Term) (xs : List Node) : seq X xs ≠ .Stuck := by
  cases xs
  · exact Term.noConfusion
  · rw [seq_cons]; simp

private theorem element {x a : Node} (h : element? x = some a) :
    x.toEo = .Apply (.UOp .seq_unit) a.toEo := by
  unfold element? at h
  split at h <;> cases h
  exact toEo_spine1 rfl _

private def Typed (E : SmtType) (xs : List Node) : Prop := ∀ x ∈ xs, x.smtType = .Seq E

private def Units (xs : List Node) : Prop := ∀ x ∈ xs, ∃ a, element? x = some a

private structure Context (E : SmtType) (N : Node) (X : Term) : Prop where
  facts : NilFacts (.Seq E) N
  ty : N.smtType = .Seq E
  shape : typedNilOfType .str_concat (.Seq E) = nil X
  sort : TypeNode.eoOfSmt (.Seq E) = .Apply (.UOp .Seq) X
  trans : __eo_to_smt_type (TypeNode.eoOfSmt (.Seq E)) = .Seq E

variable {E : SmtType} {N : Node} {X : Term} {s t m : Node} {xs ys zs : List Node}

private theorem Context.list (C : Context E N X) : ListOp .str_concat (nil X) :=
  C.shape ▸ C.facts.list

private theorem Context.mkNil [LogosFacts] (C : Context E N X) (ht : Typed E xs) :
    __eo_mk_uop1 .seq_empty (__eo_typeof (seq X xs)) = nil X := by
  have hn : termTy N.toEo = .Seq E := C.ty
  rw [C.facts.toEo] at hn
  have h : termTy (seq X xs) = .Seq E := by
    rw [seq, ← C.shape]
    exact LenConcat.tail_type_of_nil hn ht
  rw [typeof_seq h C.trans, C.sort]
  rfl

private theorem parts [LogosFacts] (C : Context E N X) (h : parts? (.Seq E) N s = some xs) :
    __eo_list_singleton_intro (.UOp .str_concat) s.toEo = seq X xs ∧ Typed E xs ∧
    s = mkList N xs := by
  unfold parts? at h
  split at h
  · rename_i ht
    obtain ⟨hi, hu⟩ := ConcatEq.intro C.facts h ((smtTypeF_eq s).symm.trans ht)
      (toEo_ne_stuck (by simp [ht]))
    rw [C.shape] at hi
    refine ⟨hi, hu, ?_⟩
    unfold elems at h
    split at h
    · cases h; assumption
    split at h
    · rename_i cs _
      split at h
      · rename_i hc
        cases h
        have hsz : 2 ≤ cs.toList.length := by simpa using hc.1
        have he : mkList N cs.toList = mkNode .STRING_CONCAT cs.toList.toArray := by
          generalize cs.toList = l at *
          match l with
          | [] | [_] => simp at hsz
          | _ :: _ :: _ => rfl
        rw [he, Array.toArray_toList]
        rfl
      · cases h
    · split at h
      · split at h <;> cases h; rfl
      · cases h
  · cases h

private theorem finish (C : Context E N X) (h : finish? (.Seq E) N xs = some m) :
    __eo_list_singleton_elim (.UOp .str_concat) (seq X xs) = m.toEo := by
  unfold finish? at h
  split at h
  · rename_i ht
    cases h
    have hu : Typed E xs := by
      simpa [Typed, List.all_eq_true, smtTypeF_eq] using ht
    rw [seq, singleton_elim C.list, mkList_toEo C.facts.toEo hu, C.shape]
  · cases h

private theorem const_rec (X : Term) (h : Units xs) : __is_seq_const_rec (seq X xs) = .Boolean true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    rw [seq_cons, element ha, __is_seq_const_rec.eq_2]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem length_rec (X : Term) (xs : List Node) :
    __eo_list_len_rec (seq X xs) = .Numeral xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [seq_cons, __eo_list_len_rec.eq_2, ih]
    change Term.Numeral (1 + (xs.length : Int)) = _
    rw [Int.add_comm]; rfl

private structure Value (E : SmtType) (X : Term) (s : Node) (xs : List Node) : Prop where
  introEq : __eo_list_singleton_intro (.UOp .str_concat) s.toEo = seq X xs
  typed : Typed E xs
  units : Units xs
  constEq : __is_seq_const s.toEo = .Boolean true
  len : __str_value_len s.toEo = .Numeral xs.length

private theorem units [LogosFacts] (C : Context E N X) (h : units? (.Seq E) N s = some xs) :
    Value E X s xs := by
  obtain ⟨l, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hu
    cases h
    obtain ⟨hi, ht, he⟩ := parts C hp
    have ha : Units xs := by simpa [Units, List.all_eq_true, Option.isSome_iff_exists] using hu
    suffices __is_seq_const s.toEo = .Boolean true ∧ __str_value_len s.toEo = .Numeral xs.length from
      ⟨hi, ht, ha, this.1, this.2⟩
    rw [he, mkList_toEo C.facts.toEo ht, C.shape]
    cases xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs =>
      cases xs with
      | nil =>
        obtain ⟨a, hx⟩ := ha x (by simp)
        rw [List.map_cons, List.map_nil, form, element hx]
        exact ⟨rfl, rfl⟩
      | cons y ys =>
        have hc := const_rec X ha
        have hl := length_rec X (x :: y :: ys)
        have hi := is_list C.list ((x :: y :: ys).map toEo)
        rw [seq_cons] at hc hl
        change __eo_is_list (.UOp .str_concat) (seq X (x :: y :: ys)) = _ at hi
        rw [seq_cons] at hi
        change __is_seq_const (seq X (x :: y :: ys)) = _ ∧ __str_value_len (seq X (x :: y :: ys)) = _
        rw [seq_cons, __str_value_len.eq_3 _ (by simp) (by simp), __is_seq_const.eq_3 _ (by simp) (by simp),
          hc, show __eo_is_str (.Apply (.Apply (.UOp .str_concat) x.toEo) (seq X (y :: ys))) = .Boolean false from rfl,
          eo_ite_false, requires_true, __eo_list_len, hi, requires_true, hl]
        exact ⟨rfl, rfl⟩
  · cases h


private theorem prefix_self {a : Term} (ha : a ≠ .Stuck) :
    __seq_is_prefix a a = .Boolean true := by
  rw [__seq_is_prefix.eq_3 _ _ ha ha, eo_eq_self ha, eo_ite_true]

private theorem distinct {a b : Node} (hd : DtRewrite.compareTerms a.toEo b.toEo = .Boolean true) :
    b.toEo ≠ a.toEo := by
  intro he
  unfold DtRewrite.compareTerms at hd
  rw [he] at hd
  by_cases ha : a.toEo = .Stuck
  · rw [ha] at hd; cases hd
  · rw [eo_eq_self ha, eo_ite_true] at hd; cases hd

private theorem unitMismatch [LogosFacts] {x y : Node} {T : TypeNode}
    (hx : DtRewrite.typedAs x T = true)
    (h : DtRewrite.compareTerms x.toEo y.toEo = .Boolean true) :
    DtRewrite.compareTerms (mkNode .SEQ_UNIT #[x]).toEo (mkNode .SEQ_UNIT #[y]).toEo =
      .Boolean true := by
  have hn := distinct h
  have ht := DtRewrite.typeOf (n := x) (T := T) (beq_iff_eq.mp hx)
  have hC : T.toEo ≠ .UOp .Char := by cases T <;> simp [TypeNode.toEo]
  have hT := DtRewrite.sortNotStuck T
  unfold DtRewrite.compareTerms at h
  rw [ht] at h
  unfold mkNode
  rw [DtRewrite.compareTerms, toEo_spine1 (op := .seq_unit) rfl, toEo_spine1 (op := .seq_unit) rfl,
    eo_eq (by simp) (by simp), decide_eq_false (by simp [hn]), eo_ite_false, __eo_typeof,
    ht, __eo_typeof_seq_unit.eq_2 _ hT, __are_distinct_terms_type.eq_10 _ _ _ hC (by simp) (by simp),
    __seq_distinct_terms.eq_5 _ _ _ hT, h]

private theorem compositeMismatch_sound {a b : Node} (h : compositeMismatch a b = true) :
    DtRewrite.compareTerms a.toEo b.toEo = .Boolean true := by
  simp only [compositeMismatch, Profile.time, decide_eq_true_eq] at h
  rw [NativeStrings.__eo_ite_same, NativeStrings.__eo_eq_same,
    NativeStrings.__are_distinct_terms_type_same, NativeStrings.typeof_eq] at h
  exact h

private theorem mismatch_sound [LogosFacts] {a b : Node} (h : mismatch a b = true) :
    DtRewrite.compareTerms a.toEo b.toEo = .Boolean true := by
  rw [mismatch] at h
  split at h
  · rename_i v hv
    subst v
    exact DtRewrite.clashSound _ _ _ hv
  · split at h <;> try contradiction
    · split at h
      · rename_i hv
        obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hv
        have he := (SetEval.valueFacts _).2 ha hb
        rw [h] at he
        rw [DtRewrite.compareTerms, SetEval.valueType ha]
        exact he
      · exact compositeMismatch_sound h
    · split at h <;> try contradiction
      · split at h
        · rename_i hx
          exact unitMismatch hx (mismatch_sound h)
        · exact compositeMismatch_sound h
      · exact compositeMismatch_sound h
    · exact compositeMismatch_sound h
    · exact compositeMismatch_sound h

private theorem prefixSeq [LogosFacts] (X : Term) {b : Bool} (hu : Units xs)
    (h : prefix? xs ys = some b) :
    __seq_is_prefix (seq X xs) (seq X ys) = .Boolean b := by
  induction xs generalizing ys with
  | nil =>
    cases h
    cases ys with
    | nil => exact prefix_self (seq_ne _ _)
    | cons y ys =>
      rw [seq_cons, show seq X [] = nil X from rfl, nil, __seq_is_prefix.eq_3 _ _ (by simp) (by simp),
        eo_eq (by simp) (by simp), decide_eq_false (by simp), eo_ite_false]
      rw [__eo_l_1___seq_is_prefix.eq_4 _ _ (by simp) (by simp) (by simp)]
      rw [__eo_l_2___seq_is_prefix.eq_3 _ _ (by simp)]
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := hu x (by simp)
    cases ys with
    | nil =>
      cases h
      rw [seq_cons, element ha, show seq X [] = nil X from rfl, nil,
        __seq_is_prefix.eq_3 _ _ (by simp) (by simp), eo_eq (by simp) (by simp),
        decide_eq_false (by simp), eo_ite_false]
      rw [__eo_l_1___seq_is_prefix.eq_4 _ _ (by simp) (by simp) (by simp)]
      rfl
    | cons y ys =>
      simp only [prefix?, ha, bind, Option.bind_some] at h
      obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
      rw [seq_cons, seq_cons, element ha, element hc, __seq_is_prefix.eq_3 _ _ (by simp) (by simp)]
      split at h
      · rename_i he
        subst c
        have ht := ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)) h
        by_cases ht' : seq X ys = seq X xs
        · rw [ht', eo_eq_self (by simp), eo_ite_true]
          rw [ht', prefix_self (seq_ne _ _)] at ht
          exact ht
        · rw [eo_eq (by simp) (by simp), decide_eq_false (by simp [ht']), eo_ite_false,
            __eo_l_1___seq_is_prefix.eq_3, eo_eq_self (by simp), eo_ite_true, ht]
      · split at h
        · rename_i hd
          cases h
          have he := mismatch_sound hd
          have hn := distinct he
          unfold DtRewrite.compareTerms at he
          rw [eo_eq (by simp) (by simp), decide_eq_false (by simp [hn]), eo_ite_false,
            __eo_l_1___seq_is_prefix.eq_3, eo_eq (by simp) (by simp), decide_eq_false (by simp [hn]),
            eo_ite_false, __eo_l_2___seq_is_prefix.eq_2, he, requires_true]
        · cases h

private theorem findSeq [LogosFacts] (X : Term) {i j : Int} (hu : Units ys)
    (h : find? xs ys i = some j) :
    __seq_find (seq X xs) (seq X ys) (.Numeral i) = .Numeral j := by
  induction xs generalizing i with
  | nil =>
    rw [__seq_find.eq_4 _ _ _ (seq_ne _ _) (seq_ne _ _) (by simp)]
    cases ys with
    | nil => cases h; rw [eo_eq_self (seq_ne _ _), eo_ite_true]
    | cons y ys =>
      cases h
      rw [seq_cons, show seq X [] = nil X from rfl, nil, eo_eq (by simp) (by simp),
        decide_eq_false (by simp), eo_ite_false]
      rw [__eo_l_1___seq_find.eq_3 _ _ _ (by simp) (by simp)]
  | cons x xs ih =>
    rw [find?] at h
    obtain ⟨b, hp, h⟩ := Option.bind_eq_some_iff.mp h
    have hp' := prefixSeq X hu hp
    rw [__seq_find.eq_4 _ _ _ (seq_ne _ _) (seq_ne _ _) (by simp)]
    by_cases he : seq X ys = seq X (x :: xs)
    · rw [he, prefix_self (seq_ne _ _)] at hp'
      cases hp'
      cases h
      rw [he, eo_eq_self (seq_ne _ _), eo_ite_true]
    · rw [eo_eq (seq_ne _ _) (seq_ne _ _), decide_eq_false he, eo_ite_false, seq_cons,
        __eo_l_1___seq_find.eq_4 _ _ _ _ (seq_ne _ _) (by simp)]
      rw [seq_cons] at hp'
      rw [hp']
      cases b
      · rw [eo_ite_false]; exact ih h
      · cases h; rw [eo_ite_true]

private theorem nthSeq (X : Term) {i : Int} (h : nth? xs i = some m) :
    __seq_element_of_unit (__eo_list_nth_rec (seq X xs) (.Numeral i)) = m.toEo := by
  induction xs generalizing i with
  | nil => cases h
  | cons x xs ih =>
    rw [nth?] at h
    rw [seq_cons]
    split at h
    · subst i; rw [element h]; rfl
    · rename_i hn
      rw [__eo_list_nth_rec.eq_3 _ _ _ _ (by simp) (by simp [hn])]
      exact ih h


private theorem sliceSeq [LogosFacts] (C : Context E N X) {l u : Int}
    (ht : Typed E xs) (h : slice? xs l u = some ys) :
    __seq_subsequence_rec (.Numeral l) (.Numeral u) (seq X xs) = seq X ys := by
  induction xs generalizing l u ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    have ht' : Typed E xs := fun y hy => ht y (List.mem_cons_of_mem _ hy)
    rw [slice?] at h
    split at h
    · subst u; cases h
      rw [__seq_subsequence_rec.eq_5 _ _ (by simp) (seq_ne _ _) (by simp [seq_cons]), C.mkNil ht]
      rfl
    · rename_i hu
      obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp h
      rw [seq_cons, element ha]
      split at hr
      · subst l
        obtain ⟨zs, hz, hv⟩ := Option.bind_eq_some_iff.mp hr
        cases hv
        rw [__seq_subsequence_rec.eq_6 _ _ _ (by simp) (by simp [hu])]
        change __eo_mk_apply _ (__seq_subsequence_rec (.Numeral 0) (.Numeral (u - 1)) _) = _
        rw [ih ht' hz, mk_apply (by simp) (seq_ne _ _), seq_cons, element ha]
      · rename_i hl
        rw [__seq_subsequence_rec.eq_7 _ _ _ _ (by simp) (by simp [hl]) (by simp) (by simp [hu])]
        exact ih ht' hr

private theorem extractSeq [LogosFacts] (C : Context E N X) {l u : Int}
    (ht : Typed E xs) (h : extract? xs l u = some ys) :
    __eo_ite (__eo_is_neg (.Numeral u)) (__eo_mk_uop1 .seq_empty (__eo_typeof (seq X xs)))
      (__seq_subsequence_rec (.Numeral l) (.Numeral u) (seq X xs)) = seq X ys := by
  rw [__eo_is_neg, native_zlt]
  unfold extract? at h
  split at h
  · rename_i hu
    cases h
    rw [decide_eq_true hu, eo_ite_true, C.mkNil ht]; rfl
  · rename_i hu
    rw [decide_eq_false hu, eo_ite_false, sliceSeq C ht h]

private theorem appendSeq (hl : ListOp .str_concat (nil X)) (xs ys : List Node) :
    __eo_list_concat (.UOp .str_concat) (seq X xs) (seq X ys) = seq X (xs ++ ys) := by
  rw [seq, seq, seq, __eo_list_concat, get_nil hl, get_nil hl, eo_eq_self hl.ne, requires_true,
    concat_rec hl, List.map_append]

private theorem replaceSeq [LogosFacts] (hl : ListOp .str_concat (nil X)) {ws : List Node}
    {i : Int} (hu : Units ys) (h : replaceAll? ys zs xs i = some ws) :
    __seq_eval_replace_all_rec (seq X xs) (seq X ys) (seq X zs) (.Numeral i) (.Numeral ys.length) =
      seq X ws := by
  induction xs generalizing ws i with
  | nil =>
    cases h
    rw [show seq X [] = nil X from rfl, nil,
      __seq_eval_replace_all_rec.eq_5 _ _ _ _ _ (seq_ne _ _) (seq_ne _ _) (by simp) (by simp)]
  | cons x xs ih =>
    rw [replaceAll?] at h
    rw [seq_cons]
    split at h
    · subst i
      obtain ⟨b, hp, h⟩ := Option.bind_eq_some_iff.mp h
      have hp' := prefixSeq X hu hp
      rw [seq_cons] at hp'
      rw [__seq_eval_replace_all_rec.eq_6 _ _ _ _ _ (seq_ne _ _) (seq_ne _ _) (by simp), hp']
      cases b
      · obtain ⟨l, hrec, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [eo_ite_false, ih hrec, __eo_cons, seq, is_list hl, requires_true]; rfl
      · obtain ⟨l, hrec, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [eo_ite_true]
        change __eo_list_concat _ _ (__seq_eval_replace_all_rec _ _ _ (.Numeral (ys.length - (1 : Int))) _) = _
        rw [ih hrec, appendSeq hl]
    · rename_i hi
      rw [__seq_eval_replace_all_rec.eq_7 _ _ _ _ _ _ (seq_ne _ _) (seq_ne _ _) (by simp)
        (by simp [hi]) (by simp)]
      exact ih h


private theorem revSeq (hl : ListOp .str_concat (nil X)) (xs : List Node) :
    __eo_list_rev (.UOp .str_concat) (seq X xs) = seq X xs.reverse := by
  rw [seq, rev_chain hl, seq, List.map_reverse]

private theorem evalAt [LogosFacts] (C : Context E N X) {n : Node} (h : evalAt? (.Seq E) N n = some m) :
    __seq_eval n.toEo = m.toEo := by
  unfold evalAt? at h
  split at h
  · obtain ⟨xs, hx, hm⟩ := Option.bind_eq_some_iff.mp h
    have V := units C hx
    rw [toEo_spine2 (op := .seq_nth) rfl, __seq_eval.eq_2, V.constEq, requires_true, V.introEq,
      Node.toEo, Const.toEo, __eo_list_nth, seq, is_list C.list, requires_true]
    exact nthSeq X hm
  · obtain ⟨xs, hx, hm⟩ := Option.bind_eq_some_iff.mp h
    have V := units C hx
    rw [toEo_spine1 (op := .str_rev) rfl, __seq_eval.eq_14, V.constEq, requires_true, V.introEq,
      revSeq C.list, finish C hm]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hm⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨hi, ht, _⟩ := parts C hx
    rw [ScopedLemma.toEo_spine3 (op := .str_substr) rfl, __seq_eval.eq_5, hi,
      Node.toEo, Node.toEo, Const.toEo, Const.toEo, __eo_add, native_zplus, extractSeq C ht hy, finish C hm]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hm⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨hi, ht, _⟩ := parts C hx
    rw [toEo_spine2 (op := .str_at) rfl, __seq_eval.eq_13, hi,
      Node.toEo, Const.toEo, __eo_add, native_zplus, extractSeq C ht hy, finish C hm]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hp⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hm⟩ := Option.bind_eq_some_iff.mp hp
    cases hm
    have V := units C hx
    rw [toEo_spine2 (op := .str_prefixof) rfl, __seq_eval.eq_11, V.introEq, (units C hy).introEq,
      prefixSeq X V.units hb, Node.toEo, Const.toEo]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hp⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨b, hb, hm⟩ := Option.bind_eq_some_iff.mp hp
    cases hm
    have V := units C hx
    have W := units C hy
    have hu : Units xs.reverse := by simpa [Units] using V.units
    rw [toEo_spine2 (op := .str_suffixof) rfl, __seq_eval.eq_12, V.constEq, W.constEq, requires_true,
      requires_true, V.introEq, W.introEq, revSeq C.list, revSeq C.list, prefixSeq X hu hb,
      Node.toEo, Const.toEo]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hp⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨i, hi, hm⟩ := Option.bind_eq_some_iff.mp hp
    cases hm
    have V := units C hx
    have W := units C hy
    rw [toEo_spine2 (op := .str_contains) rfl, __seq_eval.eq_6, V.constEq, W.constEq, requires_true,
      requires_true, V.introEq, W.introEq, findSeq X W.units hi, Node.toEo, Const.toEo]
    rfl
  · rename_i s t i
    obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hf⟩ := Option.bind_eq_some_iff.mp hr
    have V := units C hx
    have W := units C hy
    rw [ScopedLemma.toEo_spine3 (op := .str_indexof) rfl, __seq_eval.eq_9, V.constEq, W.constEq,
      requires_true, requires_true, V.introEq, W.introEq, V.len, Node.toEo, Const.toEo,
      __eo_gt, __eo_is_neg, __eo_is_neg, native_zlt, native_zlt, native_zlt]
    by_cases hi : i < 0
    · rw [ite_eq_left (Or.inl hi)] at hf
      cases hf
      rw [decide_eq_true hi, eo_ite_true, Node.toEo, Const.toEo]
    rw [decide_eq_false hi, eo_ite_false]
    by_cases hj : (xs.length : Int) < i
    · rw [ite_eq_left (Or.inr hj)] at hf
      cases hf
      rw [decide_eq_true hj, eo_ite_true, Node.toEo, Const.toEo]
    rw [ite_eq_right (not_or.mpr ⟨hi, hj⟩)] at hf
    obtain ⟨zs, hz, hp⟩ := Option.bind_eq_some_iff.mp hf
    obtain ⟨j, hj', hm⟩ := Option.bind_eq_some_iff.mp hp
    cases hm
    rw [decide_eq_false hj, eo_ite_false, decide_eq_false (by omega : ¬ (xs.length : Int) < 0),
      eo_ite_false, sliceSeq C V.typed hz, findSeq X W.units hj', Node.toEo, Const.toEo]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hf⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨i, hi, hp⟩ := Option.bind_eq_some_iff.mp hf
    have V := units C hx
    have W := units C hy
    rw [ScopedLemma.toEo_spine3 (op := .str_replace) rfl, __seq_eval.eq_7, V.constEq, W.constEq,
      requires_true, requires_true, V.introEq, W.introEq, V.len, W.len, findSeq X W.units hi,
      __eo_is_neg, native_zlt]
    split at hp
    · rename_i hn
      cases hp
      rw [decide_eq_true hn, eo_ite_true]
    · rename_i hn
      obtain ⟨zs, hz, hl⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨l, hleft, hr'⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨r, hright, hm⟩ := Option.bind_eq_some_iff.mp hr'
      rw [decide_eq_false hn, eo_ite_false, eo_ite_false, (parts C hz).1,
        __eo_is_neg, native_zlt, decide_eq_false (by omega : ¬ (xs.length : Int) < 0),
        eo_ite_false, __eo_add, native_zplus, sliceSeq C V.typed hleft, sliceSeq C V.typed hright,
        appendSeq C.list, appendSeq C.list, finish C hm]
  · obtain ⟨xs, hx, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, hp⟩ := Option.bind_eq_some_iff.mp hr
    have V := units C hx
    have W := units C hy
    rw [ScopedLemma.toEo_spine3 (op := .str_replace_all) rfl, __seq_eval.eq_8, V.constEq, requires_true,
      V.introEq, W.introEq, W.len, eo_eq (by simp) (by simp)]
    split at hp
    · rename_i hn
      cases hp
      rw [hn, decide_eq_true (by rfl), eo_ite_true]
    · rename_i hn
      obtain ⟨zs, hz, hl⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨l, hrep, hm⟩ := Option.bind_eq_some_iff.mp hl
      rw [decide_eq_false (by simp only [Term.Numeral.injEq]; change (0 : Int) ≠ (ys.length : Int); omega), eo_ite_false, (parts C hz).1,
        replaceSeq C.list W.units hrep, finish C hm]
  · cases h

theorem eval [LogosFacts] {n m : Node} (h : eval? n = some m) :
    __seq_eval n.toEo = m.toEo := by
  obtain ⟨s, _, hs⟩ := Option.bind_eq_some_iff.mp h
  split at hs
  · rename_i E _
    split at hs
    · cases hs
    · rename_i hC
      obtain ⟨N, hn, he⟩ := Option.bind_eq_some_iff.mp hs
      split at he
      · rename_i ht
        have ht' := (smtTypeF_eq N).symm.trans ht
        have F := nilFacts hn ht'
        have hnil : termTy N.toEo = .Seq E := ht'
        rw [F.toEo, typedNil_seq hC, termTy_seq_empty] at hnil
        have hrt := seqEmpty_inv hnil
        obtain ⟨X, hX⟩ := eoOfSmt_seq hrt
        exact evalAt (X := X) ⟨F, ht', by rw [typedNil_seq hC, hX]; rfl, hX, hrt⟩ he
      · cases he
  · cases hs

end Telos.SeqEval
