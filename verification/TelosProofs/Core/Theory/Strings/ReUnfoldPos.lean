import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Theory.Strings.ReUnfoldNeg

/-! Positive membership. The component calculation returns both the string
concatenation and the conjunction of the new memberships. -/

namespace Telos.ReUnfold

open Eo Smtm Node Template ScopedLemma ReSigma AciProof

/-! ## Recognizing `str.to_re` in a component -/

private def IsLiteral (t : Term) (x : Option Node) : Prop :=
  t ≠ .UOp .str_to_re ∧ match x with
    | some a => t = .Apply (.UOp .str_to_re) a.toEo
    | none => ∀ u, t ≠ .Apply (.UOp .str_to_re) u

private theorem foldOther {f : Term} (hf : IsLiteral f none) (xs : List Term) :
    IsLiteral (xs.foldl Term.Apply f) none := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    apply ih
    simp [IsLiteral, hf.1]

private def OtherShape : AppShape → Prop
  | .spine f _ => IsLiteral f none
  | .typedList op => op ≠ .str_to_re
  | _ => True

private theorem shapeOther {shape : AppShape} (xs : List Term)
    (h : OtherShape shape) : IsLiteral (shape.toEo xs) none := by
  cases shape with
  | spine f ar =>
    simp only [AppShape.toEo]
    split
    · exact foldOther h _
    · simp [IsLiteral]
  | rightAssocNil op nil =>
    simp only [AppShape.toEo]
    split
    · cases xs <;> simp_all [IsLiteral, eoRightAssocNil, eoApp2]
    · simp [IsLiteral]
  | typedList op =>
    change op ≠ .str_to_re at h
    simp only [AppShape.toEo]
    split <;> simp [IsLiteral, eoApp1, h]
  | binderList => cases xs <;> simp [IsLiteral, AppShape.toEo, eoList]
  | binder op => unfold AppShape.toEo; split <;> first | contradiction | simp [IsLiteral, eoApp2]
  | none => simp [IsLiteral, AppShape.toEo]

private theorem kindOther {k : Kind} (hk : k ≠ .STRING_TO_REGEXP) (xs : List Term) :
    IsLiteral (k.eoShape.toEo xs) none := by
  apply shapeOther
  cases k <;> first | contradiction | simp [Kind.eoShape, OtherShape, IsLiteral]

private theorem appliedOther {f : Term} (hf : f ≠ .UOp .str_to_re) (ar : Arity)
    (x : Term) (xs : List Term) : IsLiteral ((AppShape.spine f ar).toEo (x :: xs)) none := by
  simp only [AppShape.toEo]
  split
  · exact foldOther (f := .Apply f x) (by simp [IsLiteral, hf]) xs
  · simp [IsLiteral]

private theorem literalEo (n : Node) : IsLiteral n.toEo (literal? n) := by
  cases n with
  | const c =>
    rw [Node.toEo, literal?] <;> try simp
    unfold Const.toEo
    split <;> simp [IsLiteral]
  | var | boundVar => rw [Node.toEo, literal?] <;> simp [IsLiteral]
  | skolem id cs =>
    rw [Node.toEo, literal?] <;> try simp
    unfold SkolemId.toEo
    split
    · simp [IsLiteral]
    · simp [IsLiteral]
    · have h (j : SkolemId) : OtherShape j.eoShape := by
        cases j <;> simp [OtherShape, SkolemId.eoShape, IsLiteral]
      exact shapeOther _ (h _)
  | app op cs =>
    rw [toEo_app]
    cases op with
    | kind k =>
      by_cases hk : k = .STRING_TO_REGEXP
      · subst k
        obtain ⟨_ | ⟨x, _ | ⟨y, xs⟩⟩⟩ := cs
        all_goals simp [literal?, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, IsLiteral]
      · rw [literal?] <;> first | exact kindOther hk _ | simp_all
    | indexed k is =>
      rw [literal?] <;> try simp
      apply shapeOther
      simp only [Op.eoShape]
      unfold indexedEoShape
      split <;> simp [OtherShape, IsLiteral]
    | node k f =>
      have hf := literalEo f
      obtain ⟨_ | ⟨x, xs⟩⟩ := cs
      · by_cases hk : k = .APPLY_CONSTRUCTOR
        · subst k
          rw [literal?]
          exact hf
        · rw [literal?] <;> try simp_all
          simp only [Op.eoShape]
          unfold nodeEoShape
          split <;> try contradiction
          · split <;> simp [AppShape.toEo, Arity.accepts, IsLiteral]
          all_goals simp [AppShape.toEo, Arity.accepts, IsLiteral]
      · rw [literal?] <;> try simp
        simp only [Op.eoShape]
        unfold nodeEoShape
        split <;> first | exact appliedOther hf.1 _ _ _ | apply shapeOther; simp [OtherShape, IsLiteral]
termination_by sizeOf n
decreasing_by simp; omega

/-! ## Building the pair of lists -/

private def conditions (ms : List Node) := chain .and (.Boolean true) (ms.map Node.toEo)

private def pair (xs ms : List Node) : Term :=
  .Apply (.Apply (.UOp ._at__at_pair) (LenConcat.tail xs)) (conditions ms)

private theorem componentEo (s r : Node) (i : Nat) : (component s r i).toEo =
    .UOp3 ._at_re_unfold_pos_component s.toEo r.toEo (.Numeral i) := by
  rw [component, skolem_toEo]
  simp [SkolemId.toEo, const_int_toEo]

private theorem advance (i : Nat) : __eo_add (.Numeral i) (.Numeral 1) = .Numeral (↑(i + 1 : Nat)) := by
  simp [__eo_add, SmtEval.native_zplus]

private theorem parts_cons (s r : Node) (i : Nat) (a : Node) (rs : List Node) :
    parts s r i (a :: rs) =
      let (xs, ms) := parts s r (i + 1) rs
      match literal? a with
      | some x => (x :: xs, ms)
      | none => (component s r i :: xs, membership (component s r i) a :: ms) := rfl

private theorem partsEval {s r : Node} (hs : s.toEo ≠ .Stuck) (hr : r.toEo ≠ .Stuck)
    {rs xs ms : List Node} {i : Nat} (h : parts s r i rs = (xs, ms)) :
    __re_unfold_pos_concat_rec s.toEo (reChain rs) r.toEo (.Numeral i) = pair xs ms := by
  induction rs generalizing i xs ms with
  | nil =>
    cases h
    change __re_unfold_pos_concat_rec _ epsilon _ _ = _
    rw [__re_unfold_pos_concat_rec.eq_4 _ _ _ hs hr (by simp)]
    rfl
  | cons a rs ih =>
    generalize hp : parts s r (i + 1) rs = p
    obtain ⟨ys, ns⟩ := p
    have ht := ih hp
    have hns : conditions ns ≠ .Stuck := chain_ne isOp_and.list _
    have ha := (literalEo a).2
    rw [reChain_cons]
    cases hl : literal? a with
    | some x =>
      simp only [parts_cons, hp, hl] at h
      cases h
      rw [hl] at ha
      change a.toEo = .Apply (.UOp .str_to_re) x.toEo at ha
      rw [ha, __re_unfold_pos_concat_rec.eq_5 _ _ _ _ _ hs hr (by simp), advance, ht]
      simp only [pair, __pair_first, __pair_second, mkApp, ne_eq, reduceCtorEq, LenConcat.tail_ne,
        hns, not_false_eq_true]
      rfl
    | none =>
      simp only [parts_cons, hp, hl] at h
      cases h
      rw [hl] at ha
      change ∀ x, a.toEo ≠ .Apply (.UOp .str_to_re) x at ha
      rw [__re_unfold_pos_concat_rec.eq_6 _ _ _ _ _ ha hs hr (by simp), advance, ht]
      simp only [pair, __pair_first, __pair_second, mkApp, ne_eq, reduceCtorEq, LenConcat.tail_ne,
        hns, not_false_eq_true, ← componentEo]
      rw [show conditions (membership (component s r i) a :: ns) =
        Term.Apply (.Apply (.UOp .and) (membership (component s r i) a).toEo) (conditions ns) from rfl,
        membershipEo]
      rfl

private theorem wholeEval {s a b : Node} {rs xs ms : List Node} (hs : s.toEo ≠ .Stuck)
    (h : parts s (mkNode .REGEXP_CONCAT (a :: b :: rs).toArray) 0 (a :: b :: rs) = (xs, ms)) :
    __re_unfold_pos_concat_rec s.toEo (reChain (a :: b :: rs)) (reChain (a :: b :: rs)) (.Numeral 0) =
      pair xs ms := by
  have hr : (mkNode .REGEXP_CONCAT (a :: b :: rs).toArray).toEo ≠ .Stuck := by
    rw [concatEo, reChain_cons]; simp
  have he := partsEval hs hr h
  rw [concatEo] at he
  exact he

private theorem conditionsEo (x y : Node) (ys : List Node) :
    (mkNode .AND (x :: y :: ys).toArray).toEo =
      .Apply (.Apply (.UOp .and) x.toEo) (conditions (y :: ys)) :=
  toEo_chain_const rfl (by simp)

private theorem catPos {s a b c : Node} {rs : List Node} (hs : s.toEo ≠ .Stuck)
    (h : posCat s (a :: b :: rs) = some c) :
    __mk_re_unfold_pos s.toEo (reChain (a :: b :: rs)) = c.toEo := by
  unfold posCat at h
  generalize hp : parts s (mkNode .REGEXP_CONCAT (a :: b :: rs).toArray) 0 (a :: b :: rs) = p at h
  obtain ⟨xs, ms⟩ := p
  dsimp only at h
  split at h
  · rename_i x y ys
    split at h
    · rename_i hx
      cases h
      have hx : x.smtType = .Seq .Char := checkedType_sound hx
      rw [reChain_cons, __mk_re_unfold_pos.eq_3 _ _ _ hs, ← reChain_cons, wholeEval hs hp]
      have hcat : (mkNode .STRING_CONCAT (x :: y :: ys).toArray).toEo = LenConcat.tail (x :: y :: ys) :=
        LenConcat.toEo_concat hx
      cases ms with
      | nil =>
        simp only [List.isEmpty_nil, ite_true, eq_toEo, pair, __pair_first, __pair_second,
          mkApp, ne_eq, reduceCtorEq, LenConcat.tail_ne, not_false_eq_true]
        change __eo_ite (__eo_eq (.Boolean true) (.Boolean true)) _ _ = _
        rw [eqSelf (by simp), eo_ite_true, hcat]
      | cons m ms =>
        have hn : conditions (m :: ms) ≠ .Stuck := chain_ne isOp_and.list _
        have he : __eo_eq (conditions (m :: ms)) (.Boolean true) = .Boolean false := by
          rw [eo_eq hn (by simp)]
          simp [conditions, chain_cons]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, conditionsEo, eq_toEo,
          pair, __pair_first, __pair_second, he, eo_ite_false, mkApp, ne_eq, reduceCtorEq,
          LenConcat.tail_ne, hn, not_false_eq_true]
        rw [hcat]
    · cases h
  · cases h

/-! ## A star expands to three nonliteral components -/

private theorem starPos {s a c : Node} (hs : s.toEo ≠ .Stuck) (ha : a.toEo ≠ .Stuck)
    (hc : posCat s (expansion a) = some c) :
    __mk_re_unfold_pos s.toEo (star a).toEo =
      (mkNode .OR #[eqNode s empty, membership s a, c]).toEo := by
  let d := mkNode .REGEXP_DIFF #[a, mkNode .STRING_TO_REGEXP #[empty]]
  let r := mkNode .REGEXP_CONCAT (expansion a).toArray
  let k := component s r
  let ms := [membership (k 0) d, membership (k 1) (star a), membership (k 2) d]
  have hp : parts s r 0 [d, star a, d] = ([k 0, k 1, k 2], ms) := by
    simp [parts, d, literal?, ReSigma.star, mkNode, k, ms]
  have he := wholeEval (a := d) (b := star a) (rs := [d]) hs hp
  have hd : d.toEo = .Apply (.Apply (.UOp .re_diff) a.toEo) epsilon := by
    have hl : (mkNode .STRING_TO_REGEXP #[empty]).toEo = epsilon := by
      rw [show (mkNode .STRING_TO_REGEXP #[empty]).toEo =
        Term.Apply (.UOp .str_to_re) empty.toEo from toEo_spine1 rfl _, emptyEo]
    rw [← hl]
    exact toEo_spine2 rfl _ _
  have hx := catPos (a := d) (b := star a) (rs := [d]) hs hc
  rw [reChain_cons, __mk_re_unfold_pos.eq_3 _ _ _ hs, ← reChain_cons, he] at hx
  have hn : conditions ms ≠ .Stuck := chain_ne isOp_and.list _
  have hne : __eo_eq (conditions ms) (.Boolean true) = .Boolean false := by
    rw [eo_eq hn (by simp)]
    simp [conditions, ms, chain_cons]
  simp only [pair, __pair_first, __pair_second, hne, eo_ite_false, mkApp, ne_eq, reduceCtorEq,
    LenConcat.tail_ne, hn, not_false_eq_true] at hx
  simp only [reChain_cons, hd, starEo, show reChain [] = epsilon from rfl, epsilon] at he
  rw [starEo, __mk_re_unfold_pos.eq_2 _ _ hs, he, or3_toEo, eq_toEo, emptyEo, membershipEo, ← hx]
  simp only [pair, LenConcat.tail, typedNilOfType, List.map_cons, List.map_nil, eoRightAssocNil, eoApp2]
  rw [__mk_re_unfold_pos_star.eq_3 _ _ _ _ _ _ hs ha]

theorem pos_provesEq [LogosFacts] {s r c n m : Node}
    (h : (StaticProc.reUnfoldPos s r c).Ok n m) :
    ProvesEq ((StaticProc.reUnfoldPos s r c).cmds n m) n m := by
  obtain ⟨rfl, rfl, hc, hok⟩ := h
  obtain ⟨hH, hC, hs, ht, hcl⟩ := ok_sound hok
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hH hcl ?_ hC
  show __eo_prog_re_unfold_pos (Proof.pf _) = _
  simp only [hyp, ite_true, nth0, membershipEo, __eo_prog_re_unfold_pos.eq_1]
  unfold pos? at hc
  split at hc
  · rename_i a b rs
    change __mk_re_unfold_pos _ (mkNode .REGEXP_CONCAT (a :: b :: rs).toArray).toEo = _
    rw [concatEo]
    exact catPos hs hc
  · rename_i a
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
    exact starPos hs (ht a (by simp [getChildren])) hc'
  · cases hc

end Telos.ReUnfold
