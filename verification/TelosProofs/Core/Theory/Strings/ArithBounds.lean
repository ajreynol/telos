import TelosProofs.Core.Theory.Strings.ArithPolynomial
import TelosProofs.Core.Node.EoNe
import TelosProofs.Core.Step.Lemma

/-! CPC accepts the arithmetic bounds checked on nodes. -/

open Eo Smtm SmtEval

namespace Telos.ArithBounds

open Node Template AciProof

private theorem alive {x : Node} (h : x.smtTypeF = .Int) : x.toEo ≠ .Stuck :=
  toEo_ne_stuck (by rw [h]; simp)

private theorem numEo (i : Int) : (num i).toEo = .Numeral i := by
  simp [num, Node.toEo, Const.toEo]

private theorem numTy (i : Int) : (num i).smtTypeF = .Int := by
  rw [smtTypeF_eq, smtType, toSmt, numEo]
  change __smtx_typeof (.Numeral i) = _
  rw [__smtx_typeof.eq_def]

private theorem lenEo (s : Node) : (len s).toEo = .Apply (.UOp .str_len) s.toEo :=
  toEo_spine1 rfl _

private theorem subEo (x y : Node) :
    (sub x y).toEo = .Apply (.Apply (.UOp .neg) x.toEo) y.toEo :=
  toEo_spine2 rfl _ _

private theorem addEo {x : Node} (hx : x.smtTypeF = .Int) (y : Node) :
    (add x y).toEo = .Apply (.Apply (.UOp .plus) x.toEo)
      (.Apply (.Apply (.UOp .plus) y.toEo) (.Numeral 0)) := by
  rw [smtTypeF_eq] at hx
  change __smtx_typeof (__eo_to_smt x.toEo) = .Int at hx
  rw [add, mkNode, Node.toEo_app]
  simp [Op.eoShape, show Kind.ADD.eoShape = .rightAssocNil .plus .typed from rfl,
    AppShape.toEo, Nil.eval, typedNil, hx, typedNilOfType, eoRightAssocNil, eoApp2]

private theorem geTrue {a b : Node} (h : ge a b = true) :
    __str_arith_entail_simple_pred (.Apply (.Apply (.UOp .geq) a.toEo) b.toEo) = .Boolean true := by
  have t := polynomialTrue h
  rw [subEo] at t
  rw [__str_arith_entail_simple_pred, t]

private theorem geBool {a b : Node} (h : polynomial false (sub a b) = true) :
    ∃ v, __str_arith_entail_simple_pred (.Apply (.Apply (.UOp .geq) a.toEo) b.toEo) = .Boolean v := by
  obtain ⟨v, hv, _⟩ := polynomialResult h
  rw [subEo] at hv
  exact ⟨v, by rw [__str_arith_entail_simple_pred, hv]⟩

private theorem same {a : Term} (ha : a ≠ .Stuck) : __eo_eq a a = .Boolean true :=
  PolyNorm.eo_eq_self ha

private theorem diff {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) (hne : a ≠ b) :
    __eo_eq a b = .Boolean false := by
  rw [eo_eq ha hb, decide_eq_false (Ne.symm hne)]

private theorem substrOk {s i c y : Node} {u : Bool} (hi : i.smtTypeF = .Int)
    (hc : c.smtTypeF = .Int) (hy : y.toEo ≠ .Stuck) (h : substr s i c y u = true) :
    __str_arith_entail_is_approx_len
      (.Apply (.Apply (.Apply (.UOp .str_substr) s.toEo) i.toEo) c.toEo)
      y.toEo (.Boolean u) = .Boolean true := by
  rw [__str_arith_entail_is_approx_len.eq_3 _ _ _ _ _ hy (by simp)]
  unfold substr at h
  dsimp only at h
  split at h
  · next he =>
    rw [beq_iff_eq] at he
    subst y
    rw [same hy, eo_ite_true]
    cases u
    · rw [eo_ite_false, polynomialTrue h]
    · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
      have hp := geTrue h₂
      rw [lenEo, addEo hi] at hp
      rw [eo_ite_true, polynomialTrue h₁, hp]; rfl
  · obtain ⟨hne, h⟩ := Bool.and_eq_true_iff.mp h
    rw [diff hy (alive hc) (EoNeProof.eoNe_sound hne), eo_ite_false]
    split at h
    · next he =>
      rw [beq_iff_eq] at he
      subst y
      cases u
      · rw [lenEo, same (by simp), eo_ite_true]; rfl
      · contradiction
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl,htest⟩ := h
      rw [subEo, lenEo, diff (by simp) (by simp) (by simp), eo_ite_false,
        same (by simp), eo_ite_true]
      cases u
      · have hp := geTrue htest
        rw [lenEo] at hp
        rw [eo_ite_false, hp]
      · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp htest
        have hp := geTrue h₂
        rw [addEo hi, lenEo] at hp
        rw [eo_ite_true, polynomialTrue h₁, hp]; rfl

private theorem replaceOk {s t r y : Node} {u : Bool} (hs : (len s).smtTypeF = .Int)
    (hy : y.toEo ≠ .Stuck) (h : replace s t r y u = true) :
    __str_arith_entail_is_approx_len
      (.Apply (.Apply (.Apply (.UOp .str_replace) s.toEo) t.toEo) r.toEo)
      y.toEo (.Boolean u) = .Boolean true := by
  rw [__str_arith_entail_is_approx_len.eq_4 _ _ _ _ _ hy (by simp)]
  unfold replace at h
  dsimp only at h
  split at h
  · next he =>
    rw [beq_iff_eq] at he
    subst y
    rw [lenEo, same (by simp), eo_ite_true]
    cases u
    · have hp := geTrue h
      rw [lenEo, lenEo] at hp
      rw [eo_ite_false, hp]
    · rw [eo_ite_true]
      simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · obtain ⟨v,hv⟩ := geBool h₂
        have hp := geTrue h₁
        rw [lenEo, lenEo] at hv hp
        rw [hp, hv]; cases v <;> rfl
      · obtain ⟨v,hv⟩ := geBool h₁
        have hp := geTrue h₂
        rw [lenEo, lenEo] at hv hp
        rw [hv, hp]; cases v <;> rfl
  · cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h <;> subst y
    · rw [addEo hs, lenEo, lenEo, diff (by simp) (by simp) (by simp), eo_ite_false,
        same (by simp), eo_ite_true]; rfl
    · rw [subEo, lenEo, lenEo, diff (by simp) (by simp) (by simp), eo_ite_false,
        diff (by simp) (by simp) (by simp), eo_ite_false, same (by simp), eo_ite_true]

private theorem fromIntOk {i y : Node} {u : Bool} (hi : i.smtTypeF = .Int)
    (hy : y.toEo ≠ .Stuck) (h : fromInt i y u = true) :
    __str_arith_entail_is_approx_len (.Apply (.UOp .str_from_int) i.toEo)
      y.toEo (.Boolean u) = .Boolean true := by
  rw [__str_arith_entail_is_approx_len.eq_5 _ _ _ hy (by simp)]
  cases u
  · simp only [fromInt, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · next he =>
      rw [beq_iff_eq] at he
      subst y
      rw [addEo hi, numEo, same (by simp), eo_ite_true, polynomialTrue h]; rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hg⟩ := h
      have hp := polynomialTrue hg
      rw [subEo, addEo (numTy 0), numEo, numEo] at hp
      rw [diff hy (by simp) (by intro e; have := congrArg sizeOf e; simp at this; omega),
        eo_ite_false, same hy, eo_ite_true, __str_arith_entail_simple_pred, hp]; rfl
  · simp only [fromInt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hn⟩, hp⟩ := h
    have he := EoNeProof.eoNe_sound hn
    rw [numEo] at he
    rw [numEo, diff (by simp) (by simp) (by simp), eo_ite_false,
      diff (by simp) (alive hi) he, eo_ite_false, same (by simp), eo_ite_true, polynomialTrue hp]; rfl

private theorem approxOf {a b : Term} {u : Bool} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck)
    (h : __eo_l_1___str_arith_entail_is_approx a b (.Boolean u) = .Boolean true) :
    __str_arith_entail_is_approx a b (.Boolean u) = .Boolean true := by
  rw [__str_arith_entail_is_approx.eq_4 _ _ _ ha hb (by simp), eo_eq ha hb, h]
  cases decide (b = a) <;> rfl

private theorem approxRefl {a : Term} (ha : a ≠ .Stuck) :
    __str_arith_entail_is_approx a a (.Boolean true) = .Boolean true := by
  rw [__str_arith_entail_is_approx.eq_4 _ _ _ ha ha (by simp), same ha, eo_ite_true]

private theorem lengthOk {s y : Node} {u : Bool} (hy : y.toEo ≠ .Stuck) (h : lengthBound s y u = true) :
    __str_arith_entail_is_approx_len s.toEo y.toEo (.Boolean u) = .Boolean true := by
  unfold lengthBound at h
  split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  · rw [ScopedLemma.toEo_spine3 (op := .str_substr) rfl]
    exact substrOk (checked_smtTypeF h.1.1) (checked_smtTypeF h.1.2) hy h.2
  · rw [ScopedLemma.toEo_spine3 (op := .str_replace) rfl]
    exact replaceOk (checked_smtTypeF h.1) hy h.2
  · rw [toEo_spine1 (op := .str_from_int) rfl]
    exact fromIntOk (checked_smtTypeF h.1) hy h.2

private theorem boundOk {x y : Node} {u : Bool} (h : bound x y u = true) :
    __str_arith_entail_is_approx x.toEo y.toEo (.Boolean u) = .Boolean true := by
  unfold bound at h
  obtain ⟨ht, he⟩ := Bool.and_eq_true_iff.mp h
  have hy := alive (checked_smtTypeF (t := .integer) (beq_iff_eq.mp ht))
  split at he
  · rw [toEo_spine1 (op := .str_len) rfl]
    apply approxOf (by simp) hy
    rw [__eo_l_1___str_arith_entail_is_approx.eq_3 _ _ _ hy (by simp)]
    exact lengthOk hy he
  · rw [ScopedLemma.toEo_spine3 (op := .str_indexof) rfl]
    apply approxOf (by simp) hy
    rw [__eo_l_1___str_arith_entail_is_approx.eq_4 _ _ _ _ _ hy (by simp)]
    cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    · rcases he with rfl | ⟨rfl,hg⟩
      · rw [lenEo, diff (by simp) (by simp) (by simp), eo_ite_false, same (by simp), eo_ite_true]; rfl
      · have hp := geTrue hg
        rw [lenEo, lenEo] at hp
        rw [subEo, lenEo, lenEo, diff (by simp) (by simp) (by simp), eo_ite_false,
          diff (by simp) (by simp) (by simp), eo_ite_false, same (by simp), eo_ite_true, hp]; rfl
    · subst y
      rw [numEo, same (by simp), eo_ite_true]
  · rw [toEo_spine1 (op := .str_to_int) rfl]
    apply approxOf (by simp) hy
    rw [__eo_l_1___str_arith_entail_is_approx.eq_5 _ _ _ hy (by simp)]
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [numEo, same (by simp), eo_ite_true]
  · contradiction

private theorem scaled (i : Int) (a : Node) :
    (Node.app (.kind .MULT) #[.const (.integer i), a]).toEo =
      .Apply (.Apply (.UOp .mult) (.Numeral i))
        (.Apply (.Apply (.UOp .mult) a.toEo) (.Numeral 1)) := by
  have hi := numTy i
  rw [smtTypeF_eq] at hi
  change __smtx_typeof (__eo_to_smt (num i).toEo) = .Int at hi
  change (Node.app (.kind .MULT) #[num i, a]).toEo = _
  rw [PolyNorm.toEo_mult]
  rw [numEo] at hi
  simp [typedNil, hi, typedNilOfType, eoRightAssocNil, eoApp2, numEo]

private theorem signed {i : Int} {a b : Node} (hb : bound a b (decide (0 ≤ i)) = true) :
    __eo_ite (__eo_is_neg (.Numeral i))
      (__str_arith_entail_is_approx a.toEo b.toEo (__eo_not (.Boolean true)))
      (__str_arith_entail_is_approx a.toEo b.toEo (.Boolean true)) = .Boolean true := by
  have hap := boundOk hb
  by_cases hi : i < 0
  · rw [decide_eq_false (not_le.mpr hi)] at hap
    rw [show __eo_is_neg (.Numeral i) = .Boolean true by simp [__eo_is_neg, native_zlt, hi],
      eo_ite_true]
    exact hap
  · rw [decide_eq_true (not_lt.mp hi)] at hap
    rw [show __eo_is_neg (.Numeral i) = .Boolean false by simp [__eo_is_neg, native_zlt, hi],
      eo_ite_false, hap]

private theorem summandOk {x y : Node} (h : summand x y = true) :
    __str_arith_entail_is_approx x.toEo y.toEo (.Boolean true) = .Boolean true := by
  simp only [summand, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hx, _⟩, he | he⟩ := h
  · subst y; exact approxRefl (alive (checked_smtTypeF hx))
  split at he
  · next =>
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, hb⟩ := he
    rw [scaled, scaled]
    apply approxOf (by simp) (by simp)
    rw [__eo_l_1___str_arith_entail_is_approx.eq_7 _ _ _ _ _ (by simp), same (by simp), requires_true]
    exact signed hb
  · exact boundOk he

private def sum (xs : List Node) := eoRightAssocNil .plus (.Numeral 0) (xs.map Node.toEo)

private theorem pairsOk {xs ys : List Node} (h : pairs xs ys = true) :
    __str_arith_entail_is_approx (sum xs) (sum ys) (.Boolean true) = .Boolean true := by
  fun_induction pairs xs ys with
  | case1 => exact approxRefl (by simp [sum, eoRightAssocNil])
  | case2 x xs y ys ih =>
    obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
    apply approxOf (by simp [sum, eoRightAssocNil, eoApp2]) (by simp [sum, eoRightAssocNil, eoApp2])
    change __eo_l_1___str_arith_entail_is_approx
      (.Apply (.Apply (.UOp .plus) x.toEo) (sum xs)) (.Apply (.Apply (.UOp .plus) y.toEo) (sum ys)) _ = _
    rw [__eo_l_1___str_arith_entail_is_approx.eq_6 _ _ _ _ _ (by simp), summandOk hx, ih ht]; rfl
  | case3 => contradiction

private theorem sumEo {a : Node} (ha : a.smtTypeF = .Int) (b : Node) (cs : List Node) :
    (Node.app (.kind .ADD) ⟨a :: b :: cs⟩).toEo = sum (a :: b :: cs) := by
  rw [smtTypeF_eq] at ha
  change __smtx_typeof (__eo_to_smt a.toEo) = .Int at ha
  rw [PolyNorm.toEo_add]
  simp [sum, typedNil, ha, typedNilOfType]

private theorem lowerOk {x y : Node} (h : lower x y = true) :
    __str_arith_entail_is_approx x.toEo y.toEo (.Boolean true) = .Boolean true := by
  unfold lower at h
  split at h
  · have hh := (Bool.and_eq_true_iff.mp h).1
    simp only [summand, Bool.and_eq_true, beq_iff_eq] at hh
    rw [sumEo (checked_smtTypeF hh.1.1), sumEo (checked_smtTypeF hh.1.2)]
    exact pairsOk h
  · exact summandOk h

private theorem predEo (x : Node) :
    (Node.app (.kind .GEQ) #[x, .const (.integer 0)]).toEo =
      .Apply (.Apply (.UOp .geq) x.toEo) (.Numeral 0) := by
  change (Node.app (.kind .GEQ) #[x, num 0]).toEo = _
  rw [toEo_spine2 rfl, numEo]

theorem provesEq [LogosFacts] {approx : Bool} {n m : Node} (h : check approx n m = true) :
    ProvesEq (StaticProc.cmds (.arithString approx) n m) n m := by
  unfold check at h
  obtain ⟨ht, hstep⟩ := Bool.and_eq_true_iff.mp h
  have heq : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact checkedBool_sound ht
  rw [StaticProc.cmds]
  split at hstep
  · cases approx
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hstep
      obtain ⟨rfl, hp⟩ := hstep
      refine provesEq_one (cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, heq]; simp, trivial⟩) ?_ heq
      change __eo_prog_arith_string_pred_entail (eqFormula _ _) = _
      rw [eqFormula, eoApp2, predEo, show mkTrue.toEo = .Boolean true by simp [mkTrue, toEo, Const.toEo],
        __eo_prog_arith_string_pred_entail, polynomialTrue hp, requires_true]
    · simp only [↓reduceIte] at hstep
      split at hstep
      · obtain ⟨hl,hg⟩ := Bool.and_eq_true_iff.mp hstep
        have hp := geTrue hg
        rw [numEo] at hp
        refine provesEq_one (cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, heq]; simp, trivial⟩) ?_ heq
        change __eo_prog_arith_string_pred_safe_approx (eqFormula _ _) = _
        rw [eqFormula, eoApp2, predEo, predEo, __eo_prog_arith_string_pred_safe_approx,
          lowerOk hl, hp, requires_true, requires_true]
      · contradiction
  · contradiction

end Telos.ArithBounds
