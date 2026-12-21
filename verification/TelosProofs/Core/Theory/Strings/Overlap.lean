import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.Overlap
import TelosProofs.Core.Theory.Strings.WordChain
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Arith.ArithRed

/-! Logos accepts the native checks for disjoint string segments. -/

open Eo Smtm SmtEval

namespace Telos.StrOverlap

open Node Template AciProof WordChain ArithRedProof QuantBinderProof

private theorem compatibleEval (x y : List Nat) :
    __str_is_compatible (ofWord x) (ofWord y) = .Boolean (compatible x y) := by
  induction x generalizing y with
  | nil =>
    cases y <;> rfl
  | cons a as ih =>
    cases y with
    | nil => rfl
    | cons b bs =>
      change __str_is_compatible (eoApp2 .str_concat (.String [a]) (ofWord as))
        (eoApp2 .str_concat (.String [b]) (ofWord bs)) = _
      rw [eoApp2, eoApp2, __str_is_compatible.eq_3, eo_eq (by simp) (by simp)]
      by_cases h : a = b
      · subst b
        rw [decide_eq_true rfl, eo_ite_true, ih]
        simp [compatible]
      · have he : Term.String [b] ≠ .String [a] := by simpa [eq_comm] using h
        rw [decide_eq_false he, eo_ite_false, __eo_l_1___str_is_compatible.eq_3,
          show __eo_typeof (.String [a]) = .Apply (.UOp .Seq) (.UOp .Char) from rfl,
          __are_distinct_terms_type.eq_6 _ _ (by simp) (by simp)]
        change __eo_requires (__eo_ite (__eo_eq (.String [a]) (.String [b])) (.Boolean false) (.Boolean true))
          (.Boolean true) (.Boolean false) = _
        rw [eo_eq (by simp) (by simp), decide_eq_false he, eo_ite_false, requires_true]
        simp [compatible, h]

theorem offsetEval (x y : List Nat) :
    __str_overlap_rec (ofWord x) (ofWord y) = .Numeral (offset x y) := by
  induction x with
  | nil =>
    have h := word_ne y
    change __str_overlap_rec WordChain.empty (ofWord y) = _
    unfold __str_overlap_rec
    split <;> simp_all [offset]
  | cons a as ih =>
    have hStep : __str_overlap_rec (ofWord (a :: as)) (ofWord y) =
        __eo_ite (__str_is_compatible (ofWord (a :: as)) (ofWord y)) (.Numeral 0)
          (__eo_add (.Numeral 1) (__str_overlap_rec (ofWord as) (ofWord y))) :=
      __str_overlap_rec.eq_3 _ _ _ (word_ne y)
    rw [hStep, compatibleEval, ih]
    cases h : compatible (a :: as) y
    · rw [eo_ite_false, offset, h]
      change Term.Numeral (1 + (offset as y : Int)) = Term.Numeral ((offset as y + 1 : Nat) : Int)
      rw [Int.natCast_add, Int.add_comm]
      rfl
    · rw [eo_ite_true, offset, h]
      rfl

private theorem strEo (w : List Nat) : (str w).toEo = .String w := by rw [str, toEo, Const.toEo]

private theorem noOverlap (x y : List Nat) (h : disjoint x y = true) :
    __eo_gt (__str_value_len (.String x))
      (__str_overlap_rec (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String x)))
        (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String y)))) = .Boolean false := by
  obtain ⟨hl, ho⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hl
  rw [flatten x (of_decide_eq_true hx), flatten y (of_decide_eq_true hy), offsetEval, beq_iff_eq.mp ho]
  change Term.Boolean (decide ((x.length : Int) < x.length)) = _
  simp

private theorem noOverlapRev (x y : List Nat) (h : disjoint x.reverse y.reverse = true) :
    __eo_gt (__str_value_len (.String x))
      (__str_overlap_rec (__eo_list_rev (.UOp .str_concat)
          (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String x))))
        (__eo_list_rev (.UOp .str_concat)
          (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String y))))) = .Boolean false := by
  obtain ⟨hl, ho⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp hl
  have hx' : (x.length : Int) < 4294967296 := by simpa only [List.length_reverse] using of_decide_eq_true hx
  have hy' : (y.length : Int) < 4294967296 := by simpa only [List.length_reverse] using of_decide_eq_true hy
  rw [flatten x hx', flatten y hy', rev x, rev y, offsetEval, beq_iff_eq.mp ho, List.length_reverse]
  change Term.Boolean (decide ((x.length : Int) < x.length)) = _
  simp

private theorem strTy {n : Node} (h : isString n = true) : n.smtType = .Seq .Char :=
  checkedType_sound (t := .string) (beq_iff_eq.mp h)

private theorem strNe {n : Node} (h : isString n = true) : n.toEo ≠ .Stuck :=
  toEo_ne_stuck (by rw [smtTypeF_eq, strTy h]; decide)

private theorem cat2Eo (a b : Node) (ha : isString a = true) :
    (cat a b).toEo = eoApp2 .str_concat a.toEo (eoApp2 .str_concat b.toEo WordChain.empty) := by
  exact LenConcat.toEo_concat (cs := []) (strTy ha)

private theorem cat3Eo (a b c : Node) (ha : isString a = true) :
    (cat a b (some c)).toEo =
      eoApp2 .str_concat a.toEo (eoApp2 .str_concat b.toEo (eoApp2 .str_concat c.toEo WordChain.empty)) := by
  exact LenConcat.toEo_concat (cs := [c]) (strTy ha)

private theorem containsEo (s t : Node) : (contains s t).toEo = eoApp2 .str_contains s.toEo t.toEo :=
  toEo_k2 rfl s t

private theorem splitResultEo (a b d : Node) : (splitResult a b d).toEo =
    eoApp2 .or (eoApp2 .str_contains a.toEo d.toEo)
      (eoApp2 .or (eoApp2 .str_contains b.toEo d.toEo) (.Boolean false)) := by
  rw [splitResult, mkNode, toEo_chain_const (op := .or) (e := .Boolean false) rfl (by simp)]
  change chain .or (.Boolean false) ([contains a d, contains b d].map Node.toEo) = _
  simp only [List.map_cons, List.map_nil, containsEo, chain_cons]
  rfl

private theorem indexOfEo (s t : Node) : (indexOf s t).toEo =
    .Apply (eoApp2 .str_indexof s.toEo t.toEo) (.Numeral 0) := by
  rw [indexOf, toEo_k3 (op := .str_indexof) rfl, show (Node.const (.integer 0)).toEo = _ from toEo_intC 0]
  rfl

private theorem replaceEo (s t r : Node) : (replace s t r).toEo =
    .Apply (eoApp2 .str_replace s.toEo t.toEo) r.toEo := toEo_k3 rfl _ _ _

private theorem splitEval (a b : Node) (c d : List Nat) (ha : isString a = true) (hb : isString b = true)
    (hc : disjoint c d = true) (hd : disjoint d c = true) :
    let f := eqFormula (contains (cat a (str c) (some b)) (str d)) (splitResult a b (str d))
    __eo_prog_str_overlap_split_ctn f = f := by
  intro f
  dsimp only [f]
  simp only [eqFormula, containsEo, cat3Eo _ _ _ ha, splitResultEo, strEo, eoApp2]
  rw [__eo_prog_str_overlap_split_ctn.eq_1, eo_eq_self (strNe ha), eo_eq_self (strNe hb),
    eo_eq_self (a := .String d) (by simp), noOverlap c d hc, noOverlap d c hd]
  rfl

private theorem containsEval (s t : Node) (c₁ c₂ d₁ d₂ : List Nat)
    (hc : isString (str c₁) = true) (hd : isString (str d₁) = true)
    (hs : isString s = true) (ht : isString t = true) (he : endpoints c₁ d₁ c₂ d₂ = true) :
    let pat := cat (str d₁) t (some (str d₂))
    let f := eqFormula (contains (cat (str c₁) s (some (str c₂))) pat) (contains s pat)
    __eo_prog_str_overlap_endpoints_ctn f = f := by
  obtain ⟨hpre, hpost⟩ := Bool.and_eq_true_iff.mp he
  intro pat f
  dsimp only [f, pat]
  simp only [eqFormula, containsEo, cat3Eo _ _ _ hc, cat3Eo _ _ _ hd, strEo, eoApp2]
  rw [__eo_prog_str_overlap_endpoints_ctn.eq_1, eo_eq_self (strNe hs), eo_eq_self (strNe ht),
    eo_eq_self (a := .String d₁) (by simp), eo_eq_self (a := .String d₂) (by simp),
    noOverlap c₁ d₁ hpre, noOverlapRev c₂ d₂ hpost]
  rfl

private theorem indexofEval (s t : Node) (c d : List Nat) (hs : isString s = true) (ht : isString t = true)
    (he : disjoint c.reverse d.reverse = true) :
    let pat := cat t (str d)
    let f := eqFormula (indexOf (cat s (str c)) pat) (indexOf s pat)
    __eo_prog_str_overlap_endpoints_indexof f = f := by
  intro pat f
  dsimp only [f, pat]
  simp only [eqFormula, indexOfEo, cat2Eo _ _ hs, cat2Eo _ _ ht, strEo, eoApp2]
  rw [__eo_prog_str_overlap_endpoints_indexof.eq_1, eo_eq_self (strNe hs), eo_eq_self (strNe ht),
    eo_eq_self (a := .String d) (by simp), noOverlapRev c d he]
  rfl

private theorem replaceEval (s t r : Node) (c₁ c₂ d₁ d₂ : List Nat)
    (hc : isString (str c₁) = true) (hd : isString (str d₁) = true)
    (hs : isString s = true) (ht : isString t = true) (hr : isString r = true)
    (he : endpoints c₁ d₁ c₂ d₂ = true) :
    let pat := cat (str d₁) t (some (str d₂))
    let f := eqFormula (replace (cat (str c₁) s (some (str c₂))) pat r)
      (cat (str c₁) (replace s pat r) (some (str c₂)))
    __eo_prog_str_overlap_endpoints_replace f = f := by
  obtain ⟨hpre, hpost⟩ := Bool.and_eq_true_iff.mp he
  intro pat f
  dsimp only [f, pat]
  simp only [eqFormula, replaceEo, cat3Eo _ _ _ hc, cat3Eo _ _ _ hd, strEo, eoApp2]
  rw [__eo_prog_str_overlap_endpoints_replace.eq_1, eo_eq_self (strNe hs), eo_eq_self (strNe ht),
    eo_eq_self (strNe hr), eo_eq_self (a := .String c₁) (by simp), eo_eq_self (a := .String c₂) (by simp),
    eo_eq_self (a := .String d₁) (by simp), eo_eq_self (a := .String d₂) (by simp),
    noOverlap c₁ d₁ hpre, noOverlapRev c₂ d₂ hpost]
  rfl

private theorem eval {rule : Rule} {n m : Node} (h : rhs? rule n = some m) :
    __eo_cmd_step_proven CState.nil rule.ruleId.toCpc (.cons (eqFormula n m) .nil) .nil = eqFormula n m := by
  unfold rhs? at h
  split at h
  · rename_i a c b d
    split at h
    next hs =>
      cases h
      obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := by simpa only [Bool.and_eq_true] using hs
      exact splitEval a b c d ha hb hc hd
    next => cases h
  · rename_i c₁ s c₂ d₁ t d₂
    split at h
    next hs =>
      cases h
      obtain ⟨⟨⟨⟨hc, hd⟩, hS⟩, hT⟩, he⟩ := by simpa only [Bool.and_eq_true] using hs
      exact containsEval s t c₁ c₂ d₁ d₂ hc hd hS hT he
    next => cases h
  · rename_i s c t d
    split at h
    next hs =>
      cases h
      obtain ⟨⟨hS, hT⟩, he⟩ := by simpa only [Bool.and_eq_true] using hs
      exact indexofEval s t c d hS hT he
    next => cases h
  · rename_i c₁ s c₂ d₁ t d₂ r
    split at h
    next hs =>
      cases h
      obtain ⟨⟨⟨⟨⟨hc, hd⟩, hS⟩, hT⟩, hr⟩, he⟩ := by simpa only [Bool.and_eq_true] using hs
      exact replaceEval s t r c₁ c₂ d₁ d₂ hc hd hS hT hr he
    next => cases h
  · cases h

theorem provesEq [LogosFacts] {rule : Rule} {n m : Node} (h : Ok rule n m) : ProvesEq (cmds rule n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩ (hr := by cases rule <;> rfl))
    (eval (beq_iff_eq.mp hs)) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.StrOverlap
