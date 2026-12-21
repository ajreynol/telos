import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Theory.Strings.ListRewrite

/-! Reconstruct the two list arguments around a pair of regex operands.
CPC drops the concatenation when a contraction leaves just one operand. -/

open Eo Smtm SmtEval

namespace Telos.ReConcat

open Node Template AciProof
open ReSigma (star)

private abbrev eps : Term := .Apply (.UOp .str_to_re) (.String [])

private def tail (xs : List Node) : Term :=
  eoRightAssocNil .re_concat (.Apply (.UOp .str_to_re) (.String [])) (xs.map Node.toEo)

private theorem listOp : ListOp .re_concat eps :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

private theorem tail_ne (xs : List Node) : tail xs ≠ .Stuck := chain_ne listOp _

private theorem tail_type {xs : List Node} (h : ∀ x ∈ xs, x.smtType = .RegLan) :
    termTy (tail xs) = .RegLan := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    change termTy (.Apply (.Apply (.UOp .re_concat) x.toEo) (tail xs)) = _
    rw [termTy_re_concat, termTy_toEo, h x (by simp), ht]
    rfl

private theorem append (xs ys : List Node) :
    __eo_list_concat (.UOp .re_concat) (tail xs) (tail ys) = tail (xs ++ ys) := by
  change __eo_list_concat _ (chain .re_concat eps (xs.map Node.toEo))
    (chain .re_concat eps (ys.map Node.toEo)) = chain .re_concat eps ((xs ++ ys).map Node.toEo)
  rw [__eo_list_concat, get_nil listOp, get_nil listOp, eo_eq listOp.ne listOp.ne, decide_eq_true rfl, requires_true,
    concat_rec listOp, List.map_append]

private theorem pairEo (xs : List Node) (a b : Node) (ys : List Node) :
    (pair xs a b ys).toEo = tail (xs ++ a :: b :: ys) := by
  apply toEo_chain_const (cs := ⟨xs ++ a :: b :: ys⟩)
  · rfl
  · simp; omega

private theorem singleEo (xs : List Node) (a : Node) (ys : List Node) :
    __eo_list_singleton_elim (.UOp .re_concat) (tail (xs ++ a :: ys)) =
      (single xs a ys).toEo := by
  rw [show tail (xs ++ a :: ys) = chain .re_concat eps ((xs ++ a :: ys).map Node.toEo) from rfl,
    singleton_elim listOp]
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (pairEo [] a y ys).symm
  | cons x xs =>
    cases xs with
    | nil => exact (pairEo [] x a ys).symm
    | cons y xs => exact (pairEo [] x y (xs ++ a :: ys)).symm

private theorem single_ne (xs : List Node) {a : Node} (ha : a.toEo ≠ .Stuck) (ys : List Node) :
    (single xs a ys).toEo ≠ .Stuck := by
  cases xs with
  | nil =>
    cases ys with
    | nil => exact ha
    | cons y ys => exact (pairEo [] a y ys).symm ▸ tail_ne _
  | cons x xs =>
    cases xs with
    | nil => exact (pairEo [] x a ys).symm ▸ tail_ne _
    | cons y xs => exact (pairEo [] x y (xs ++ a :: ys)).symm ▸ tail_ne _

private theorem starEo (r : Node) : (star r).toEo = .Apply (.UOp .re_mult) r.toEo :=
  toEo_spine1 rfl _

private theorem literalEo (s : Node) : (literal s).toEo = .Apply (.UOp .str_to_re) s.toEo :=
  toEo_spine1 rfl _

private theorem mergedEo {s : Node} (hs : s.smtType = .Seq .Char) (t : Node) :
    (literal (mkNode .STRING_CONCAT #[s, t])).toEo = .Apply (.UOp .str_to_re)
      (.Apply (.Apply (.UOp .str_concat) s.toEo) (.Apply (.Apply (.UOp .str_concat) t.toEo) (.String []))) := by
  rw [literalEo]
  change (Term.UOp .str_to_re).Apply (Node.app (.kind .STRING_CONCAT) ⟨[s, t]⟩).toEo = _
  rw [LenConcat.toEo_concat hs]
  rfl

private theorem contract (xs : List Node) (a b d : Node) (ys : List Node) (hd : d.toEo ≠ .Stuck) :
    __eo_mk_apply (__eo_mk_apply (.UOp .eq)
      (__eo_list_concat (.UOp .re_concat) (tail xs) (tail (a :: b :: ys))))
      (__eo_list_singleton_elim (.UOp .re_concat)
        (__eo_list_concat (.UOp .re_concat) (tail xs) (tail (d :: ys)))) =
      eqFormula (pair xs a b ys) (single xs d ys) := by
  rw [append, append, singleEo, mk_apply (by simp) (tail_ne _),
    mk_apply (by simp) (single_ne _ hd _), eqFormula, pairEo]
  rfl

theorem provesEq [LogosFacts] {c : Step} {xs ys : List Node} {n m : Node}
    (h : c.Ok xs ys n m) : ProvesEq (StaticProc.cmds (.reConcatPair c xs ys) n m) n m := by
  obtain ⟨rfl, rfl, hc, hxy, ht⟩ := h
  have ht := checkedBool_sound ht
  have hxy := allCheckedAs_sound hxy
  simp only [smtTypeF_eq, TypeNode.asTy, List.forall_mem_append] at hxy
  change termTy (eqNode (c.lhs xs ys) (c.rhs xs ys)).toEo = _ at ht
  rw [toEo_eq] at ht
  have hx : termTy (tail xs) ≠ .None := by rw [tail_type hxy.1]; simp
  have hy : termTy (tail ys) ≠ .None := by rw [tail_type hxy.2]; simp
  cases c with
  | swap r =>
    have hc : r.smtType = .RegLan := checkedType_sound (t := .regExp) (beq_iff_eq.mp hc)
    have hr := toEo_ne_stuck (a := r) (by simp [smtTypeF_eq, hc])
    rw [StaticProc.cmds]
    refine provesEq_one ?_ ?_ ht
    · exact cmdTranslationOk_of_args ⟨hx, show r.WellTyped by simp [WellTyped, hc], hy, trivial⟩ rfl
    · change __eo_prog_re_concat_star_swap (tail xs) r.toEo (tail ys) = _
      rw [__eo_prog_re_concat_star_swap.eq_4 _ _ _ (tail_ne _) hr (tail_ne _), ← starEo]
      change __eo_mk_apply (__eo_mk_apply _
        (__eo_list_concat _ _ (tail (star r :: r :: ys))))
        (__eo_list_concat _ _ (tail (r :: star r :: ys))) = eqFormula (pair xs (star r) r ys) (pair xs r (star r) ys)
      rw [append, append, mk_apply (by simp) (tail_ne (xs ++ star r :: r :: ys)),
        mk_apply (by simp) (tail_ne _),
        eqFormula, pairEo, pairEo]
      rfl
  | repeatStar r =>
    have hc : r.smtType = .RegLan := checkedType_sound (t := .regExp) (beq_iff_eq.mp hc)
    have hr := toEo_ne_stuck (a := r) (by simp [smtTypeF_eq, hc])
    rw [StaticProc.cmds]
    refine provesEq_one ?_ ?_ ht
    · exact cmdTranslationOk_of_args ⟨hx, show r.WellTyped by simp [WellTyped, hc], hy, trivial⟩ rfl
    · change __eo_prog_re_concat_star_repeat (tail xs) r.toEo (tail ys) = _
      rw [__eo_prog_re_concat_star_repeat.eq_4 _ _ _ (tail_ne _) hr (tail_ne _), ← starEo]
      exact contract xs (star r) (star r) (star r) ys (by simp [starEo])
  | merge s t =>
    simp only [Step.typed, Bool.and_eq_true_iff, beq_iff_eq] at hc
    have hc : s.smtType = .Seq .Char ∧ t.smtType = .Seq .Char :=
      ⟨checkedType_sound hc.1, checkedType_sound hc.2⟩
    have hs := toEo_ne_stuck (a := s) (by simp [smtTypeF_eq, hc.1])
    have hu := toEo_ne_stuck (a := t) (by simp [smtTypeF_eq, hc.2])
    rw [StaticProc.cmds]
    refine provesEq_one ?_ ?_ ht
    · exact cmdTranslationOk_of_args ⟨hx, show s.WellTyped by simp [WellTyped, hc.1],
        show t.WellTyped by simp [WellTyped, hc.2], hy, trivial⟩ rfl
    · change __eo_prog_re_concat_merge (tail xs) s.toEo t.toEo (tail ys) = _
      rw [__eo_prog_re_concat_merge.eq_5 _ _ _ _ (tail_ne _) hs hu (tail_ne _),
        ← mergedEo hc.1 t, ← literalEo s, ← literalEo t]
      exact contract xs (literal s) (literal t) (literal (mkNode .STRING_CONCAT #[s, t])) ys
        (by simp [literalEo])

namespace Nullable

private theorem types {c : Nullable} (h : c.check = true) :
    (c.regex.smtType = .RegLan ∧ (∀ x ∈ c.before, x.smtType = .RegLan) ∧
      ∀ x ∈ c.after, x.smtType = .RegLan) ∧ HasBoolType (eqFormula c.lhs c.rhs) := by
  obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp h
  have ht := allCheckedAs_sound ht
  simp only [smtTypeF_eq, List.forall_mem_cons, List.forall_mem_append] at ht
  refine ⟨ht, ?_⟩
  rw [← toEo_eq]
  exact checkedBool_sound hb

private theorem premiseEo (c : Nullable) :
    c.premise.toEo = eoApp2 .str_in_re (.String []) c.regex.toEo := by
  have he : c.premise.toEo = eoApp2 .str_in_re (Node.const (.string [])).toEo c.regex.toEo :=
    toEo_spine2 rfl _ _
  rw [he, Node.toEo]
  rfl

theorem premise_wellTyped {c : Nullable} (h : c.check = true) : c.premise.WellTyped := by
  show termTy c.premise.toEo ≠ .None
  rw [premiseEo, eoApp2, termTy_str_in_re, termTy_toEo, (types h).1.1]
  exact show SmtType.Bool ≠ .None by simp

private theorem universalEo : universal.toEo = .Apply (.UOp .re_mult) (.UOp .re_allchar) := by
  rw [universal, starEo]
  change (Term.UOp .re_mult).Apply (Node.app (.kind .REGEXP_ALLCHAR) #[]).toEo = _
  rw [Node.toEo_app]
  rfl

private def rule (c : Nullable) : CRule :=
  if c.allFirst then .re_concat_star_nullable1 else .re_concat_star_nullable2

private def args (c : Nullable) := argListT [tail c.before, c.regex.toEo, tail c.after]

theorem equiv [LogosFacts] {c : Nullable} (h : c.check = true) (hp : c.premise.Equiv mkTrue) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨⟨hr, hx, hy⟩, hbool⟩ := types h
  have hrS := toEo_ne_stuck (a := c.regex) (by simp [smtTypeF_eq, hr])
  have hu : universal.toEo ≠ .Stuck := by simp [universalEo]
  let ps := [eqFormula c.premise mkTrue]
  have htrans : cmdTranslationOk (.step c.rule c.args (idxList 1)) :=
    cmdTranslationOk_of_args ⟨show termTy (tail c.before) ≠ .None by rw [tail_type hx]; simp,
      show c.regex.WellTyped by simp [WellTyped, hr],
      show termTy (tail c.after) ≠ .None by rw [tail_type hy]; simp, trivial⟩
      (by unfold rule; split <;> rfl)
  have hstep : __eo_cmd_step_proven (provenState ps) c.rule c.args (idxList 1) =
      eqFormula c.lhs c.rhs := by
    have hpf : eqFormula c.premise mkTrue =
        eoApp2 .eq (eoApp2 .str_in_re (.String []) c.regex.toEo) (.Boolean true) := by
      rw [eqFormula, premiseEo, mkTrue, Node.toEo]
      rfl
    unfold ps rule lhs rhs args
    rw [hpf]
    split
    · change __eo_prog_re_concat_star_nullable1 (tail c.before) c.regex.toEo (tail c.after)
        (Proof.pf (eoApp2 .eq (eoApp2 .str_in_re (.String []) c.regex.toEo) (.Boolean true))) = _
      rw [eoApp2, eoApp2, __eo_prog_re_concat_star_nullable1.eq_4 _ _ _ _
        (tail_ne _) hrS (tail_ne _), eo_eq hrS hrS, decide_eq_true rfl, requires_true, ← universalEo]
      exact contract c.before universal c.regex universal c.after hu
    · change __eo_prog_re_concat_star_nullable2 (tail c.before) c.regex.toEo (tail c.after)
        (Proof.pf (eoApp2 .eq (eoApp2 .str_in_re (.String []) c.regex.toEo) (.Boolean true))) = _
      rw [eoApp2, eoApp2, __eo_prog_re_concat_star_nullable2.eq_4 _ _ _ _
        (tail_ne _) hrS (tail_ne _), eo_eq hrS hrS, decide_eq_true rfl, requires_true, ← universalEo]
      exact contract c.before c.regex universal universal c.after hu
  have hvalid : ∀ p ∈ ps, Valid p := by
    intro p hmem
    rw [List.mem_singleton.mp hmem]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htrans (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

end Nullable
end Telos.ReConcat
