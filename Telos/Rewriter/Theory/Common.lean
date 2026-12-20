import Telos.Core.Node.CheckedTypeSound
import Telos.Rewriter.Rules.Rules
import Telos.Core.Node.Order

/-!
# Building certified rewrites

Combinators for theory strategies. A strategy decides, as cvc5 does, what a node
should rewrite to. Every change it makes is a CPC step, so the result is
`Certified` and needs no proof. When a step it expects to apply is rejected by
the checker, the combinators keep the result so far, which is sound but may
differ from cvc5. Fuzzing against cvc5 finds such cases.
-/

open Eo

namespace Telos


/-- Rewrite by a named CPC rewrite rule. -/
def byRule (name : String) (n : Node) : Option (Rw n) := rewriteByNodes name n

/-- Rewrite `n`, the right-hand side of the template rule `r` with the
arguments `args`, to its left-hand side, statically (`StaticProc.template`). -/
def byTemplateRev (r : TRule) (args : List Node) (n : Node) : Option (Rw n) := do
  let m ← r.lhs args
  if h : Profile.time "static: side conditions" (fun _ => repr r |>.pretty)
      (fun _ => decide (r.Ok args m n)) = true then
    some ⟨m, .static (.template r args true) (show r.Ok args m n from of_decide_eq_true h) (.refl m)⟩
  else none

/-- Prove a Boolean expression false by rewriting its negation to true.
Introduce a double negation, use the proof under the outer negation, then
evaluate `(not true)`. -/
def byNegation (n : Node) (prove : (p : Node) → Option (Rw p)) : Option (Rw n) := do
  let r ← byTemplateRev .boolDoubleNotElim [n] n
  let r ← r.next? fun m => Rw.congrArg m 0 fun p => (prove p).filter (·.1 == Node.mkTrue)
  r.next? RuleSpec.evalStatic

/-- Apply a template with one already certified equality premise. -/
def byTemplatePrem (r : TRule) (args : List Node) {a b : Node} (p : Certified a b) (n : Node) :
    Option (Rw n) := do
  let m ← r.rhs args
  if h : r.PremOk args [(a, b)] n m then
    some ⟨m, .prem r args [(a, b, b)] h
      (fun i hi => by cases i with | zero => exact p | succ i => simp at hi)
      (fun i hi => by cases i with | zero => exact .refl b | succ i => simp at hi)
      (.refl m)⟩
  else none

/-- Rewrite `n` to `m` by Logos's checker, running the rule `r` on `(= n m)`. -/
def byChecker (r : CRule) (n m : Node) : Option (Rw n) :=
  let F := Profile.time "strategy: theory replay formula" (fun _ => ruleName r) fun _ =>
    Node.eqFormulaShared n m
  applyCmdsToFormula (.cons (.step r (.cons F.1 .nil) .nil) .nil) n m (fun _ => F)

/-- Rewrite by a native quantifier check, including splitting a merged binder. -/
def byQuantRewrite (r : QuantRewrite.Rule) (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => ruleName r.cpc)
      (fun _ => QuantRewrite.check r n m) = true then
    some ⟨m, .static (.quantRewrite r) h (.refl m)⟩
  else none

/-- Rewrite by a native datatype check. -/
def byDtRewrite (r : DtRewrite.Rule) (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => ruleName r.cpc)
      (fun _ => DtRewrite.check r n m) = true then
    some ⟨m, .static (.dtRewrite r) h (.refl m)⟩
  else none

/-- Membership in a literal regex reduces to equality of the two string literals. -/
def byLiteralInRe (s t : List Nat) :
    Option (Rw (ReSigma.membership (.const (.string s)) (Node.mkNode .STRING_TO_REGEXP #[.const (.string t)]))) :=
  let a := Node.const (.string s)
  let b := Node.const (.string t)
  let n := ReSigma.membership a (Node.mkNode .STRING_TO_REGEXP #[b])
  let m := Node.eqNode a b
  if h : Profile.time "static: side conditions" (fun _ => "re-in-cstring")
      (fun _ => decide (TRule.reInCstring.Ok [a, b] n m)) = true then
    have hok : TRule.reInCstring.Ok [a, b] n m := of_decide_eq_true h
    let r : Rw n := ⟨m, .static (.template .reInCstring [a, b] false) hok (.refl m)⟩
    r.next? RuleSpec.evalStatic
  else none

private def byReSigma (starred : Bool) (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => ruleName (ReSigma.rule starred))
      (fun _ => ReSigma.check starred n m) = true then
    some ⟨m, .static (.reSigma starred) h (.refl m)⟩
  else none

private def byReNullable (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => "str_in_re_eval")
      (fun _ => ReNullable.check n m) = true then
    some ⟨m, .static .reNullable h (.refl m)⟩
  else none

private def byReEval (r : ReEvalBoundary.Rule) (n m : Node) : Option (Rw n) :=
  if ReEvalBoundary.handles r n then
    if h : Profile.time "static: side conditions" (fun _ => ruleName r.cpc)
        (fun _ => ReEvalBoundary.check r n m) = true then
      some ⟨m, .static (.reEvalBoundary r) h (.refl m)⟩
    else none
  else byChecker r.cpc n m

/-- A native regex search, with `none` for inputs outside its domain. -/
def byReIndexOf (n : Node) : Option (Option (Rw n)) :=
  match hi : ReSearch.indexInput? n with
  | none => none
  | some input => some <| Profile.time "static: side conditions" (fun _ => "str_indexof_re_eval") fun _ =>
    match hr : ReSearch.indexRhs? input with
    | none => none
    | some m =>
      if h : (Node.eqNode n m).checkedBool then
        have accepted : ReSearch.IndexOk n m := ⟨input, hi, hr, h⟩
        some ⟨m, .static .reIndexOf accepted (.refl m)⟩
      else none

/-- A native first-match replacement, with `none` for inputs outside its domain. -/
def byReReplace (n : Node) : Option (Option (Rw n)) :=
  match hi : ReSearch.replaceInput? n with
  | none => none
  | some input => some <| Profile.time "static: side conditions" (fun _ => "str_replace_re_eval") fun _ =>
    match hr : ReSearch.replaceRhs? input with
    | none => none
    | some m =>
      if h : (Node.eqNode n m).checkedBool then
        have accepted : ReSearch.ReplaceOk n m := ⟨input, hi, hr, h⟩
        some ⟨m, .static .reReplace accepted (.refl m)⟩
      else none

/-- A native replace-all step, with `none` for inputs outside its domain. -/
def byReReplaceAll (n : Node) : Option (Option (Rw n)) :=
  match hi : ReReplaceAll.input? n with
  | none => none
  | some input => some <| Profile.time "static: side conditions" (fun _ => "str_replace_re_all_eval") fun _ =>
    match hr : ReReplaceAll.rhs? input with
    | none => none
    | some m =>
      if h : (Node.eqNode n m).checkedBool then
        have accepted : ReReplaceAll.Ok n m := ⟨input, hi, hr, h⟩
        some ⟨m, .static .reReplaceAll accepted (.refl m)⟩
      else none

private def byStrOverlap (r : StrOverlap.Rule) (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => ruleName r.cpc)
      (fun _ => StrOverlap.check r n m) = true then
    some ⟨m, .static (.strOverlap r) h (.refl m)⟩
  else none

private def byReAtom (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => "str_in_re_eval")
      (fun _ => ReAtom.check n m) = true then
    some ⟨m, .static .reAtom h (.refl m)⟩
  else none

private def byReComposite (n m : Node) : Option (Rw n) :=
  match hi : ReComposite.input? n with
  | none =>
    if ReComposite.blocked n then none
    else match hs : ReComposite.single? n with
      | none => byChecker .str_in_re_eval n m
      | some .stuck => none
      | some (.value b) =>
        if h : Node.mkBool b = m ∧ (Node.eqNode n m).checkedBool then
          some ⟨m, .static .reComposite (.inr ⟨b, hs, h.1, h.2⟩) (.refl m)⟩
        else none
  | some input =>
    Profile.time "static: side conditions" (fun _ => "str_in_re_eval") fun _ =>
      if h : ReComposite.check input n m = true then
        have accepted : ReComposite.Ok n m := .inl ⟨input, hi, h⟩
        some ⟨m, .static .reComposite accepted (.refl m)⟩
      else none

/-- A native consumption step, with `none` for inputs outside its domain. -/
def byReConsume (n : Node) : Option (Option (Rw n)) :=
  match hi : ReConsume.input? n with
  | none => none
  | some input => Profile.time "static: side conditions" (fun _ => "str_in_re_consume") fun _ =>
    match hr : ReConsume.rhs? input.1 input.2 with
    | none => none
    | some none => some none
    | some (some m) => some <|
      if m == n then none
      else if ht : (Node.eqNode n m).checkedBool then
        have accepted : ReConsume.Ok n m := ⟨input, hi, hr, ht⟩
        some ⟨m, .static .reConsume accepted (.refl m)⟩
      else none

private def byArithString (approx : Bool) (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions"
      (fun _ => if approx then "arith-string-pred-safe-approx" else "arith-string-pred-entail")
      (fun _ => ArithBounds.check approx n m) = true then
    some ⟨m, .static (.arithString approx) h (.refl m)⟩
  else none

private def byStrMultiset (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => "str_ctn_multiset_subset")
      (fun _ => StrMultiset.check n m) = true then
    some ⟨m, .static .strMultiset h (.refl m)⟩
  else none

private def missingUnit (n m : Node) : Option (Certified n m) :=
  if h : Profile.time "static: side conditions" (fun _ => "str_ctn_multiset_subset")
      (fun _ => SeqMultiset.check n m) = true then
    some (.static .seqMultiset h (.refl m))
  else none

/-- The empty sequence cannot contain a concatenation with a unit.
Certify the missing unit, then lift that fact to the entire needle. -/
private def missingUnitInConcat (n m : Node) : Option (Rw n) := do
  let .app (.kind .STRING_CONTAINS)
      ⟨[a@(.const (.emptySeq _)), .app (.kind .STRING_CONCAT) cs]⟩ := n | none
  if m != Node.mkFalse then none
  let i ← cs.findIdx? (·.getKind == .SEQ_UNIT)
  let c : ContainsConcat :=
    ⟨(cs.extract 0 i).toList, ← cs[i]?, (cs.extract (i + 1) cs.size).toList, a, true⟩
  if hn : c.lhs = n then
    if hc : c.check = true then
      let p ← missingUnit c.premise c.rhs
      return ⟨c.rhs, hn ▸ .containsConcat c hc p (.refl _)⟩
  none

/-- Certify regrouping, reordering or removal of neutral operands on nodes. -/
def byAci (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => "aci_norm") (fun _ => Aci.check n m) = true then
    some ⟨m, .static .aci h (.refl m)⟩
  else none

/-- Certify simplification by an absorbing operand on nodes. -/
def byAbsorb (n m : Node) : Option (Rw n) :=
  if h : Profile.time "static: side conditions" (fun _ => "absorb") (fun _ => Absorb.check n m) = true then
    some ⟨m, .static .absorb (Absorb.Ok.of_check h) (.refl m)⟩
  else none

/-- Build the multiplication overflow test once, keeping the input words
and width as the certificate. The product needs one extra bit. -/
def byMulOverflow (s : Bool) (n : Node) : Option (Rw n) := do
  let .app (.kind _) ⟨[a, b]⟩ := n | none
  if hn : n = MulOverflow.lhs s a b then
    match ha : a.checkedWidth with
    | none => none
    | some w =>
      if h : b.checkedWidth = some w ∧ 0 < w ∧ w + 1 < 4294967296 then
        let m := MulOverflow.rhs s a b w
        if he : (Node.eqNode n m).checkedBool then
          some ⟨m, .static (.bvMulOverflow s a b w)
            ⟨hn, rfl, ha, h.1,
              h.2.1, h.2.2, he⟩ (.refl m)⟩
        else none
      else none
  else none

/-- Rewrite `n` to `m`, validated by a CPC rule that takes the equation
`(= n m)` as its argument (for example `aci_norm` or `absorb`). This is how
results computed by unverified code are certified. -/
def checkBy (r : CRule) (n m : Node) : Option (Rw n) :=
  match r with
  -- (statically: no checker runs)
  | .aci_norm => byAci n m
  | .absorb => byAbsorb n m
  | .bv_umulo_elim => (byMulOverflow false n).filter (·.1 == m)
  | .bv_smulo_elim => (byMulOverflow true n).filter (·.1 == m)
  | .arith_string_pred_safe_approx => byArithString true n m
  | .arith_string_pred_entail => byArithString false n m
  | .sets_eval_op =>
    if h : Profile.time "static: side conditions" (fun _ => "sets-eval-op")
        (fun _ => SetEval.check n m) = true then
      some ⟨m, .static .setsEval h (.refl m)⟩
    else none
  | .exists_elim => byQuantRewrite .existsElim n m
  | .quant_var_reordering => byQuantRewrite .varReordering n m
  | .quant_miniscope_and => byQuantRewrite .miniscopeAnd n m
  | .quant_merge_prenex => byQuantRewrite .mergePrenex n m
  | .quant_unused_vars => byQuantRewrite .unusedVars n m
  | .quant_miniscope_ite => byQuantRewrite .miniscopeIte n m
  | .quant_miniscope_or => byQuantRewrite .miniscopeOr n m
  | .quant_var_elim_eq => byQuantRewrite .varElimEq n m
  | .quant_dt_split => byQuantRewrite .dtSplit n m
  | .dt_cons_eq => byDtRewrite .consEq n m
  | .dt_cons_eq_clash => byDtRewrite .consClash n m
  | .dt_collapse_selector => byDtRewrite .collapseSelector n m
  | .dt_collapse_tester => byDtRewrite .collapseTester n m
  | .dt_collapse_updater => byDtRewrite .collapseUpdater n m
  | .dt_updater_elim => byDtRewrite .updaterElim n m
  | .str_in_re_sigma => byReSigma false n m
  | .str_in_re_sigma_star => byReSigma true n m
  | .str_indexof_re_eval =>
    match byReIndexOf n with
    | some result => result.filter (·.1 == m)
    | none => byReEval .indexOf n m
  | .str_replace_re_eval =>
    match byReReplace n with
    | some result => result.filter (·.1 == m)
    | none => byReEval .replace n m
  | .str_replace_re_all_eval =>
    match byReReplaceAll n with
    | some result => result.filter (·.1 == m)
    | none => byReEval .replaceAll n m
  | .str_in_re_consume =>
    match byReConsume n with
    | some result => result.filter (·.1 == m)
    | none => byChecker .str_in_re_consume n m
  | .str_overlap_split_ctn => byStrOverlap .splitContains n m
  | .str_overlap_endpoints_ctn => byStrOverlap .contains n m
  | .str_overlap_endpoints_indexof => byStrOverlap .indexOf n m
  | .str_overlap_endpoints_replace => byStrOverlap .replace n m
  | .str_ctn_multiset_subset =>
    let ty := match n with
      | .app (.kind .STRING_CONTAINS) ⟨[hay, _]⟩ => hay.checkedType
      | _ => none
    match ty with
    | some .string => byStrMultiset n m
    | some (.sequence _) =>
      if SeqMultiset.handles n then
        (missingUnit n m).map fun p => ⟨m, p⟩
      else (missingUnitInConcat n m).orElse fun _ => byChecker .str_ctn_multiset_subset n m
    | _ => none
  | .str_in_re_eval =>
    match n with
    | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string []), re]⟩ =>
      byReNullable (ReSigma.membership (.const (.string [])) re) m
    | .app (.kind .STRING_IN_REGEXP)
        ⟨[.const (.string s), .app (.kind .STRING_TO_REGEXP) ⟨[.const (.string t)]⟩]⟩ =>
      if (s.length : Int) < 4294967296 then (byLiteralInRe s t).filter (·.1 == m) else none
    | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string s), re]⟩ =>
      let n := ReSigma.membership (.const (.string s)) re
      if (ReAtom.form? re).isSome then byReAtom n m else byReComposite n m
    | n => byChecker .str_in_re_eval n m
  | .str_in_re_concat_star_char =>
    if h : Profile.time "static: side conditions" (fun _ => "str_in_re_concat_star_char")
        (fun _ => ReSigma.concatStarCheck n m) = true then
      some ⟨m, .static .reConcatStar h (.refl m)⟩
    else none
  | r => byChecker r n m

/-- Expand a loop and certify the result without computing the expansion twice. -/
def byReLoop (n : Node) : Option (Rw n) :=
  Profile.time "static: side conditions" (fun _ => "re_loop_elim") fun _ =>
    match hr : ReLoop.rhs? n with
    | some m =>
      if h : (Node.eqNode n m).checkedBool then
        have hok : ReLoop.Ok n m := Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr hr, h⟩
        some ⟨m, .static .reLoop hok (.refl m)⟩
      else none
    | none => none

/-- `(distinct x₁ … xₙ)` to `false`, for `xᵢ` and `xⱼ` the same node (`i < j`),
by `distinct-false`, semantically (`SemProc.distinctDup`): the side condition is
decided from the two positions, without the checker, whose is quadratic in the
children. -/
def distinctDup (n : Node) (i j : Nat) : Option (Rw n) :=
  if h : DistinctDupOk i j n Node.mkFalse then
    some ⟨Node.mkFalse, .semantic (.distinctDup i j) h (.refl _)⟩
  else none

/-- The length of a string or sequence concatenation, by `str-len-concat-rec`. -/
def byLenConcat (n : Node) : Option (Rw n) :=
  lenConcatStatic n

/-- The inclusion of two regular expressions, by `re-inter-inclusion` (with
`inter`, from `(re.inter r (re.comp s))`) or `re-union-inclusion`, statically. -/
def byReIncl (inter : Bool) (n : Node) : Option (Rw n) :=
  match n.getChildren[0]?, (n.getChildren[1]?).bind (·.getChildren[0]?) with
  | some r, some s =>
    let m := ReIncl.result inter
    if h : Profile.time "static: side conditions" (fun _ => if inter then "re-inter-inclusion" else "re-union-inclusion")
        (fun _ => decide (ReIncl.Ok inter r s n m)) = true then
      some ⟨m, .static (.reIncl inter r s) (show ReIncl.Ok inter r s n m from of_decide_eq_true h) (.refl m)⟩
    else none
  | _, _ => none

/-- Rewrite `n` to its value using certified operations on nodes. -/
def byEvaluate (n : Node) : Option (Rw n) :=
  RuleSpec.evalStatic n

/-- Try the steps in order; the first that applies. -/
def firstOf {n : Node} : List (Unit → Option (Rw n)) → Option (Rw n)
  | [] => none
  | f :: fs => (f ()).orElse fun _ => firstOf fs

end Telos
