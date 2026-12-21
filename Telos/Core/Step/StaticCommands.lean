import Cpc.TranslationChecks
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Step.Rule
import Telos.Core.Step.RuleToCpc

/-!
# CPC specifications of static rewrites

The verification proofs establish that these commands prove the equation
of each successful native step. The tests also run them as an independent
check. The solver and proof printer use the step's native data directly.
-/

open Eo

namespace Telos

/-- The specification of a run from the empty checker state. -/
noncomputable def runFromEmpty (cs : CCmdList) : CState :=
  __eo_invoke_cmd_list CState.nil cs

/-- `cs` proves `(= n m)`: it meets Logos's translation side conditions, its run
from the empty state is closed (not stuck, no open `assume_push`), and the last
fact proven is `(= n m)`. These are the hypotheses of Logos's
`proven_from_empty_valid`. -/
def ProvesEq (cs : CCmdList) (n m : Node) : Prop :=
  CmdListTranslationOk cs ∧ __eo_state_is_closed (runFromEmpty cs) = true ∧
    __eo_state_proven_nth (runFromEmpty cs) 0 = eqFormula n m

/-- The Eunoia type `(Seq Char)`, the type argument of a template rule for strings. -/
def strTy : Term := Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char)

/-- Argument terms as a CPC argument list. -/
def argListT : List Term → CArgList
  | [] => .nil
  | x :: xs => .cons x (argListT xs)

namespace TRule

/-- The CPC interpretation of the string sort for verification. -/
def tyArgs : TRule → List (Nat × Term) := tyArgsWith strTy

/-- The arguments as a CPC argument list, with the type arguments (`tyArgs`). -/
def argList (r : TRule) (args : List Node) : CArgList := argListT (insertAt r.tyArgs (args.map Node.toEo))

/-- `[r args]`, then, with `rev`, `symm` of it: `(= rhs lhs)`. -/
def cmds (r : TRule) (args : List Node) (rev : Bool) : CCmdList :=
  .cons (.step r.rule.toCpc (r.argList args) .nil)
    (if rev then .cons (.step .symm .nil (.cons 0 .nil)) .nil else .nil)

end TRule

namespace DeMorgan

def op (conj : Bool) : UserOp := if conj then .and else .or

def tail (conj : Bool) (cs : List Node) : Term :=
  eoRightAssocNil (op conj) (.Boolean conj) (cs.map Node.toEo)

def cmds (conj : Bool) (a b : Node) (cs : List Node) : CCmdList :=
  .cons (.step (rule conj).toCpc (.cons a.toEo (.cons b.toEo (.cons (tail conj cs) .nil))) .nil) .nil

end DeMorgan

namespace BoolList

open DeMorgan

def cmds : BoolList → CCmdList
  | .complement conj negFirst pre x mid post =>
    let r := if conj then (if negFirst then CRule.bool_and_conf2 else .bool_and_conf)
      else (if negFirst then .bool_or_taut2 else .bool_or_taut)
    .cons (.step r (.cons (tail conj pre) (.cons x.toEo
      (.cons (tail conj mid) (.cons (tail conj post) .nil)))) .nil) .nil
  | .distrib a b cs d ds =>
    .cons (.step .bool_or_and_distrib (.cons a.toEo (.cons b.toEo
      (.cons (tail true cs) (.cons d.toEo (.cons (tail false ds) .nil))))) .nil) .nil

end BoolList

namespace DtTester

def cmds (inst : Bool) (n m : Node) : CCmdList :=
  .cons (.step (rule inst).toCpc (.cons (eqFormula n m) .nil) .nil) .nil

end DtTester

namespace DtRewrite

open Node

def cmds (r : Rule) (n m : Node) : CCmdList :=
  match r with
  | .condDeq t a b =>
    .cons (.step .dt_cons_eq_clash (.cons (eqFormula (eqNode a b) mkFalse) .nil) .nil)
      (.cons (.step .eq_cond_deq (.cons t.toEo (.cons a.toEo (.cons b.toEo .nil))) (.cons 0 .nil)) .nil)
  | _ => .cons (.step r.ruleId.toCpc (.cons (eqFormula n m) .nil) .nil) .nil

end DtRewrite

namespace QuantRewrite

def cmds (r : Rule) (n m : Node) : CCmdList :=
  match r with
  | .patterns => .cons (.step .refl (.cons n.toEo .nil) .nil) .nil
  | .splitPrenex =>
    .cons (.step .quant_merge_prenex (.cons (eqFormula m n) .nil) .nil)
      (.cons (.step .symm .nil (.cons 0 .nil)) .nil)
  | r => .cons (.step r.ruleId.toCpc (.cons (eqFormula n m) .nil) .nil) .nil

end QuantRewrite

namespace EmptySetRule

open Node

def cmds (r : EmptySetRule) (x : Node) (E : TypeNode) : CCmdList :=
  let e := (empty E).toEo
  let ty := (TypeNode.set E).toEo
  let one (rule : CRule) : CCmdList :=
    .cons (.step rule (.cons x.toEo (.cons ty .nil)) .nil) .nil
  let two (rule : CRule) (a b : Term) : CCmdList :=
    .cons (.step .refl (.cons e .nil) .nil)
      (.cons (.step rule (.cons a (.cons b (.cons ty .nil))) (.cons 0 .nil)) .nil)
  match r with
  | .unionL => two .sets_union_emp1 e x.toEo
  | .unionR => two .sets_union_emp2 x.toEo e
  | .interL => two .sets_inter_emp1 e x.toEo
  | .interR => two .sets_inter_emp2 x.toEo e
  | .minusL => two .sets_minus_emp1 e x.toEo
  | .minusR => two .sets_minus_emp2 x.toEo e
  | .member => two .sets_member_emp x.toEo e
  | .eqSingleton => two .sets_eq_singleton_emp e x.toEo
  | .isEmpty => one .sets_is_empty_elim
  | .minusSelf => one .sets_minus_self

end EmptySetRule

namespace LenConcat

open Node Smtm

/-- The list variable's term, including the empty sequence of its type. -/
def tail (cs : List Node) (T : SmtType := .Seq .Char) : Term :=
  eoRightAssocNil UserOp.str_concat (typedNilOfType .str_concat T) (cs.map Node.toEo)

/-- The rewrite step, with the tail ending in the concatenation's typed nil. -/
def cmds (a b : Node) (cs : List Node) : CCmdList :=
  .cons (.step .str_len_concat_rec (.cons a.toEo (.cons b.toEo (.cons (tail cs a.smtTypeF) .nil))) .nil) .nil

end LenConcat

namespace StrMultiset

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_ctn_multiset_subset (.cons (eqFormula n m) .nil) .nil) .nil

end StrMultiset

namespace StrOverlap

def cmds (rule : Rule) (n m : Node) : CCmdList :=
  .cons (.step rule.ruleId.toCpc (.cons (eqFormula n m) .nil) .nil) .nil

end StrOverlap

namespace ReAtom

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_eval (.cons (eqFormula n m) .nil) .nil) .nil

end ReAtom

namespace ReConsume

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_consume (.cons (eqFormula n m) .nil) .nil) .nil

end ReConsume

namespace ReEvalBoundary

def cmds (rule : Rule) (n m : Node) : CCmdList :=
  .cons (.step rule.ruleId.toCpc (.cons (eqFormula n m) .nil) .nil) .nil

end ReEvalBoundary

namespace ReLoop

def cmds (n m : Node) : CCmdList :=
  .cons (.step .re_loop_elim (.cons (eqFormula n m) .nil) .nil) .nil

end ReLoop

namespace ReNullable

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_eval (.cons (eqFormula n m) .nil) .nil) .nil

end ReNullable

namespace ReSigma

def cmds (starred : Bool) (n m : Node) : CCmdList :=
  .cons (.step (rule starred).toCpc (.cons (eqFormula n m) .nil) .nil) .nil

def concatStarCmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_concat_star_char (.cons (eqFormula n m) .nil) .nil) .nil

end ReSigma

namespace SbvElim

open Node

def cmds (b : Node) (w : Nat) : CCmdList :=
  .cons (.step .evaluate (.cons (indexExpr b).toEo .nil) .nil) <|
  .cons (.step .symm .nil (.cons 0 .nil)) <|
  .cons (.step .evaluate (.cons (boundExpr b).toEo .nil) .nil) <|
  .cons (.step .symm .nil (.cons 0 .nil)) <|
  .cons (.step .uf_sbv_to_int_elim
    (.cons b.toEo (.cons (.Numeral ((w : Int) - 1)) (.cons (.Numeral (2 ^ w)) .nil)))
    (.cons 2 (.cons 0 .nil))) .nil

end SbvElim

namespace UbvGeq

open Node

def cmds (b : Node) (c : Int) (w : Nat) : CCmdList :=
  .cons (.step .evaluate (.cons (mkNode .BITVECTOR_SIZE #[b]).toEo .nil) .nil) <|
  .cons (.step .symm .nil (.cons 0 .nil)) <|
  .cons (.step .uf_bv2nat_geq_elim (.cons b.toEo (.cons (.Numeral c) (.cons (.Numeral w) .nil)))
    (.cons 0 .nil)) .nil

end UbvGeq

/-- `cs`, then `true_intro` and `symm`: the lemma `cs` proves, as a rewrite of `true`. -/
def StaticProc.lemmaCmds (c : CCmd) : CCmdList :=
  .cons c (.cons (.step .true_intro .nil (.cons 0 .nil)) (.cons (.step .symm .nil (.cons 0 .nil)) .nil))

/-- Assume one or two premises, apply `r` in premise order and close each
scope. The result rewrites `true` to the corresponding implication. -/
def StaticProc.scopedCmds (h : Node) (r : CRule) (args : CArgList) (second : Option Node := none) : CCmdList :=
  let close := CCmd.step_pop .scope .nil (.cons 0 .nil)
  .cons (.assume_push h.toEo) <| match second with
  | none => .cons (.step r args (.cons 0 .nil)) (lemmaCmds close)
  | some h₂ =>
    .cons (.assume_push h₂.toEo) <| .cons (.step r args (.cons 1 (.cons 0 .nil))) <|
    .cons close (lemmaCmds close)

/-- `[skolem_intro (@purify n), symm]`. -/
def StaticProc.purifyCmds (k : Node) : CCmdList :=
  .cons (.step .skolem_intro (.cons k.toEo .nil) .nil) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)

/-- `[arith_poly_norm (= n (arithNorm n o))]`. -/
def StaticProc.arithNormCmds (n : Node) (o : NodeOrder := {}) : CCmdList :=
  .cons (.step .arith_poly_norm (.cons (eqFormula n (Arith.arithNorm n o)) .nil) .nil) .nil

/-- `[arith_poly_norm (= a b), arith_poly_norm_rel (= n m) from it]`. -/
def StaticProc.arithRelCmds (n m a b : Node) : CCmdList :=
  .cons (.step .arith_poly_norm (.cons (eqFormula a b) .nil) .nil)
    (.cons (.step .arith_poly_norm_rel (.cons (eqFormula n m) .nil) (.cons 0 .nil)) .nil)

/-- `[aci_norm (= n m)]`. -/
def StaticProc.aciCmds (n m : Node) : CCmdList :=
  .cons (.step .aci_norm (.cons (eqFormula n m) .nil) .nil) .nil

/-- `[absorb (= n m)]`, or `[absorb (= m n), symm]` when `n` is the zero. -/
def StaticProc.absorbCmds (n m : Node) : CCmdList :=
  if Absorb.check n m then .cons (.step .absorb (.cons (eqFormula n m) .nil) .nil) .nil
  else .cons (.step .absorb (.cons (eqFormula m n) .nil) .nil) (.cons (.step .symm .nil (.cons 0 .nil)) .nil)

/-- The CPC commands a step from `n` to `m` stands for. -/
def StaticProc.cmds : StaticProc → Node → Node → CCmdList
  | .distinct b, n, m =>
    .cons (.step (if b then .distinct_true else .distinct_card_conflict) (.cons (eqFormula n m) .nil) .nil) .nil
  | .arithNorm o, n, _ => StaticProc.arithNormCmds n o
  | .arithPoly, n, m => .cons (.step .arith_poly_norm (.cons (eqFormula n m) .nil) .nil) .nil
  | .arithRel a b, n, m => StaticProc.arithRelCmds n m a b
  | .template r args rev, _, _ => r.cmds args rev
  | .aci, n, m => StaticProc.aciCmds n m
  | .absorb, n, m => StaticProc.absorbCmds n m
  | .quantRewrite r, n, m => QuantRewrite.cmds r n m
  | .dtRewrite r, n, m => DtRewrite.cmds r n m
  | .lenConcat a b cs, _, _ => LenConcat.cmds a b cs
  | .arithString approx, n, m =>
    .cons (.step (if approx then .arith_string_pred_safe_approx else .arith_string_pred_entail)
      (.cons (eqFormula n m) .nil) .nil) .nil
  | .revConcat a cs z, _, _ =>
    .cons (.step .seq_rev_concat (.cons a.toEo (.cons (LenConcat.tail cs a.smtTypeF)
      (.cons z.toEo .nil))) .nil) .nil
  | .reSplit inter s a b cs, _, _ =>
    let rs := eoRightAssocNil (if inter then .re_inter else .re_union)
      (.UOp (if inter then .re_all else .re_none)) (cs.map Node.toEo)
    .cons (.step (if inter then .str_in_re_inter_elim else .str_in_re_union_elim)
      (.cons s.toEo (.cons a.toEo (.cons b.toEo (.cons rs .nil)))) .nil) .nil
  | .reStarUnion dropEmpty xs ys, _, _ =>
    let pre := eoRightAssocNil .re_union (.UOp .re_none) (xs.map Node.toEo)
    let post := eoRightAssocNil .re_union (.UOp .re_none) (ys.map Node.toEo)
    .cons (.step (if dropEmpty then .re_star_union_drop_emp else .re_star_union_char)
      (.cons pre (.cons post .nil)) .nil) .nil
  | .reConcatPair c xs ys, _, _ =>
    let eps := Term.Apply (.UOp .str_to_re) (.String [])
    let pre := eoRightAssocNil .re_concat eps (xs.map Node.toEo)
    let post := eoRightAssocNil .re_concat eps (ys.map Node.toEo)
    match c with
    | .swap r => .cons (.step .re_concat_star_swap
        (.cons pre (.cons r.toEo (.cons post .nil))) .nil) .nil
    | .repeatStar r => .cons (.step .re_concat_star_repeat
        (.cons pre (.cons r.toEo (.cons post .nil))) .nil) .nil
    | .merge s t => .cons (.step .re_concat_merge
        (.cons pre (.cons s.toEo (.cons t.toEo (.cons post .nil)))) .nil) .nil
  | .boolList c, _, _ => c.cmds
  | .deMorgan conj a b cs, _, _ => DeMorgan.cmds conj a b cs
  | .dtTester inst _ _ _ _, n, m => DtTester.cmds inst n m
  | .reEqElim _ _, n, m => .cons (.step .re_eq_elim (.cons (eqFormula n m) .nil) .nil) .nil
  | .reIncl inter _ _, n, m => .cons (.step (ReIncl.rule inter).toCpc (.cons (eqFormula n m) .nil) .nil) .nil
  | .reLoop, n, m => ReLoop.cmds n m
  | .reSigma starred, n, m => ReSigma.cmds starred n m
  | .reConcatStar, n, m => ReSigma.concatStarCmds n m
  | .reNullable, n, m => ReNullable.cmds n m
  | .reEvalBoundary rule, n, m => ReEvalBoundary.cmds rule n m
  | .strOverlap rule, n, m => StrOverlap.cmds rule n m
  | .reAtom, n, m => ReAtom.cmds n m
  | .reComposite, n, m => ReAtom.cmds n m
  | .reIndexOf, n, m => ReEvalBoundary.cmds .indexOf n m
  | .reReplace, n, m => ReEvalBoundary.cmds .replace n m
  | .reReplaceAll, n, m => ReEvalBoundary.cmds .replaceAll n m
  | .reConsume, n, m => ReConsume.cmds n m
  | .strMultiset, n, m => StrMultiset.cmds n m
  | .seqMultiset, n, m => StrMultiset.cmds n m
  | .seqEval, n, m | .seqEmptyLen _, n, m => .cons (.step .seq_eval_op (.cons (eqFormula n m) .nil) .nil) .nil
  | .evalConst, n, _ => .cons (.step .evaluate (.cons n.toEo .nil) .nil) .nil
  | .evalConstRev, _, m => .cons (.step .evaluate (.cons m.toEo .nil) .nil)
      (.cons (.step .symm .nil (.cons 0 .nil)) .nil)
  | .purify, _, m => StaticProc.purifyCmds m
  | .iteLemma c t e, _, _ =>
    StaticProc.lemmaCmds (.step .ite_eq (.cons (Node.mkNode .ITE #[c, t, e]).toEo .nil) .nil)
  | .purifyLemma k, _, _ =>
    StaticProc.lemmaCmds (.step .skolem_intro (.cons (Node.mkPurifySkolem k).toEo .nil) .nil)
  | .arithRed t, _, _ => StaticProc.lemmaCmds (.step .arith_reduction (.cons t.toEo .nil) .nil)
  | .arithMultBound pos k u x y, _, _ =>
    StaticProc.lemmaCmds (.step (if pos then .arith_mult_pos else .arith_mult_neg)
      (.cons u.toEo (.cons (Node.mkNode k #[x, y]).toEo .nil)) .nil)
  | .arithMultTangent x y a b geq, _, _ =>
    .cons (.step .arith_mult_tangent (.cons x.toEo (.cons y.toEo (.cons a.toEo
      (.cons b.toEo (.cons (.Boolean geq) .nil))))) .nil) .nil
  | .ubvRange b _, _, _ =>
    let t := Node.mkNode .BITVECTOR_UBV_TO_INT #[b]
    StaticProc.lemmaCmds (.step .ubv_to_int_range (.cons t.toEo .nil) .nil)
  | .sbvElim b w, _, _ => SbvElim.cmds b w
  | .ubvGeq b c w, _, _ => UbvGeq.cmds b c w
  | .bvConvert dir _ _, n, m => .cons (.step dir.rule.toCpc (.cons (eqFormula n m) .nil) .nil) .nil
  | .bvMulOverflow s _ _ _, n, m =>
    .cons (.step (if s then .bv_smulo_elim else .bv_umulo_elim) (.cons (eqFormula n m) .nil) .nil) .nil
  | .bvXorComm a b _, _, _ =>
    .cons (.step .bv_commutative_xor (argListT [a.toEo, b.toEo]) .nil) .nil
  | .bvXorSolve a b c _, _, _ =>
    .cons (.step .bv_eq_xor_solve (argListT [a.toEo, b.toEo, c.toEo]) .nil)
      (.cons (.step .symm .nil (.cons 0 .nil)) .nil)
  | .arithEqElim int a b, _, _ =>
    .cons (.step (StaticProc.arithEqElimRule int).toCpc (argListT [a.toEo, b.toEo]) .nil) .nil
  | .arraysRow false a i e j, _, _ =>
    StaticProc.scopedCmds (ArraysLemma.rowHyp false a i e j) .arrays_read_over_write
      (.cons (ArraysLemma.select (ArraysLemma.store a i e) j).toEo .nil)
  | .arraysRow true a i e j, _, _ =>
    StaticProc.scopedCmds (ArraysLemma.rowHyp true a i e j) .arrays_read_over_write_contra .nil
  | .arraysExt a b, _, _ => StaticProc.scopedCmds (ArraysLemma.extHyp a b) .arrays_ext .nil
  | .arraysRow1 a i e, _, _ =>
    StaticProc.lemmaCmds (.step .arrays_read_over_write_1
      (.cons (ArraysLemma.select (ArraysLemma.store a i e) i).toEo .nil) .nil)
  | .setsEmpty r x E, _, _ => r.cmds x E
  | .setsEval, n, m => .cons (.step .sets_eval_op (.cons (eqFormula n m) .nil) .nil) .nil
  | .setsChooseMember a _, _, _ =>
    StaticProc.lemmaCmds (.step .sets_choose_member (.cons (SetsLemma.choose a).toEo .nil) .nil)
  | .setsExt a b, _, _ => StaticProc.scopedCmds (SetsLemma.extHyp a b) .sets_ext .nil
  | .quantAlpha vs ts, n, _ =>
    .cons (.step .alpha_equiv (.cons n.toEo (.cons (eoList (vs.map Node.toEo))
      (.cons (eoList (ts.map Node.toEo)) .nil))) .nil) .nil
  | .quantInstantiate q ts _, _, _ =>
    StaticProc.scopedCmds q .instantiate (.cons (eoList (ts.map Node.toEo)) .nil)
  | .quantSkolemize q _, _, _ => StaticProc.scopedCmds (Node.notNode q) .skolemize .nil
  | .stringExt _ s t, _, _ => StaticProc.scopedCmds (StringsExt.hyp s t) .string_ext .nil
  | .stringLengthPos s _, _, _ => StaticProc.lemmaCmds (.step .string_length_pos (.cons s.toEo .nil) .nil)
  | .stringCodeInj s t, _, _ => StaticProc.lemmaCmds (.step .string_code_inj (.cons s.toEo (.cons t.toEo .nil)) .nil)
  | .stringEagerReduction t, _, _ => StaticProc.lemmaCmds (.step .string_eager_reduction (.cons t.toEo .nil) .nil)
  | .stringReduction t, _, _ => StaticProc.lemmaCmds (.step .string_reduction (.cons t.toEo .nil) .nil)
  | .reUnfoldPos s r _, _, _ => StaticProc.scopedCmds (ReUnfold.hyp true s r) .re_unfold_pos .nil
  | .reUnfoldNeg s r _ none, _, _ => StaticProc.scopedCmds (ReUnfold.hyp false s r) .re_unfold_neg .nil
  | .reUnfoldNeg s r _ (some rev), _, _ =>
    StaticProc.scopedCmds (ReUnfold.hyp false s r) .re_unfold_neg_concat_fixed (.cons (.Boolean rev) .nil)
  | .stringLengthNonEmpty s t, _, _ =>
    StaticProc.scopedCmds (StringsLemma.nonEmptyHyp s t) .string_length_non_empty .nil
  | .stringContains x y, _, _ =>
    StaticProc.lemmaCmds (.step .string_eager_reduction (.cons (StringsReduce.Reduce.contains x y).toEo .nil) .nil)
  | .seqUnitInj x y, _, _ => StaticProc.scopedCmds (StringsInference.unitEq x y) .string_seq_unit_inj .nil
  | .reInter x r s, _, _ =>
    StaticProc.scopedCmds (StringsInference.mem x r) .re_inter .nil
      (some (StringsInference.mem x s))
  | .reConcat x r y s, _, _ =>
    StaticProc.scopedCmds (StringsInference.mem x r) .re_concat .nil
      (some (StringsInference.mem y s))
  | .stringDecompose x k, _, _ =>
    StaticProc.scopedCmds (StringsInference.nonneg k) .string_decompose (.cons (.Boolean false) .nil)
      (some (StringsInference.bound x k))
  | .concatLprop rev t s a b _, _, _ =>
    StaticProc.scopedCmds (ConcatEq.hyp t s) .concat_lprop (.cons (.Boolean rev) .nil)
      (some (StringsInference.longer a b))
  | .concatCprop rev t s u _ _, _, _ =>
    StaticProc.scopedCmds (ConcatEq.hyp t s) .concat_cprop (.cons (.Boolean rev) .nil)
      (some (ConcatEq.lenNonZero u))
  | .concatSplit rev t s a b _, _, _ =>
    StaticProc.scopedCmds (ConcatEq.hyp t s) .concat_split (.cons (.Boolean rev) .nil)
      (some (ConcatEq.lenNe a b))
  | .concatCsplit rev t s u _, _, _ =>
    StaticProc.scopedCmds (ConcatEq.hyp t s) .concat_csplit (.cons (.Boolean rev) .nil)
      (some (ConcatEq.lenNonZero u))
  | .concatUnify rev s t s₁ t₁, _, _ =>
    StaticProc.scopedCmds (ConcatEq.hyp s t) .concat_unify (.cons (.Boolean rev) .nil)
      (some (ConcatEq.lenEq s₁ t₁))
  | .concatEq rev s t _, _, _ =>
    StaticProc.scopedCmds (ConcatEq.hyp s t) .concat_eq (.cons (.Boolean rev) .nil)
  | .split x, _, _ => StaticProc.lemmaCmds (.step .split (.cons x.toEo .nil) .nil)
  | .dtSplit _ _ t, _, _ => StaticProc.lemmaCmds (.step .dt_split (.cons t.toEo .nil) .nil)

end Telos
