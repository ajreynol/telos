import Init.Data.Array.BinSearch
import Telos.Core.Step.Certified
import Telos.Core.Step.Rule
import Telos.Core.Profile

/-!
# CPC proofs of rewrites

`emitProof` turns a certified rewrite `Rw t` into a CPC proof of `(= t s)`,
where `s` is the result.

Static and semantic steps supply the rule arguments. Congruence lifts
child rewrites to the parent, and `trans` joins consecutive steps.
The printer emits the resulting steps directly. No replay is needed to
recover intermediate conclusions.

Proof export is not part of the theorems (`TRUSTED.md`), and they do not depend on it.
-/

namespace Telos.Proof

/-- What a proof step does to the proof's stack of facts. -/
inductive StepKind where
  /-- A rule step: pushes its conclusion. -/
  | step
  /-- `assume-push`: pushes the assumption (the step's one argument). -/
  | assume
  /-- `step-pop`: pops the facts down to the last assumption, and pushes its
  conclusion, which may use it. -/
  | pop
  deriving DecidableEq, Inhabited

/-- Step arguments use Telos nodes, sorts and operator kinds. -/
inductive PArg where
  | node (n : Node)
  | sort (t : TypeNode)
  /-- A CPC list. Its elements share definitions with the rest of the proof. -/
  | nodes (xs : List Node)
  /-- A run of operands, including the empty run, with its terminator. -/
  | list (op : Kind) (nil : Node) (xs : List Node)
  /-- Bit-blast steps can mention an indexed bit and a packed word before
  they have been related to the Boolean circuit. -/
  | bit (i : Nat) (n : Node)
  | word (bits : List PArg)
  | app (op : Op) (args : List PArg)

instance : Inhabited PArg := ⟨.node .mkFalse⟩

/-- The identity for a typed CPC operand list, in the original Telos sort. -/
def listNil? (op : Kind) (t : TypeNode) : Option Node :=
  match op, t with
  | .ADD, .integer => some (.const (.integer 0))
  | .MULT, .integer => some (.const (.integer 1))
  | .ADD, .real => some (.const (.rational 0))
  | .MULT, .real => some (.const (.rational 1))
  | .STRING_CONCAT, t => ConcatEq.emptyOf t
  | .BITVECTOR_CONCAT, .bitVector _ => some (.const (.bitVector 0 0))
  | .BITVECTOR_AND, .bitVector (.ofNat w) => some (.const (.bitVector w (2 ^ w - 1)))
  | .BITVECTOR_OR, .bitVector w | .BITVECTOR_XOR, .bitVector w | .BITVECTOR_ADD, .bitVector w => some (.const (.bitVector w 0))
  | .BITVECTOR_MULT, .bitVector w => some (.const (.bitVector w (if w == 0 then 0 else 1)))
  | _, _ => none

def PArg.reList (inter : Bool) (xs : List Node) : PArg :=
  if inter then .list .REGEXP_INTER (.mkNode .REGEXP_ALL #[]) xs
  else .list .REGEXP_UNION (.mkNode .REGEXP_NONE #[]) xs

def PArg.reConcat (xs : List Node) : PArg :=
  .list .REGEXP_CONCAT (.mkNode .STRING_TO_REGEXP #[.const (.string [])]) xs

/-- A proof step, with premises given by position in the proof. -/
structure Step where
  rule : RuleId
  args : List PArg
  premises : List Nat
  kind : StepKind := .step
  deriving Inhabited

/-- The steps so far, and the positions of the facts on the stack. -/
structure EmitState where
  steps : Array Step := #[]
  stack : Array Nat := #[]
  /-- When enabled, previously emitted chains, keyed by their equation. A
certificate shares the certificates of shared subterms: emitted without reuse,
it is walked as a tree. -/
  rewriteFacts : Option (Std.HashMap (Key × Key) (Array Nat)) := some {}

abbrev EmitM := StateT EmitState (Except String)

/-- Compute the typed end once for all list arguments of a sequence rule. -/
private def wordArgs (seed : Node) : EmitM (TypeNode × (List Node → PArg)) := do
  let some (t, nil) := ConcatEq.typedEmpty? seed | throw "expected a string or sequence"
  return (t, PArg.list .STRING_CONCAT nil)

/-- The place on the stack of the last assumption among its first `k` facts. -/
private def lastAssume (steps : Array Step) (stack : Array Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if (steps[stack[k]!]! : Step).kind == .assume then some k else lastAssume steps stack k

/-- Add a step; return its position. (By `modifyGet`, so that the arrays are
updated in place, not copied.) -/
def push (s : Step) : EmitM Nat := modifyGet fun st =>
  let i := st.steps.size
  let stack := match s.kind with
    | .pop =>
      -- drop the facts down to (and including) the last assumption
      match lastAssume st.steps st.stack st.stack.size with
      | some k => st.stack.shrink k
      | none => st.stack
    | _ => st.stack
  (i, { st with steps := st.steps.push s, stack := stack.push i })

private def templateArgs (r : TRule) (args : List Node) : List PArg :=
  insertAt (r.tyArgsWith (.sort .string)) (args.map .node)

private def orient (rev : Bool) (p : Nat) : EmitM Nat :=
  if rev then push ⟨.symm, [], [p], .step⟩ else pure p

/-- A lemma rewrites true to the proven formula. An equality proof may
request the opposite direction, in which case no symmetry step is needed. -/
private def emitLemma (reverse : Bool) (rule : RuleId) (args : List PArg)
    (assumptions : List Node := []) : EmitM Nat := do
  let prems ← assumptions.mapM fun a => push ⟨.refl, [.node a], [], .assume⟩
  let mut p ← push ⟨rule, args, prems, .step⟩
  for _ in prems do
    p ← push ⟨.scope, [], [p], .pop⟩
  orient (!reverse) (← push ⟨.true_intro, [], [p], .step⟩)

/-- Emit a static certificate directly from its node arguments. The
corresponding command lists in `StaticProc.cmds` specify the verification
theorem. They are unnecessary for both rewriting and proof export. -/
def emitStatic (p : StaticProc) (n m : Node) (reverse : Bool := false) : EmitM Nat := do
  let step := fun (rule : RuleId) (args : List PArg) => do
    orient reverse (← push ⟨rule, args, [], .step⟩)
  let back := fun (rule : RuleId) (args : List PArg) => do
    orient (!reverse) (← push ⟨rule, args, [], .step⟩)
  let eq := fun (rule : RuleId) => step rule [.node (.eqNode n m)]
  let lem := fun (rule : RuleId) (args : List PArg) => emitLemma reverse rule args
  let underHyp := fun (as : List Node) (rule : RuleId) (args : List PArg) => emitLemma reverse rule args as
  let flag := fun b => [PArg.node (.mkBool b)]
  let int := fun i => PArg.node (.const (.integer i))
  let bools := fun b => PArg.list (DeMorgan.kind b) (.mkBool b)
  match p with
  | .distinct b => eq (if b then .distinct_true else .distinct_card_conflict)
  | .arithNorm _ | .arithPoly => eq .arith_poly_norm
  | .arithRel a b =>
    let f ← push ⟨.arith_poly_norm, [.node (.eqNode a b)], [], .step⟩
    orient reverse (← push ⟨.arith_poly_norm_rel, [.node (.eqNode n m)], [f], .step⟩)
  | .template r args rev => (if rev then back else step) r.rule (templateArgs r args)
  | .aci => eq .aci_norm
  | .absorb =>
    if Absorb.check n m then eq .absorb else back .absorb [.node (.eqNode m n)]
  | .quantRewrite .patterns => step .refl [.node n]
  | .quantRewrite .splitPrenex => back .quant_merge_prenex [.node (.eqNode m n)]
  | .quantRewrite r => eq r.ruleId
  | .dtRewrite (.condDeq t a b) =>
    let f ← push ⟨.dt_cons_eq_clash, [.node (.eqNode (.eqNode a b) .mkFalse)], [], .step⟩
    orient reverse (← push ⟨.eq_cond_deq, [.node t, .node a, .node b], [f], .step⟩)
  | .dtRewrite r => eq r.ruleId
  | .lenConcat a b cs =>
    let (_, tail) ← wordArgs a
    step .str_len_concat_rec [.node a, .node b, tail cs]
  | .revConcat a cs z =>
    let (_, tail) ← wordArgs a
    step .seq_rev_concat [.node a, tail cs, .node z]
  | .arithString approx => eq (if approx then .arith_string_pred_safe_approx else .arith_string_pred_entail)
  | .reSplit inter s a b cs =>
    step (if inter then .str_in_re_inter_elim else .str_in_re_union_elim)
      [.node s, .node a, .node b, .reList inter cs]
  | .reStarUnion dropEmpty xs ys =>
    step (if dropEmpty then .re_star_union_drop_emp else .re_star_union_char)
      [.reList false xs, .reList false ys]
  | .reConcatPair c xs ys =>
    match c with
    | .swap r => step .re_concat_star_swap [.reConcat xs, .node r, .reConcat ys]
    | .repeatStar r => step .re_concat_star_repeat [.reConcat xs, .node r, .reConcat ys]
    | .merge s t => step .re_concat_merge [.reConcat xs, .node s, .node t, .reConcat ys]
  | .boolList (.complement conj negFirst pre x mid post) =>
    let r := if conj then (if negFirst then RuleId.bool_and_conf2 else .bool_and_conf)
      else (if negFirst then .bool_or_taut2 else .bool_or_taut)
    step r [bools conj pre, .node x, bools conj mid, bools conj post]
  | .boolList (.distrib a b cs d ds) =>
    step .bool_or_and_distrib [.node a, .node b, bools true cs, .node d, bools false ds]
  | .deMorgan conj a b cs => step (DeMorgan.rule conj) [.node a, .node b, bools conj cs]
  | .dtTester inst .. => eq (DtTester.rule inst)
  | .reEqElim .. => eq .re_eq_elim
  | .reIncl inter .. => eq (ReIncl.rule inter)
  | .reLoop => eq .re_loop_elim
  | .reSigma starred => eq (ReSigma.rule starred)
  | .reConcatStar => eq .str_in_re_concat_star_char
  | .reNullable | .reAtom | .reComposite => eq .str_in_re_eval
  | .reEvalBoundary rule => eq rule.ruleId
  | .strOverlap rule => eq rule.ruleId
  | .reIndexOf => eq .str_indexof_re_eval
  | .reReplace => eq .str_replace_re_eval
  | .reReplaceAll => eq .str_replace_re_all_eval
  | .reConsume => eq .str_in_re_consume
  | .strMultiset | .seqMultiset => eq .str_ctn_multiset_subset
  | .seqEval | .seqEmptyLen _ => eq .seq_eval_op
  | .evalConst => step .evaluate [.node n]
  | .evalConstRev => back .evaluate [.node m]
  | .purify => back .skolem_intro [.node m]
  | .iteLemma c t e => lem .ite_eq [.node (.mkNode .ITE #[c, t, e])]
  | .purifyLemma k => lem .skolem_intro [.node (.mkPurifySkolem k)]
  | .arithRed t => lem .arith_reduction [.node t]
  | .arithMultBound pos k u x y =>
    lem (if pos then .arith_mult_pos else .arith_mult_neg) [.node u, .node (.mkNode k #[x, y])]
  | .arithMultTangent x y a b geq =>
    step .arith_mult_tangent [.node x, .node y, .node a, .node b, .node (.mkBool geq)]
  | .ubvRange b _ => lem .ubv_to_int_range [.node (.mkNode .BITVECTOR_UBV_TO_INT #[b])]
  | .sbvElim b w =>
    let i ← push ⟨.evaluate, [.node (SbvElim.indexExpr b)], [], .step⟩
    let ix ← orient true i
    let bound ← push ⟨.evaluate, [.node (SbvElim.boundExpr b)], [], .step⟩
    let hi ← orient true bound
    orient reverse (← push ⟨.uf_sbv_to_int_elim, [.node b, int ((w : Int) - 1), int (2 ^ w)], [ix, hi], .step⟩)
  | .ubvGeq b c w =>
    let size ← push ⟨.evaluate, [.node (.mkNode .BITVECTOR_SIZE #[b])], [], .step⟩
    let f ← orient true size
    orient reverse (← push ⟨.uf_bv2nat_geq_elim, [.node b, int c, int w], [f], .step⟩)
  | .bvConvert dir .. => eq dir.rule
  | .bvMulOverflow s .. => eq (if s then .bv_smulo_elim else .bv_umulo_elim)
  | .bvXorComm a b _ => step .bv_commutative_xor [.node a, .node b]
  | .bvXorSolve a b c _ => back .bv_eq_xor_solve [.node a, .node b, .node c]
  | .arithEqElim isInt a b => step (StaticProc.arithEqElimRule isInt) [.node a, .node b]
  | .arraysRow contra a i e j =>
    let hyp := ArraysLemma.rowHyp contra a i e j
    if contra then underHyp [hyp] .arrays_read_over_write_contra []
    else underHyp [hyp] .arrays_read_over_write [.node (ArraysLemma.select (ArraysLemma.store a i e) j)]
  | .arraysExt a b => underHyp [ArraysLemma.extHyp a b] .arrays_ext []
  | .arraysRow1 a i e =>
    lem .arrays_read_over_write_1 [.node (ArraysLemma.select (ArraysLemma.store a i e) i)]
  | .setsEmpty r x E =>
    let e := EmptySetRule.empty E
    let one := fun rule => step rule [.node x, .sort (.set E)]
    let two := fun rule a b => do
      let h ← push ⟨.refl, [.node e], [], .step⟩
      orient reverse (← push ⟨rule, [.node a, .node b, .sort (.set E)], [h], .step⟩)
    match r with
    | .unionL => two .sets_union_emp1 e x
    | .unionR => two .sets_union_emp2 x e
    | .interL => two .sets_inter_emp1 e x
    | .interR => two .sets_inter_emp2 x e
    | .minusL => two .sets_minus_emp1 e x
    | .minusR => two .sets_minus_emp2 x e
    | .member => two .sets_member_emp x e
    | .eqSingleton => two .sets_eq_singleton_emp e x
    | .isEmpty => one .sets_is_empty_elim
    | .minusSelf => one .sets_minus_self
  | .setsEval => eq .sets_eval_op
  | .setsChooseMember a _ => lem .sets_choose_member [.node (SetsLemma.choose a)]
  | .setsExt a b => underHyp [SetsLemma.extHyp a b] .sets_ext []
  | .quantAlpha vs ts => step .alpha_equiv [.node n, .nodes vs, .nodes ts]
  | .quantInstantiate q ts _ => underHyp [q] .instantiate [.nodes ts]
  | .quantSkolemize q _ => underHyp [.notNode q] .skolemize []
  | .stringExt _ s t => underHyp [StringsExt.hyp s t] .string_ext []
  | .stringLengthPos s _ => lem .string_length_pos [.node s]
  | .stringCodeInj s t => lem .string_code_inj [.node s, .node t]
  | .stringEagerReduction t => lem .string_eager_reduction [.node t]
  | .stringReduction t => lem .string_reduction [.node t]
  | .reUnfoldPos s r _ => underHyp [ReUnfold.hyp true s r] .re_unfold_pos []
  | .reUnfoldNeg s r _ none => underHyp [ReUnfold.hyp false s r] .re_unfold_neg []
  | .reUnfoldNeg s r _ (some rev) =>
    underHyp [ReUnfold.hyp false s r] .re_unfold_neg_concat_fixed (flag rev)
  | .stringLengthNonEmpty s t => underHyp [StringsLemma.nonEmptyHyp s t] .string_length_non_empty []
  | .stringContains x y => lem .string_eager_reduction [.node (StringsReduce.Reduce.contains x y)]
  | .seqUnitInj x y => underHyp [StringsInference.unitEq x y] .string_seq_unit_inj []
  | .reInter x r s => underHyp [StringsInference.mem x r, StringsInference.mem x s] .re_inter []
  | .reConcat x r y s => underHyp [StringsInference.mem x r, StringsInference.mem y s] .re_concat []
  | .stringDecompose x k =>
    underHyp [StringsInference.nonneg k, StringsInference.bound x k] .string_decompose (flag false)
  | .concatLprop rev t s a b _ =>
    underHyp [ConcatEq.hyp t s, StringsInference.longer a b] .concat_lprop (flag rev)
  | .concatCprop rev t s u .. =>
    underHyp [ConcatEq.hyp t s, ConcatEq.lenNonZero u] .concat_cprop (flag rev)
  | .concatSplit rev t s a b _ =>
    underHyp [ConcatEq.hyp t s, ConcatEq.lenNe a b] .concat_split (flag rev)
  | .concatCsplit rev t s u _ =>
    underHyp [ConcatEq.hyp t s, ConcatEq.lenNonZero u] .concat_csplit (flag rev)
  | .concatUnify rev s t a b => underHyp [ConcatEq.hyp s t, ConcatEq.lenEq a b] .concat_unify (flag rev)
  | .concatEq rev s t _ => underHyp [ConcatEq.hyp s t] .concat_eq (flag rev)
  | .split x => lem .split [.node x]
  | .dtSplit _ _ t => lem .dt_split [.node t]

private def emitBvPolyEq (w : Nat) (c : Int) (l r a b : Node) : EmitM Nat := do
  let diff (k : Int) (x y : Node) := Node.mkNode .BITVECTOR_MULT
    #[.const (.bitVector w (k % (2 ^ w : Nat))), .mkNode .BITVECTOR_SUB #[x, y]]
  let h ← push ⟨.bv_poly_norm, [.node (.eqNode (diff 1 l r) (diff c a b))], [], .step⟩
  push ⟨.bv_poly_norm_eq, [.node (.eqNode (.eqNode l r) (.eqNode a b))], [h], .step⟩

/-- The fact `(= a b)` from a chain of facts `(= a a₁) (= a₁ a₂) … (= aₖ b)`:
`refl` for an empty chain, the fact itself for one, `trans` otherwise. -/
def closeChain (a : Node) (chain : Array Nat) : EmitM Nat :=
  match chain.toList with
  | [] => push ⟨.refl, [.node a], [], .step⟩
  | [p] => pure p
  | ps => push ⟨.trans, [], ps, .step⟩

/-- The congruence step for `n`, given the facts `(= cᵢ dᵢ)` for its children
(for a binder, the fact for its body). For `distinct`, whose CPC argument is a
typed list, `pairwise_cong`. -/
def congStep (n : Node) (op : Op) (eqs : List Nat) : EmitM Nat :=
  let rule : RuleId := match op with
    | .kind .DISTINCT => .pairwise_cong
    | .kind k => if k.isRightAssocNil then .nary_cong else .cong
    | _ => .cong
  push ⟨rule, [.node n], eqs, .step⟩

/-- Under the facts that the marked components are empty, replace them by
congruence and apply the certified rewrite to the shorter concatenation. -/
private def lenEmptyComponents (c : LenUnify) (emptyFacts : Array Nat) (masked : Nat) : EmitM Nat := do
  let mut eqs := #[]
  let mut j := 0
  for (piece, mark) in c.parts do
    if mark.isSome then
      let some f := emptyFacts[j]? | throw "missing empty component fact"
      eqs := eqs.push f
      j := j + 1
    else
      eqs := eqs.push (← push ⟨.refl, [.node piece], [], .step⟩)
  let eq ← congStep c.y (.kind .STRING_CONCAT) eqs.toList
  push ⟨.trans, [], [eq, masked], .step⟩

/-- Export the two directions of a length-based unification. Each pair
of premise facts is already on the stack outside the two scopes. -/
private def lenUnifyE (c : LenUnify) (facts : Array (Nat × Nat)) (masked : Nat) : EmitM Nat := do
  let n := c.lhs
  let m := c.rhs
  let orient (p : Nat) := if c.flipped then push ⟨.symm, [], [p], .step⟩ else pure p
  let xy ← orient (← push ⟨.refl, [.node n], [], .assume⟩)
  let lxy ← congStep (LenConcat.lenNode c.x) (.kind .STRING_LENGTH) [xy]
  let mut zf := #[]
  for ((piece, s), j) in c.zeros.toList.zipIdx do
    let some (g, r) := facts[j]? | throw "missing length premise"
    let gf ← push ⟨.true_elim, [], [g], .step⟩
    let rs ← push ⟨.refl, [.node s], [], .step⟩
    let gg ← congStep (LenUnify.bound s c.x) (.kind .GEQ) [rs, lxy]
    let g' ← push ⟨.eq_resolve, [], [gf, gg], .step⟩
    let npos ← push ⟨.eq_resolve, [], [g', r], .step⟩
    let slp ← push ⟨.string_length_pos, [.node piece], [], .step⟩
    let z ← push ⟨.resolution, [.node .mkTrue, .node (LenUnify.positive piece)], [slp, npos], .step⟩
    zf := zf.push (← push ⟨.and_elim, [.node (.const (.integer 1))], [z], .step⟩)
  let yy ← lenEmptyComponents c zf masked
  let main ← orient (← push ⟨.trans, [], [xy, yy], .step⟩)
  let conj ← push ⟨.and_intro, [], main :: zf.toList, .step⟩
  let impl₁ ← push ⟨.scope, [], [conj], .pop⟩
  let h ← push ⟨.refl, [.node m], [], .assume⟩
  let mf ← orient (← push ⟨.and_elim, [.node (.const (.integer 0))], [h], .step⟩)
  let mut zf₂ := #[]
  for j in [0:c.zeros.size] do
    zf₂ := zf₂.push (← push ⟨.and_elim, [.node (.const (.integer (j + 1)))], [h], .step⟩)
  let yy₂ ← lenEmptyComponents c zf₂ masked
  let back ← push ⟨.symm, [], [yy₂], .step⟩
  let orig ← orient (← push ⟨.trans, [], [mf, back], .step⟩)
  let impl₂ ← push ⟨.scope, [], [orig], .pop⟩
  let both ← push ⟨.and_intro, [], [impl₁, impl₂], .step⟩
  let de ← push ⟨.bool_dual_impl_eq, [.node n, .node m], [], .step⟩
  push ⟨.eq_resolve, [], [both, de], .step⟩

/-- How to emit the steps that have no CPC commands: a semantic step from `n`
to `k` (its fact `(= n k)`), and a substitution step, given the facts of its
certified rewrites (`TriPlan.rws`). The rewriter's are in
`Telos/Rewriter/Theory/BVExtractProof.lean` (`rewriterExt`), and the
preprocessor's in `Telos/Preprocess/ProofExt.lean` (`preprocessExt`). -/
structure Ext where
  semantic : SemProc → Node → Node → EmitM Nat
  tri : TriPlan → Node → Node → Array Nat → EmitM Nat

/-- No proofs for semantic and substitution steps. -/
def Ext.none : Ext where
  semantic _ _ _ := throw "a semantically justified step has no CPC proof"
  tri _ _ _ _ := throw "a substitution step has no CPC proof"

/-- `act`, timed under `key` in the profile's category `emit`. -/
def timedE {α : Type} (key : String) (act : EmitM α) : EmitM α :=
  fun s => Profile.time "emit" (fun _ => key) fun _ => act s

mutual

/-- The positions of a chain of facts proving `(= n m)`. Reuse a chain
only while every fact in it is still on the proof stack. -/
partial def emitChainWith (X : Ext) : {n m : Node} → Certified n m → EmitM (Array Nat)
  | _, _, .refl _ => pure #[]
  | n, m, c => do
    let enabled ← modifyGet fun s => (s.rewriteFacts.isSome, s)
    if !enabled then return ← emitChainSteps X c
    let key : Key × Key := (⟨n⟩, ⟨m⟩)
    let cached ← modifyGet fun s =>
      (s.rewriteFacts.bind fun facts => (facts.get? key).filter
        (·.all fun i => s.stack.binSearchContains i (· < ·)), s)
    if let some chain := cached then return chain
    let chain ← emitChainSteps X c
    modify fun s => { s with rewriteFacts := s.rewriteFacts.map (·.insert key chain) }
    return chain

private partial def emitChainSteps (X : Ext) : {n m : Node} → Certified n m → EmitM (Array Nat)
  | _, _, .refl _ => pure #[]
  | _, _, @Certified.symm _ k _ _ c rest => do
    let f ← closeChain k (← emitChainWith X c)
    let p ← push ⟨.symm, [], [f], .step⟩
    return #[p] ++ (← emitChainWith X rest)
  | _, _, @Certified.congrArg op cs _ i _ hi _ _ hc rest => do
    let ch ← emitChainWith X hc
    -- No step for a child that does not change (no `refl` facts either).
    if ch.isEmpty then return ← emitChainWith X rest
    let mut eqs := #[]
    for h : j in [0:cs.size] do
      if j == i then eqs := eqs.push (← closeChain cs[i] ch)
      else eqs := eqs.push (← closeChain cs[j] #[])
    let p ← congStep (.app op cs) op eqs.toList
    return #[p] ++ (← emitChainWith X rest)
  | _, _, @Certified.congr op cs _ _ _ _ _ hc rest => do
    let chains ← (List.range cs.size).attach.mapM fun ⟨j, hj⟩ =>
      emitChainWith X (hc j (List.mem_range.1 hj))
    let p ← if chains.all (·.isEmpty) then pure none
      else do
        let eqs ← (List.range cs.size).attach.mapM fun ⟨j, hj⟩ =>
          closeChain (cs[j]'(List.mem_range.1 hj)) chains[j]!
        some <$> congStep (.app op cs) op eqs
    return p.toArray ++ (← emitChainWith X rest)
  | n, _, @Certified.static _ k _ proc _ rest => do
    let p ← emitStatic proc n k
    return #[p] ++ (← emitChainWith X rest)
  | n, _, @Certified.semantic _ k _ p _ rest => do
    -- `entail`, `distinctElim` and `distinctDup` are the CPC steps
    -- `arith_string_pred_entail`, `distinct_elim` and `distinct-false`, of
    -- the equation
    let key : String := match p with
      | .reorg => "reorg" | .learn _ => "learn" | .strSplit .. => "strSplit" | .entail => "entail"
      | .staticLearn => "staticLearn"
      | .arithMultSign .. => "arith_mult_sign"
      | .distinctElim => "distinctElim"
      | .distinctDup .. => "distinctDup"
      | .bvAddSolve .. => "bv_poly_norm_eq"
      | .bvPermute | .bvPoly => "bv_poly_norm"
      | .bvPolyEq .. => "bv_poly_norm_eq"
      | .bvScaleSolve .. => "bv_poly_norm_eq"
      | .bvExtractConcat .. => "bvExtractConcat"
      | .bvConcatMerge _ => "bvConcatMerge"
      | .bvExtractWhole => "bv-extract-whole"
      | .bvXorNorm => "bvXorNorm"
      | .bvBitNorm _ => "bvBitNorm"
      | .bvWord _ => "bvWord"
    let f ← match p with
      | .entail => push ⟨.arith_string_pred_entail, [.node (Node.eqNode n k)], [], .step⟩
      | .arithMultSign h m => do
        let i ← push ⟨.arith_mult_sign, [.node h, .node m], [], .step⟩
        push ⟨.true_intro, [], [i], .step⟩
      | .distinctElim => push ⟨.distinct_elim, [.node (Node.eqNode n k)], [], .step⟩
      | .distinctDup .. => push ⟨.distinct_false, [.node (Node.eqNode n k)], [], .step⟩
      | .bvAddSolve w before x after r =>
        emitBvPolyEq w 1 (BvAddSolve.sum w (before ++ x :: after)) r x (BvAddSolve.difference w before after r)
      | .bvPermute | .bvPoly => push ⟨.bv_poly_norm, [.node (Node.eqNode n k)], [], .step⟩
      | .bvPolyEq w flip l r a b =>
        emitBvPolyEq w (if flip then -1 else 1) l r a b
      | .bvScaleSolve s w x r => emitBvPolyEq w s.factor (s.lhsTerm w x) r x (s.inverse.lhsTerm w r)
      | _ => timedE key (X.semantic p n k)
    return #[f] ++ (← emitChainWith X rest)
  | n, _, @Certified.tri _ k _ P _ rws rest => do
    let mut facts := #[]
    for h : r in [0:P.rws.size] do
      let ch ← emitChainWith X (rws r h.upper)
      facts := facts.push (← closeChain P.rws[r].1 ch)
    let f ← timedE "tri" (X.tri P n k facts)
    return #[f] ++ (← emitChainWith X rest)
  | _, _, @Certified.prem _ _ _ r args ps _ ca cb rest => do
    -- each premise `(= a b)`: `(= a c)`, and `(= b c)` reversed by `symm`
    let mut facts := #[]
    for h : i in [0:ps.length] do
      let cha ← emitChainWith X (ca i h.upper)
      let chb ← emitChainWith X (cb i h.upper)
      let f ← if chb.isEmpty then closeChain ps[i].1 cha else do
        let fs ← push ⟨.symm, [], [← closeChain ps[i].2.1 chb], .step⟩
        if cha.isEmpty then pure fs else push ⟨.trans, [], [← closeChain ps[i].1 cha, fs], .step⟩
      facts := facts.push f
    let p ← push ⟨r.rule, templateArgs r args, facts.toList, .step⟩
    return #[p] ++ (← emitChainWith X rest)
  | _, _, .containsConcat c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let (_, tail) ← wordArgs c.piece
    let args := [tail c.before, .node c.piece, .node c.other,
      tail c.after]
    let rule := if c.contra then RuleId.str_contains_concat_find_contra else .str_contains_concat_find
    let f ← push ⟨rule, args, [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .containsSplitChar c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let (_, tail) ← wordArgs c.second
    let f ← push ⟨.str_contains_split_char, [.node c.first, .node c.second, tail c.rest, .node c.needle],
      [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .substrConcatTail c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let (_, tail) ← wordArgs c.second
    let f ← push ⟨.str_substr_concat2, [.node c.first, .node c.second, tail c.rest, .node c.start, .node c.count],
      [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .seqEmpty c _ ps rest => do
    let facts ← match hp : c.premise with
      | none => pure []
      | some p => do pure [← closeChain p.1 (← emitChainWith X (ps p hp))]
    let some ty := c.s.checkedType | throw "expected a sequence"
    let args := c.args.map PArg.node ++ [.sort ty]
    let f ← push ⟨c.template.rule, args, facts, .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .numericList c _ ps rest => do
    let mut facts := #[]
    for h : i in [0:c.premises.length] do
      let ch ← emitChainWith X (ps i h.upper)
      facts := facts.push (← closeChain c.premises[i].1 ch)
    let (rule, args) : RuleId × List PArg := match c with
      | .modOverMod mul d xs a ys =>
        let list := PArg.list (if mul then .MULT else .ADD) (.const (.integer (if mul then 1 else 0)))
        (if mul then .arith_mod_over_mod_mult else .arith_mod_over_mod,
          [.node d, list xs, .node a, list ys])
      | .ultAddOne x xs ys w =>
        let list := PArg.list .BITVECTOR_ADD (.const (.bitVector w 0))
        (.bv_ult_add_one, [.node x, list xs, list ys, .node (NumericList.one w), .node (.const (.integer w))])
    let f ← push ⟨rule, args, facts.toList, .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .strConcat c _ ps rest => do
    let mut facts := #[]
    for h : i in [0:c.premises.length] do
      let ch ← emitChainWith X (ps i h.upper)
      facts := facts.push (← closeChain c.premises[i].1 ch)
    let (ty, tail) ← match c with
      | .unify _ a .. | .unifyBase _ a .. | .clash _ a .. | .clash2 _ a ..
      | .nthFirst _ a .. | .nthAfter a .. | .updateFirst a .. | .replacePrefixConcat a ..
      | .split a .. | .strip a .. | .indexFirst a .. | .indexTooLong _ a ..
      | .replaceFirst a .. | .replacePrefix a .. | .indexFind _ a .. | .replaceFind _ a ..
      | .replaceOne _ a .. => wordArgs a
      | .convertCase .. | .toInt .. | .base .. | .compare .. | .stripInt .. =>
        pure (.string, PArg.list .STRING_CONCAT (.const (.string [])))
    let (rule, args) : RuleId × List PArg := match c with
      | .unify rev s a xs b ys =>
        (if rev then .str_concat_unify_rev else .str_concat_unify,
          [.node s, .node a, tail xs, .node b, tail ys])
      | .unifyBase rev s a xs _ =>
        (if rev then .str_concat_unify_base_rev else .str_concat_unify_base,
          [.node s, .node a, tail xs, .sort ty])
      | .clash rev a xs b ys =>
        (if rev then .str_concat_clash_rev else .str_concat_clash,
          [.node a, tail xs, .node b, tail ys])
      | .clash2 rev a b ys =>
        (if rev then .str_concat_clash2_rev else .str_concat_clash2,
          [.node a, .node b, tail ys])
      | .convertCase lower a b xs =>
        (if lower then .str_to_lower_concat else .str_to_upper_concat, [.node a, .node b, tail xs])
      | .nthFirst x b xs => (.seq_nth_concat_unit, [.node x, tail (b :: xs)])
      | .nthAfter a xs x ys i => (.seq_nth_concat_unit_gen,
          [.node a, tail xs, .node x, tail ys, .node i])
      | .updateFirst a xs i r => (.str_update_concat_fit0,
          [.node a, tail xs, .node i, .node r])
      | .replacePrefixConcat a xs ys r => (.str_replace_prefix_concat,
          [.node a, tail xs, tail ys, .node r])
      | .toInt xs s ys => (.str_to_int_concat_neg_one, [tail xs, .node s, tail ys])
      | .base true a b xs => (.str_leq_concat_base_1, [.node a, tail xs, .node b])
      | .base false a b ys => (.str_leq_concat_base_2, [.node a, .node b, tail ys])
      | .compare v pre a b xs ys =>
        (if v then .str_leq_concat_true else .str_leq_concat_false,
          [tail pre, .node a, .node b, tail xs, tail ys])
      | .split a b xs s => (.str_contains_cnst_split_leq_one,
          [.node a, .node b, tail xs, .node s])
      | .strip a b xs s => (.str_indexof_strip_char_pre,
          [.node a, .node b, tail xs, .node s])
      | .indexFirst a xs s i => (.str_indexof_contains_pre,
          [.node a, tail xs, .node s, .node i])
      | .indexTooLong rev hay equal extra xs i =>
          (if rev then .str_indexof_len_oob2 else .str_indexof_len_oob,
           [.node hay, .node equal, .node extra, tail xs, .node i])
      | .replaceFirst a xs s r pre post => (.str_replace_find_first_concat,
          [.node a, tail xs, .node s, .node r, .node pre, .node post])
      | .replacePrefix a b xs r => (.str_replace_prefix,
          [.node a, .node b, tail xs, .node r])
      | .indexFind xs s b ys => (.str_indexof_contains_concat_pre,
          [tail xs, .node s, tail ys, .node b])
      | .replaceFind xs s ys r => (.str_replace_find_pre,
          [.node s, .node r, tail xs, tail ys])
      | .replaceOne xs a ys u s r => (.str_replace_one_pre,
          [.node a, .node s, .node r, tail xs, tail ys, .node u])
      | .stripInt true i b xs s => (.str_contains_strip_from_int_pre, [.node i, .node b, tail xs, .node s])
      | .stripInt false i b xs s => (.str_contains_strip_from_int_post, [tail xs, .node b, .node i, .node s])
    let f ← push ⟨rule, args, facts.toList, .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .substrInclude c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let (_, tail) ← wordArgs c.first
    let f ← match c.rule with
      | .within i => push ⟨.str_substr_len_include,
          [.node c.first, tail (c.second :: c.rest), .node i, .node c.count], [fact], .step⟩
      | .takePrefix => push ⟨.str_substr_len_include_pre,
          [.node c.first, .node c.second, tail c.rest, .node c.count], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .reInterConflict c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let part := PArg.reList true
    let f ← push ⟨.re_inter_const_const_conflict,
      [part c.before, .node c.s, part c.middle, .node c.t, part c.after], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .reConcatNullable c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let rule := if c.allFirst then RuleId.re_concat_star_nullable1 else .re_concat_star_nullable2
    let f ← push ⟨rule, [.reConcat c.before, .node c.regex, .reConcat c.after], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .reConstElim c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let rule := match c.rule with
      | .remove i => if i then RuleId.re_inter_const_elim else .re_union_const_elim
      | .whole member => if member then .re_inter_cstring else .re_inter_cstring_neg
    let f ← push ⟨rule, [.node c.regex, .reList c.inter c.rest, .node c.str], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .indexofStrip c _ e a b p rest => do
    let offset ← closeChain c.offset (← emitChainWith X e)
    let nonneg ← closeChain c.nonneg (← emitChainWith X a)
    let bound ← closeChain c.bound (← emitChainWith X b)
    let contains ← closeChain c.contains (← emitChainWith X p)
    let f ← push ⟨.str_indexof_strip_sym_len,
      [.node c.first, .node c.second, .node c.needle, .node c.start, .node c.offset],
      [offset, nonneg, bound, contains], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .arithSum s _ l r rest => do
    let a ← push ⟨.true_elim, [], [← closeChain s.left (← emitChainWith X l)], .step⟩
    let b ← push ⟨.true_elim, [], [← closeChain s.right (← emitChainWith X r)], .step⟩
    let sum ← push ⟨.arith_sum_ub, [], [a, b], .step⟩
    let f ← push ⟨.true_intro, [], [sum], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .lenUnify c _ g z k rest => do
    let mut facts := #[]
    for hi : i in [0:c.zeros.size] do
      let s := c.zeros[i].2
      let a ← closeChain (LenUnify.bound s c.x) (← emitChainWith X (g i hi.upper))
      let b ← closeChain (LenUnify.bound s c.y) (← emitChainWith X (z i hi.upper))
      facts := facts.push (a, b)
    let masked ← closeChain c.masked (← emitChainWith X k)
    let f ← timedE "lenUnify" (lenUnifyE c facts masked)
    return #[f] ++ (← emitChainWith X rest)
  | _, _, @Certified.setNe a b _ _ _ _ _ rest
  | _, _, @Certified.seqNe a b _ _ _ _ _ _ rest => do
    let d ← push ⟨.distinct_values, [.node a, .node b], [], .step⟩
    let f ← push ⟨.false_intro, [], [d], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, @Certified.andElim cs _ j _ c rest => do
    -- `(= true (and cs))`, then `(= (and cs) true)`, `(and cs)`, its conjunct
    -- `cs[j]`, `(= cs[j] true)` and `(= true cs[j])`
    let e ← closeChain Node.mkTrue (← emitChainWith X c)
    let s ← push ⟨.symm, [], [e], .step⟩
    let t ← push ⟨.true_elim, [], [s], .step⟩
    let a ← push ⟨.and_elim, [.node (.const (.integer j))], [t], .step⟩
    let i ← push ⟨.true_intro, [], [a], .step⟩
    let p ← push ⟨.symm, [], [i], .step⟩
    return #[p] ++ (← emitChainWith X rest)
  | _, _, @Certified.ofEq _ _ _ c rest => do
    -- `(= true (= a b))`, then `(= (= a b) true)` and `(= a b)`
    let e ← closeChain Node.mkTrue (← emitChainWith X c)
    let s ← push ⟨.symm, [], [e], .step⟩
    let t ← push ⟨.true_elim, [], [s], .step⟩
    return #[t] ++ (← emitChainWith X rest)
  | _, _, @Certified.congrBody k vs body _ _ pats _ _ hc rest => do
    let ch ← emitChainWith X hc
    let p ← if ch.isEmpty then pure none
      else do
        let e ← closeChain body ch
        some <$> congStep (.app (.kind k) ⟨vs :: body :: pats⟩) (.kind k) [e]
    return p.toArray ++ (← emitChainWith X rest)

end

/-- The positions of a chain of facts proving `(= n m)`, for a chain of
CPC-checked and static steps. -/
def emitChain {n m : Node} (c : Certified n m) : EmitM (Array Nat) := emitChainWith .none c

/-- The steps of a CPC proof of `(= t s)`, for the certified rewrite of `t` to `s`.
Reuse live facts when the certificate contains shared rewrites. -/
def emitProof {t : Node} (r : Rw t) (X : Ext := .none) (reuseFacts : Bool := true) :
    Except String (Array Step) := do
  let init : EmitState := { rewriteFacts := if reuseFacts then some {} else none }
  let ((_ : Nat), st) ← (do closeChain t (← emitChainWith X r.2)).run init
  return st.steps

end Telos.Proof
