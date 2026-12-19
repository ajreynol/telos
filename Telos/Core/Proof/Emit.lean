import Init.Data.Array.BinSearch
import Telos.Core.Step.Certified
import Telos.Core.RuleNames
import Telos.Core.Proof.Eunoia
import Telos.Core.Proof.DatatypePrelude
import Telos.Core.Profile

/-!
# CPC proofs of rewrites

A certified rewrite `Rw t` keeps the CPC command lists of its steps. `emitProof`
turns it into one CPC proof of `(= t s)`, where `s` is the result:

* each step's command list is appended as is (its premises are offsets from the
  top of the proof stack, so they still point at its own facts);
* consecutive steps are joined by `trans`;
* a rewrite below an operator becomes `cong` (or `nary_cong`, for
  `:right-assoc-nil` operators), with `refl` for the children that do not change.

The assembled proof is then run through Logos's checker, from the empty state,
and must prove `(= t s)` (`checkProof`). So telos only prints proofs that Logos
accepts. `render` prints it in Eunoia syntax, as a refutation of
`(not (= t s))`, which Ethos and the `logos` executable can check.

None of this is trusted, nor needed for `rewrite_correct`.
-/

open Eo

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

/-- An argument of a proof step: a Logos term, or a node, kept as a node so
it can be printed with its shared subterms defined once
(`Telos/Core/Proof/Shared.lean`). -/
inductive PArg where
  | term (t : Term)
  | node (n : Node)
  /-- A CPC application with arguments that can share SMT subterms. -/
  | app (head : Term) (args : List PArg)

-- Preserve the derived default without calling Logos's Inhabited instance.
instance : Inhabited PArg := ⟨.term (.UOp .Int)⟩
example : (default : PArg) = .term default := rfl

partial def PArg.toEo : PArg → Term
  | .term t => t
  | .node n => n.toEo
  | .app head args => args.foldl (fun t a => .Apply t a.toEo) head

instance : Coe Term PArg := ⟨.term⟩

/-- A proof step, with premises given by position in the proof. -/
structure Step where
  rule : CRule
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

/-- Add a step; return its position. (By `modifyGet`, so that the arrays are
updated in place, not copied.) -/
def push (s : Step) : EmitM Nat := modifyGet fun st =>
  let i := st.steps.size
  let stack := match s.kind with
    | .pop =>
      -- drop the facts down to (and including) the last assumption
      match (st.stack.toList.reverse.findIdx? fun (j : Nat) => (st.steps[j]! : Step).kind == StepKind.assume) with
      | some k => st.stack.take (st.stack.size - 1 - k)
      | none => st.stack
    | _ => st.stack
  (i, { st with steps := st.steps.push s, stack := stack.push i })

def argList : CArgList → List PArg
  | .nil => []
  | .cons a as => .term a :: argList as

def indexList : CIndexList → List Int
  | .nil => []
  | .cons i is => i :: indexList is

/-- Append a command list that was checked from the empty state. Return the
position of its last fact. For an equality used in reverse, cancel a final
`symm` if present, otherwise append one. -/
def emitCmds (cs : CCmdList) (reverse : Bool := false) : EmitM Nat := do
  -- Only sizes are read from the state, so that the arrays stay unshared and
  -- are updated in place by `push`.
  let baseStack ← modifyGet fun st => (st.stack.size, st)
  -- a premise `i` is the `i`-th fact from the top of the stack
  let resolve (prems : CIndexList) : EmitM (List Nat) := do
    let stack := (← get).stack
    (indexList prems).mapM fun (i : Int) => do
      if i < 0 || i ≥ ((stack.size - baseStack : Nat) : Int) then throw s!"premise {i} out of range"
      return stack[stack.size - 1 - i.toNat]!
  -- the position of the last step pushed
  let rec go (last : Option Nat) : CCmdList → EmitM Nat
    | .nil => do
      let some p := last | throw "empty certificate"
      if reverse then push ⟨.symm, [], [p], .step⟩ else return p
    | .cons (.step r args prems) rest => do
      let prems ← resolve prems
      if reverse then
        if let (.symm, .nil, [p], .nil) := (r, args, prems, rest) then return p
      let p ← push ⟨r, argList args, prems, .step⟩
      go (some p) rest
    | .cons (.assume_push F) rest => do
      let p ← push ⟨.refl, [F], [], .assume⟩
      go (some p) rest
    | .cons (.step_pop r args prems) rest => do
      let prems ← resolve prems
      let p ← push ⟨r, argList args, prems, .pop⟩
      go (some p) rest
    | .cons _ _ => throw "only `step`, `assume-push` and `step-pop` commands are supported in certificates"
  go none cs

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
  match op.eoShape with
  | .rightAssocNil .. => push ⟨.nary_cong, [.node n], eqs, .step⟩
  | .typedList _ => push ⟨.pairwise_cong, [.node n], eqs, .step⟩
  | _ => push ⟨.cong, [.node n], eqs, .step⟩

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
    let z ← push ⟨.resolution, [.term (.Boolean true), .node (LenUnify.positive piece)], [slp, npos], .step⟩
    zf := zf.push (← push ⟨.and_elim, [.term (.Numeral 1)], [z], .step⟩)
  let yy ← lenEmptyComponents c zf masked
  let main ← orient (← push ⟨.trans, [], [xy, yy], .step⟩)
  let conj ← push ⟨.and_intro, [], main :: zf.toList, .step⟩
  let impl₁ ← push ⟨.scope, [], [conj], .pop⟩
  let h ← push ⟨.refl, [.node m], [], .assume⟩
  let mf ← orient (← push ⟨.and_elim, [.term (.Numeral 0)], [h], .step⟩)
  let mut zf₂ := #[]
  for j in [0:c.zeros.size] do
    zf₂ := zf₂.push (← push ⟨.and_elim, [.term (.Numeral (j + 1))], [h], .step⟩)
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
  | _, _, .step cs _ rest => do
    let p ← emitCmds cs
    return #[p] ++ (← emitChainWith X rest)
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
    -- A conjunction can still contain a large shared subterm after an
    -- early conflict. Preserve sharing through printing instead of reading
    -- an expanded CPC equality back into nodes.
    let p ← match proc with
      | .aci => push ⟨.aci_norm, [.node (Node.eqNode n k)], [], .step⟩
      | .absorb =>
        if Absorb.check n k then push ⟨.absorb, [.node (Node.eqNode n k)], [], .step⟩
        else do
          let f ← push ⟨.absorb, [.node (Node.eqNode k n)], [], .step⟩
          push ⟨.symm, [], [f], .step⟩
      | _ => emitCmds (proc.cmds n k)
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
      | .bvAddSolve w before x after r => emitCmds (BvAddSolve.cmds w before x after r)
      | .bvPermute | .bvPoly => push ⟨.bv_poly_norm, [.node (Node.eqNode n k)], [], .step⟩
      | .bvPolyEq w flip l r a b =>
        emitCmds (BvAddSolve.polyEqCmds w (if flip then -1 else 1) l r a b)
      | .bvScaleSolve s w x r => emitCmds (BvScaleSolve.cmds s w x r)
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
    let p ← push ⟨r.rule, insertAt (r.tyArgs.map fun (i, t) => (i, .term t)) (args.map .node), facts.toList, .step⟩
    return #[p] ++ (← emitChainWith X rest)
  | _, _, .containsConcat c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let ty := c.piece.smtTypeF
    let args := [.term (LenConcat.tail c.before ty), .node c.piece, .node c.other,
      .term (LenConcat.tail c.after ty)]
    let rule := if c.contra then CRule.str_contains_concat_find_contra else .str_contains_concat_find
    let f ← push ⟨rule, args, [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .containsSplitChar c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let tail := LenConcat.tail c.rest c.second.smtTypeF
    let f ← push ⟨.str_contains_split_char, [.node c.first, .node c.second, .term tail, .node c.needle],
      [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .substrConcatTail c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let tail := LenConcat.tail c.rest c.second.smtTypeF
    let f ← push ⟨.str_substr_concat2, [.node c.first, .node c.second, .term tail, .node c.start, .node c.count],
      [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .seqEmpty c _ ps rest => do
    let facts ← match hp : c.premise with
      | none => pure []
      | some p => do pure [← closeChain p.1 (← emitChainWith X (ps p hp))]
    let args := c.args.map PArg.node ++ [.term (TypeNode.eoOfSmt c.s.smtTypeF)]
    let f ← push ⟨c.template.rule, args, facts, .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .numericList c _ ps rest => do
    let mut facts := #[]
    for h : i in [0:c.premises.length] do
      let ch ← emitChainWith X (ps i h.upper)
      facts := facts.push (← closeChain c.premises[i].1 ch)
    let tail := fun op ty (xs : List Node) =>
      PArg.term (eoRightAssocNil op (typedNilOfType op ty) (xs.map Node.toEo))
    let (rule, args) : CRule × List PArg := match c with
      | .modOverMod mul d xs a ys =>
        let list := tail (if mul then .mult else .plus) .Int
        (if mul then .arith_mod_over_mod_mult else .arith_mod_over_mod,
          [.node d, list xs, .node a, list ys])
      | .ultAddOne x xs ys w =>
        let list := tail .bvadd (.BitVec w)
        (.bv_ult_add_one, [.node x, list xs, list ys, .node (NumericList.one w), .node (.const (.integer w))])
    let f ← push ⟨rule, args, facts.toList, .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .strConcat c _ ps rest => do
    let mut facts := #[]
    for h : i in [0:c.premises.length] do
      let ch ← emitChainWith X (ps i h.upper)
      facts := facts.push (← closeChain c.premises[i].1 ch)
    let tail := fun xs => PArg.term (LenConcat.tail xs (.Seq .Char))
    let (rule, args) : CRule × List PArg := match c with
      | .unify rev s a xs b ys =>
        (if rev then .str_concat_unify_rev else .str_concat_unify,
          [.node s, .node a, .term (LenConcat.tail xs s.smtTypeF), .node b, .term (LenConcat.tail ys s.smtTypeF)])
      | .unifyBase rev s a xs _ =>
        (if rev then .str_concat_unify_base_rev else .str_concat_unify_base,
          [.node s, .node a, .term (LenConcat.tail xs s.smtTypeF), .term (TypeNode.eoOfSmt s.smtTypeF)])
      | .clash rev a xs b ys =>
        (if rev then .str_concat_clash_rev else .str_concat_clash,
          [.node a, .term (LenConcat.tail xs a.smtTypeF), .node b, .term (LenConcat.tail ys a.smtTypeF)])
      | .clash2 rev a b ys =>
        (if rev then .str_concat_clash2_rev else .str_concat_clash2,
          [.node a, .node b, .term (LenConcat.tail ys a.smtTypeF)])
      | .convertCase lower a b xs =>
        (if lower then .str_to_lower_concat else .str_to_upper_concat, [.node a, .node b, tail xs])
      | .nthFirst x b xs => (.seq_nth_concat_unit, [.node x, .term (LenConcat.tail (b :: xs) b.smtTypeF)])
      | .nthAfter a xs x ys i => (.seq_nth_concat_unit_gen,
          [.node a, .term (LenConcat.tail xs a.smtTypeF), .node x, .term (LenConcat.tail ys a.smtTypeF), .node i])
      | .updateFirst a xs i r => (.str_update_concat_fit0,
          [.node a, .term (LenConcat.tail xs a.smtTypeF), .node i, .node r])
      | .replacePrefixConcat a xs ys r => (.str_replace_prefix_concat,
          [.node a, .term (LenConcat.tail xs a.smtTypeF), .term (LenConcat.tail ys a.smtTypeF), .node r])
      | .toInt xs s ys => (.str_to_int_concat_neg_one, [tail xs, .node s, tail ys])
      | .base true a b xs => (.str_leq_concat_base_1, [.node a, tail xs, .node b])
      | .base false a b ys => (.str_leq_concat_base_2, [.node a, .node b, tail ys])
      | .compare v pre a b xs ys =>
        (if v then .str_leq_concat_true else .str_leq_concat_false,
          [tail pre, .node a, .node b, tail xs, tail ys])
      | .split a b xs s => (.str_contains_cnst_split_leq_one,
          [.node a, .node b, .term (LenConcat.tail xs a.smtTypeF), .node s])
      | .strip a b xs s => (.str_indexof_strip_char_pre,
          [.node a, .node b, .term (LenConcat.tail xs a.smtTypeF), .node s])
      | .indexFirst a xs s i => (.str_indexof_contains_pre,
          [.node a, .term (LenConcat.tail xs a.smtTypeF), .node s, .node i])
      | .indexTooLong rev hay equal extra xs i =>
          (if rev then .str_indexof_len_oob2 else .str_indexof_len_oob,
           [.node hay, .node equal, .node extra, .term (LenConcat.tail xs hay.smtTypeF), .node i])
      | .replaceFirst a xs s r pre post => (.str_replace_find_first_concat,
          [.node a, .term (LenConcat.tail xs a.smtTypeF), .node s, .node r, .node pre, .node post])
      | .replacePrefix a b xs r => (.str_replace_prefix,
          [.node a, .node b, .term (LenConcat.tail xs a.smtTypeF), .node r])
      | .indexFind xs s b ys => (.str_indexof_contains_concat_pre,
          [.term (LenConcat.tail xs s.smtTypeF), .node s, .term (LenConcat.tail ys s.smtTypeF), .node b])
      | .replaceFind xs s ys r => (.str_replace_find_pre,
          [.node s, .node r, .term (LenConcat.tail xs s.smtTypeF), .term (LenConcat.tail ys s.smtTypeF)])
      | .replaceOne xs a ys s r => (.str_replace_one_pre,
          [.node a, .node s, .node r, .term (LenConcat.tail xs a.smtTypeF), .term (LenConcat.tail ys a.smtTypeF)])
      | .stripInt true i b xs s => (.str_contains_strip_from_int_pre, [.node i, .node b, tail xs, .node s])
      | .stripInt false i b xs s => (.str_contains_strip_from_int_post, [tail xs, .node b, .node i, .node s])
    let f ← push ⟨rule, args, facts.toList, .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .substrInclude c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let ty := c.first.smtTypeF
    let f ← match c.rule with
      | .within i => push ⟨.str_substr_len_include,
          [.node c.first, .term (LenConcat.tail (c.second :: c.rest) ty), .node i, .node c.count], [fact], .step⟩
      | .takePrefix => push ⟨.str_substr_len_include_pre,
          [.node c.first, .node c.second, .term (LenConcat.tail c.rest ty), .node c.count], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .reInterConflict c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let part := fun (xs : List Node) => PArg.term (eoRightAssocNil .re_inter (.UOp .re_all) (xs.map Node.toEo))
    let f ← push ⟨.re_inter_const_const_conflict,
      [part c.before, .node c.s, part c.middle, .node c.t, part c.after], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .reConcatNullable c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let rule := if c.allFirst then CRule.re_concat_star_nullable1 else .re_concat_star_nullable2
    let eps := Term.Apply (.UOp .str_to_re) (.String [])
    let pre := eoRightAssocNil .re_concat eps (c.before.map Node.toEo)
    let post := eoRightAssocNil .re_concat eps (c.after.map Node.toEo)
    let f ← push ⟨rule, [.term pre, .node c.regex, .term post], [fact], .step⟩
    return #[f] ++ (← emitChainWith X rest)
  | _, _, .reConstElim c _ p rest => do
    let fact ← closeChain c.premise (← emitChainWith X p)
    let tail := eoRightAssocNil (if c.inter then .re_inter else .re_union)
      (.UOp (if c.inter then .re_all else .re_none)) (c.rest.map Node.toEo)
    let rule := match c.rule with
      | .remove i => if i then CRule.re_inter_const_elim else .re_union_const_elim
      | .whole member => if member then .re_inter_cstring else .re_inter_cstring_neg
    let f ← push ⟨rule, [.node c.regex, .term tail, .node c.str], [fact], .step⟩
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
    let a ← push ⟨.and_elim, [.term (Term.Numeral j)], [t], .step⟩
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

/-- The checker commands of the steps, with premises relative to the top of the
stack of facts, as the checker reads them. -/
def toCmds (steps : Array Step) : List CCmd := Id.run do
  -- `slot[j]` is the stack position of step `j`'s fact
  let mut slot : Array Nat := #[]
  let mut height : Nat := 0
  let mut cmds : Array CCmd := #[]
  -- the steps of the assumptions not closed yet, innermost last
  let mut open_ : Array Nat := #[]
  for s in steps do
    let rel := fun (p : Nat) => Int.ofNat (height - 1 - slot[p]!)
    let prems := s.premises.foldr (fun p acc => .cons (rel p) acc) .nil
    match s.kind with
    | .step =>
      cmds := cmds.push (.step s.rule (toArgList (s.args.map PArg.toEo)) prems)
      slot := slot.push height
      height := height + 1
    | .assume =>
      cmds := cmds.push (.assume_push ((s.args.headD (.term .Stuck)).toEo))
      open_ := open_.push slot.size
      slot := slot.push height
      height := height + 1
    | .pop =>
      cmds := cmds.push (.step_pop s.rule (toArgList (s.args.map PArg.toEo)) prems)
      -- the conclusion replaces the last open assumption and the facts above it
      let k := open_.back?.getD 0
      open_ := open_.pop
      let h := slot[k]!
      slot := slot.push h
      height := h + 1
  return cmds.toList

/-- The checker commands of the CPC proof of `(= t s)` for a certified rewrite
of `t` to `s`. Its last fact is `(= t s)`. -/
def cmdsOf {t : Node} (r : Rw t) (X : Ext := .none) : Option (List CCmd) :=
  match emitProof r X with
  | .ok steps => some (toCmds steps)
  | .error _ => none

/-- Run the steps through Logos's checker from the empty state. Return the fact
each step proves; fail unless the last one is `goal`. -/
def checkProof (steps : Array Step) (goal : Term) : Except String (Array Term) := do
  let cmdList := toCmds steps
  let cmds := cmdList.foldr .cons .nil
  if !decide (CmdListTranslationOk cmds) then
    throw "the proof does not meet Logos's translation side conditions"
  let mut S := FastCheck.St.empty
  let mut cache : FastCheck.Cache := {}
  let mut facts := #[]
  for (c, i) in cmdList.zipIdx do
    let (st, cache') := Profile.time "proof: replay" (fun _ => lastRuleName (.cons c .nil)) fun _ =>
      (FastCheck.invoke S.state S.facts S.mirror c).run cache
    S := st.1
    cache := cache'
    if let .Stuck := S.state then
      throw s!"step {i} ({ruleName ((steps[i]?.map (·.rule)).getD .refl)}) is rejected by the checker"
    facts := facts.push (FastCheck.lookup S.facts 0)
  let some fact := facts.back? | throw "the proof does not prove the rewrite"
  if !@decide _ (Node.decTermEq fact goal) then throw "the proof does not prove the rewrite"
  return facts

/-- A checked CPC proof of `(= t s)`. -/
structure CheckedProof where
  steps : Array Step
  facts : Array Term

/-- The CPC proof of a certified rewrite, checked by Logos. -/
def proofOf {t : Node} (r : Rw t) (X : Ext := .none) : Except String CheckedProof := do
  let steps ← emitProof r X
  let facts ← checkProof steps (eqFormula t r.1)
  return ⟨steps, facts⟩

/-- Print the proof as Eunoia commands: the given declarations, the assumption
`(not (= t s))`, the steps, and `false` by `contra`. -/
def CheckedProof.render (p : CheckedProof) (N : Eunoia.Names) (decls : List String)
    (t s : Node) : String :=
  let (N, decls) := DatatypePrelude.prepare N decls
    (fun _ => eqFormula t s :: p.steps.toList.flatMap (fun st => st.args.map PArg.toEo))
    (p.steps.any (fun st => match st.rule with | .quant_dt_split => true | _ => false))
  let pr := Eunoia.print N
  let name (i : Nat) := s!"@p{i}"
  let lines := p.steps.toList.zipIdx.map fun (st, i) =>
    let prems := if st.premises.isEmpty then ""
      else s!" :premises ({" ".intercalate (st.premises.map name)})"
    let args := if st.args.isEmpty then "" else s!" :args ({" ".intercalate (st.args.map (pr ∘ PArg.toEo))})"
    match st.kind with
    | .assume => s!"(assume-push {name i} {pr (st.args.headD (.term .Stuck)).toEo})"
    | .pop => s!"(step-pop {name i} {pr (p.facts[i]?.getD .Stuck)} :rule {ruleName st.rule}{prems}{args})"
    | .step => s!"(step {name i} {pr (p.facts[i]?.getD .Stuck)} :rule {ruleName st.rule}{prems}{args})"
  let goal := pr (eqFormula t s)
  let last := name (p.steps.size - 1)
  "\n".intercalate (decls ++ [s!"(assume @goal (not {goal}))"] ++ lines ++
    [s!"(step @false false :rule contra :premises ({last} @goal))"]) ++ "\n"

end Telos.Proof
