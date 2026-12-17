import Telos.Rewriter.Rules.Pattern
import Telos.Core.Proof.Emit
import Telos.Core.Native.Eval

/-!
# Matching rule patterns

`RuleSpec.firstMatch` tries, in turn, each way the left-hand side of a rule matches a node,
and `RuleSpec.apply` turns a match into a certified rewrite. It first tries a
node certificate, then CPC replay (`applyCmds`) for the remaining cases.
This file is untrusted (see `Pattern.lean`).
-/

open Eo

namespace Telos

namespace Rw

/-- Continue a rewrite with a step on its result. If the step does not apply,
stop where we are. -/
def next {n : Node} (r : Rw n) (f : (m : Node) → Option (Rw m)) : Rw n :=
  match f r.1 with
  | some ⟨k, h⟩ => ⟨k, r.2.trans h⟩
  | none => r

/-- Like `next`, but fail if the step does not apply. -/
def next? {n : Node} (r : Rw n) (f : (m : Node) → Option (Rw m)) : Option (Rw n) :=
  (f r.1).map fun ⟨k, h⟩ => ⟨k, r.2.trans h⟩

/-- Rewrite child `i` of `n` by `f`, when `n` is an application whose operator is
congruent in its children, and all its children are well typed. -/
def congrArg (n : Node) (i : Nat) (f : (c : Node) → Option (Rw c)) : Option (Rw n) :=
  match n with
  | .app op cs =>
    if hi : i < cs.size then
      if hop : op.eoShape.isChildCongruent = true then
        if hwt : op.childrenTypedOfParent = true ∨ Profile.time "types"
            (fun _ => "congrArg: children well typed") (fun _ => decide (∀ c ∈ cs.toList, c.WellTyped)) = true then
          (f cs[i]).map fun ⟨c', hc⟩ =>
            ⟨.app op (cs.set i c'), .congrArg i c' hi hop (hwt.imp (fun h => h) of_decide_eq_true) hc (.refl _)⟩
        else none
      else none
    else none
  | _ => none

end Rw

/-- Split the length of a concatenation by a static step. -/
def lenConcatStatic (n : Node) : Option (Rw n) :=
  match n with
  | .app (.kind .STRING_LENGTH) ⟨[.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩]⟩ =>
    if h : Profile.time "static: side conditions" (fun _ => "str-len-concat-rec")
        (fun _ => LenConcat.check a b cs) = true then
      some ⟨LenConcat.rhs a b cs, .static (.lenConcat a b cs) ⟨rfl, rfl, h⟩ (.refl _)⟩
    else none
  | _ => none

/-- What a pattern variable is bound to. -/
inductive Binding where
  | node (n : Node)
  /-- A run of children of an n-ary application of kind `k`. `seed` is the first
  child of that application, from which a typed nil (`+`, `*`) is computed when
  the run is empty. -/
  | list (k : Kind) (elems : List Node) (seed : Option Node := none)
  deriving BEq, Inhabited

/-- A partial assignment of pattern variables. -/
abbrev Subst := Array (Option Binding)

/-- Whether two bindings are the same run of children or node. The seed of a
list only gives the type of its nil, so it is not compared: the first binding
is kept, and a nil of the wrong type would be rejected by the checker. -/
def Binding.same : Binding → Binding → Bool
  | .list k es _, .list k' es' _ => k == k' && es == es'
  | b, b' => b == b'

/-- Bind variable `i` to `b`, or check that it is already bound to `b`. -/
def Subst.bind (σ : Subst) (i : Nat) (b : Binding) : List Subst :=
  match σ[i]? with
  | some none => [σ.set! i (some b)]
  | some (some b') => if b'.same b then [σ] else []
  | none => []

/-- Each pattern matches one child: none is a list variable. -/
def fixedArity (ps : List Pat) : Bool := ps.all fun p => !(p matches .listVar _)

mutual

/-- All extensions of `σ` under which `p` matches `n`. -/
partial def matchPat (σ : Subst) : Pat → Node → List Subst
  | .var i, n => σ.bind i (.node n)
  | .listVar _, _ => []
  | .const c, n => if n == .const c then [σ] else []
  | .app k ps, .app (.kind k') cs => if k == k' then matchList k cs[0]? σ ps cs.toList else []
  | .app _ _, _ => []
  | .indexed k ips ps, .app (.indexed k' is) cs =>
    if k == k' then
      (matchList k none σ ips (is.toList.map fun i => .const (.integer i))).flatMap fun σ' =>
        matchList k cs[0]? σ' ps cs.toList
    else []
  | .indexed .., _ => []
  | .bvLit vp wp, .const (.bitVector w v) =>
    (matchPat σ wp (.const (.integer w))).flatMap fun σ' => matchPat σ' vp (.const (.integer v))
  | .bvLit .., _ => []
  | .elim .., _ => []

/-- All extensions of `σ` under which the patterns `ps` match the children `cs`
of an application of kind `k`. A list variable takes any run of children. -/
partial def matchList (k : Kind) (seed : Option Node) (σ : Subst) :
    List Pat → List Node → List Subst
  | [], [] => [σ]
  | .listVar i :: ps, cs =>
      if fixedArity ps then
        -- (the other patterns take one child each: one run is possible)
        if ps.length ≤ cs.length then
          let j := cs.length - ps.length
          (σ.bind i (.list k (cs.take j) seed)).flatMap fun σ' => matchList k seed σ' ps (cs.drop j)
        else []
      else
      (List.range (cs.length + 1)).flatMap fun j =>
        (σ.bind i (.list k (cs.take j) seed)).flatMap fun σ' => matchList k seed σ' ps (cs.drop j)
  | p :: ps, c :: cs => (matchPat σ p c).flatMap fun σ' => matchList k seed σ' ps cs
  | _ :: _, [] | [], _ :: _ => []

end

mutual

/-- The first extension of `σ` under which `p` matches `n` and `f` succeeds:
`(matchPat σ p n).findSome? f`, in the same order, without building the
matches after it. (A list variable over the `n` children of an application has
up to `n + 1` runs, so building them all is quadratic, and a rule with two is
cubic.) -/
partial def matchPatFirst (σ : Subst) (p : Pat) (n : Node) (f : Subst → Option α) : Option α :=
  match p, n with
  | .var i, n => (σ.bind i (.node n)).findSome? f
  | .listVar _, _ => none
  | .const c, n => if n == .const c then f σ else none
  | .app k ps, .app (.kind k') cs => if k == k' then matchListFirst k cs[0]? σ ps cs.toList f else none
  | .app _ _, _ => none
  | .indexed k ips ps, .app (.indexed k' is) cs =>
    if k == k' then
      matchListFirst k none σ ips (is.toList.map fun i => .const (.integer i)) fun σ' =>
        matchListFirst k cs[0]? σ' ps cs.toList f
    else none
  | .indexed .., _ => none
  | .bvLit vp wp, .const (.bitVector w v) =>
    matchPatFirst σ wp (.const (.integer w)) fun σ' => matchPatFirst σ' vp (.const (.integer v)) f
  | .bvLit .., _ => none
  | .elim .., _ => none

/-- `(matchList k seed σ ps cs).findSome? f`, in the same order. -/
partial def matchListFirst (k : Kind) (seed : Option Node) (σ : Subst) (ps : List Pat)
    (cs : List Node) (f : Subst → Option α) : Option α :=
  match ps, cs with
  | [], [] => f σ
  | .listVar i :: ps, cs =>
    let tryRun (j : Nat) : Option α :=
      (σ.bind i (.list k (cs.take j) seed)).findSome? fun σ' =>
        matchListFirst k seed σ' ps (cs.drop j) f
    if fixedArity ps then
      if ps.length ≤ cs.length then tryRun (cs.length - ps.length) else none
    else (List.range (cs.length + 1)).findSome? tryRun
  | p :: ps, c :: cs => matchPatFirst σ p c fun σ' => matchListFirst k seed σ' ps cs f
  | _ :: _, [] | [], _ :: _ => none

end

/-- The Logos term a binding stands for. A run of children of an n-ary operator
is the `:list` term Eunoia binds: the right-nested tail ending in the nil. -/
def Binding.toEo : Binding → Option Term
  | .node n => some n.toEo
  | .list k elems seed =>
    match k.eoShape with
    | .rightAssocNil op nil =>
      let xs := elems.map Node.toEo
      let first := xs.head? <|> (seed.map Node.toEo)
      some (eoRightAssocNil op (nil.eval op (first.getD Term.Stuck)) xs)
    | _ => none

private def Binding.toEoFast : Binding → Option Term
  | .node n => some n.toEo
  | .list k elems seed =>
    match k.eoShape with
    | .rightAssocNil op nil =>
      let endTerm := match nil with
        | .const t => t
        | .typed =>
          let ty := ((elems.head? <|> seed).map Node.smtTypeF).getD .None
          typedNilOfType op ty
      some (eoRightAssocNil op endTerm (elems.map Node.toEo))
    | _ => none

/-- The first node already carries its type, so constructing the nil for a
list binding does not require retyping its CPC translation. -/
@[csimp] theorem Binding.toEo_csimp : @Binding.toEo = @Binding.toEoFast := by
  funext b
  cases b with
  | node => rfl
  | list k elems seed =>
    simp only [Binding.toEo, Binding.toEoFast]
    cases k.eoShape <;> try rfl
    case rightAssocNil op nil =>
      cases nil with
      | const => rfl
      | typed =>
        cases elems with
        | nil =>
          cases seed with
          | none => rfl
          | some n => simp [Nil.eval, typedNil, Node.smtTypeF_eq, ← Node.termTy_toEo, Node.termTy]
        | cons n ns => simp [Nil.eval, typedNil, Node.smtTypeF_eq, ← Node.termTy_toEo, Node.termTy]

mutual

/-- The node a pattern stands for under a complete assignment. With `sym`, a
bit-vector literal pattern `(@bv v w)` stands for `((_ int_to_bv w) v)`, as the
signature defines `@bv`; otherwise for the literal. -/
partial def Pat.instantiate (σ : Subst) (p : Pat) (sym : Bool := false) : Option Node :=
  match p with
  | .var i => match σ[i]? with
    | some (some (.node n)) => some n
    | _ => none
  | .listVar _ => none
  | .const c => some (.const c)
  | .app k ps => do return .app (.kind k) (← Pat.instantiateList σ ps sym).toArray
  | .indexed k ips ps => do
    let is ← ips.mapM fun p => do
      match ← p.instantiate σ sym with
      | .const (.integer i) => some i
      | _ => none
    return .app (.indexed k is.toArray) (← Pat.instantiateList σ ps sym).toArray
  | .bvLit vp wp => do
    match ← vp.instantiate σ sym, ← wp.instantiate σ sym with
    | .const (.integer v), .const (.integer w) =>
      if sym then some (.app (.indexed .INT_TO_BITVECTOR #[w]) #[.const (.integer v)])
      else some (.const (.bitVector w v))
    -- A value that is a term, as in premises like `(@bv (- (@bvsize x) 1) w)`:
    -- `((_ int_to_bv w) e)`, which `evaluate` reduces.
    | e, .const (.integer w) => some (.app (.indexed .INT_TO_BITVECTOR #[w]) #[e])
    | _, _ => none
  | .elim k ps => do
    match ← Pat.instantiateList σ ps sym with
    | [] => none
    | [c] => some c
    | cs => some (.app (.kind k) cs.toArray)

/-- The children a list of patterns stands for; list variables are spliced in. -/
partial def Pat.instantiateList (σ : Subst) (ps : List Pat) (sym : Bool := false) :
    Option (List Node) :=
  match ps with
  | [] => some []
  | .listVar i :: ps => do
    match σ[i]? with
    | some (some (.list _ elems _)) => return elems ++ (← Pat.instantiateList σ ps sym)
    | _ => none
  | p :: ps => do return (← p.instantiate σ sym) :: (← Pat.instantiateList σ ps sym)

end

/-- `p` with each `(@bvsize x)` in it written as the width of `x` under `σ`,
from its kept type: evaluating a premise then does not type its bit-vector
arguments again, which are DAGs. (Only a guess is made from it: the checker
checks the premise.) It follows the pattern, not the term: the premises have
`@bvsize` below arithmetic, comparisons and bit-vector operations. -/
partial def Pat.foldBvSize (σ : Subst) (p : Pat) : Pat :=
  match p with
  | .app .BITVECTOR_SIZE [q] =>
    match (q.instantiate σ (sym := true)).bind Node.fastTy with
    | some (.BitVec w) => .const (.integer w)
    | _ => p
  | .app k ps => .app k (ps.map (Pat.foldBvSize σ))
  | .elim k ps => .elim k (ps.map (Pat.foldBvSize σ))
  | .indexed k is ps => .indexed k (is.map (Pat.foldBvSize σ)) (ps.map (Pat.foldBvSize σ))
  | .bvLit v w => .bvLit (v.foldBvSize σ) (w.foldBvSize σ)
  | .var _ | .listVar _ | .const _ => p

/-- Apply a premise-free template to explicit arguments. -/
def byTemplate (tr : TRule) (args : List Node) (n : Node) : Option (Rw n) := do
  let m ← tr.rhs args
  if h : Profile.time "static: side conditions" (fun _ => ruleName tr.rule)
      (fun _ => decide (tr.Ok args n m)) = true then
    some ⟨m, .static (.template tr args false) (show tr.Ok args n m from of_decide_eq_true h) (.refl m)⟩
  else none

namespace RuleSpec

/-- The value of `t`, statically: its children's values, below the operator
(`Rw.congrArg`), then `StaticProc.evalConst` for the operator over them. -/
partial def evalStatic (t : Node) : Option (Rw t) :=
  if t.isConst then some (Rw.id t) else do
  let cs ← match t with
    | .app (.kind _) cs | .app (.indexed .INT_TO_BITVECTOR _) cs
    | .app (.indexed .BITVECTOR_EXTRACT _) cs | .app (.indexed .BITVECTOR_ZERO_EXTEND _) cs
    | .app (.indexed .BITVECTOR_SIGN_EXTEND _) cs => some cs
    | _ => none
  -- Choose a branch before evaluating it. The other branch need not
  -- evaluate at all, and the two constant branches already have a direct step.
  if t.getKind == .ITE then
    let #[c, x, y] := cs | none
    if !x.isConst || !y.isConst then
      let r ← if c.isConst then some (Rw.id t) else Rw.congrArg t 0 evalStatic
      let some (.const (.boolean b)) := (r.1.getChildren[0]? : Option Node) | none
      let s ← r.next? (byTemplate (if b then .iteTrueCond else .iteFalseCond) [x, y])
      return ← s.next? evalStatic
  -- The width depends only on the stored type. Its operand may be symbolic.
  let r ← if t.getKind == .BITVECTOR_SIZE then some (Rw.id t) else
    (List.range cs.size).foldlM (init := Rw.id t) fun r i =>
      r.next? fun m => match m.getChildren[i]? with
        | some c => if c.isConst then some (Rw.id m) else Rw.congrArg m i evalStatic
        | none => none
  let v ← EvalConst.value r.1
  if h : Profile.time "static: side conditions" (fun _ => "evaluate")
      (fun _ => decide (EvalConst.Ok r.1 v)) = true then
    some (r.trans ⟨v, .static .evalConst (show EvalConst.Ok r.1 v from of_decide_eq_true h) (.refl v)⟩)
  else none

end RuleSpec

/-- The value of the side `p` of a premise under `σ`, computed with the same
evaluator as the CPC step that proves the premise. -/
def Pat.eval (σ : Subst) (p : Pat) : Option Node :=
  Profile.time "strategy: premise evaluation" (fun _ => "") fun _ => do
    let n ← (p.foldBvSize σ).instantiate σ (sym := true)
    if let some r := RuleSpec.evalStatic n then return r.1
    match (NativeEval.run n.toEo).1 with
    | .Stuck => none
    | v => Node.ofEo [] v

/-- A certified rewrite of a predicate to a Boolean constant, for premises
that evaluation does not discharge. -/
abbrev PremiseProver := (p : Node) → Node → Option (Rw p)

/-- The prover's certified rewrite of `p` to `v`. -/
def PremiseProver.cert (f : PremiseProver) (p v : Node) : Option (Certified p v) :=
  (f p v).bind fun r => if h : r.1 = v then some (h ▸ r.2) else none

/-- From a proof that `(= a b)` rewrites to true, certify `a` to `b`.
Keep the proof on nodes until export, including when used as a premise. -/
def PremiseProver.certEq (f : PremiseProver) (a b : Node) : Option (Certified a b) := do
  let c ← f.cert (Node.eqNode a b) Node.mkTrue
  if h : (Node.eqNode a b).WellTyped then
    some (.ofEq (.symm h c (.refl _)) (.refl _))
  else none

/-- The prover's proof of `(= p v)`, as CPC commands. -/
def PremiseProver.cmds (f : PremiseProver) (p v : Node) : Option (List CCmd) :=
  (f.cert p v).bind fun c => Proof.cmdsOf ⟨v, c⟩

/-- The Boolean constant of a premise `(= p true)` or `(= p false)`. -/
def Premise.boolValue? (p : Premise) : Option Node :=
  if p.other.isSome || p.symm then none else
  match p.value with
  | .const (.boolean b) => some (.const (.boolean b))
  | _ => none

/-- The length of a sequence of units (or of none), which `evaluate` does not
reduce. -/
def unitsLength? : Node → Option Nat
  | .app (.kind .STRING_LENGTH) #[.const (.emptySeq _)] => some 0
  | .app (.kind .STRING_LENGTH) #[.app (.kind .SEQ_UNIT) _] => some 1
  | .app (.kind .STRING_LENGTH) #[.app (.kind .STRING_CONCAT) cs] =>
    if cs.all fun c => c.getKind == .SEQ_UNIT then some cs.size else none
  | _ => none

/-- How a premise is proven, found when matching: by CPC commands that prove
its formula, or by the prover's certified rewrite of `e` to `v` (the premise
`(= e v)`). -/
inductive PremProof where
  | cmds (cs : List CCmd)
  | cert (e v : Node) (c : Certified e v)

/-- The commands of a premise's proof. -/
def PremProof.toCmds : PremProof → Option (List CCmd)
  | .cmds cs => some cs
  | .cert _ v c => Proof.cmdsOf ⟨v, c⟩

/-- The proof of a premise that evaluation does not discharge: the length of
units (`seq-eval-op`), else the prover's, when evaluation does not give `true`. -/
def proverProof (prove : Option PremiseProver) (σ : Subst) (p : Premise) (a : Node) :
    Option PremProof :=
  let unit : Option PremProof := do
    if p.symm || p.other.isSome then none
    let .const (.integer 1) := p.value | none
    let .app (.kind .STRING_LENGTH) #[.app (.kind .SEQ_UNIT) #[x]] := a | none
    let v := ContainsSplitChar.one
    if h : TRule.seqLenUnit.Ok [x] a v then
      some (.cert a v (.static (.template .seqLenUnit [x] false) h (.refl _)))
    else none
  let units : Option (List CCmd) := do
    let l ← unitsLength? a
    if p.symm || p.other.isSome then none
    let .const (.integer k) := p.value | none
    if k != l then none
    return [CCmd.step .seq_eval_op (.cons (eqFormula a (.const (.integer l))) .nil) .nil]
  if let some pf := unit then some pf else
  if let some cs := units then some (.cmds cs) else
  match prove with
  | none => none
  | some f =>
    match p.boolValue? with
    | some v => if p.expr.eval σ == some v then none else (f.cert a v).map (.cert a v)
    | none => match p.other with
      | some o => do
        let b ← o.instantiate σ (sym := true)
        let va := p.expr.eval σ
        if va.isSome && va == o.eval σ then none
        else return .cert a b (← f.certEq a b)
      | none => none

/-- A match of a rule: the assignment, and the proofs of the premises the
prover proved, by their position in the rule. -/
abbrev PMatch := Subst × List (Nat × PremProof)

/-- Extend `σ` by one premise: the value of its left-hand side must match its
right-hand side, or it is proven by `prove` (with its proof). -/
def bindPremise (prove : Option PremiseProver) (σ : Subst) (p : Premise) :
    List (Subst × Option PremProof) :=
  let a? := p.expr.instantiate σ (sym := true)
  match a?.bind (proverProof prove σ p) with
  | some pf => [(σ, some pf)]
  | none =>
  match p.expr.eval σ with
  | some val =>
    match p.other with
    | some o =>
      match o.eval σ with
      | some val' => if val == val' then [(σ, none)] else []
      | none => []
    | none => (matchPat σ p.value val).map (·, none)
  | none => []

/-- Extend `σ` by the premises `ps` (with their positions in the rule), in
order, except that a premise whose left-hand side has variables that a later
premise binds is taken after it (as in `bv-ult-add-one`, whose
`(= c (@bv 1 w))` comes before `(= w (@bvsize x))`): the first premise whose
left-hand side is instantiated is taken first. -/
partial def bindPremises (prove : Option PremiseProver) (m : PMatch) (ps : List (Nat × Premise)) :
    List PMatch :=
  match ps with
  | [] => [m]
  | p₀ :: rest =>
    let next := fun (p : Nat × Premise) (rest : List (Nat × Premise)) =>
      (bindPremise prove m.1 p.2).flatMap fun (σ', pf) =>
        bindPremises prove (σ', match pf with | some pf => (p.1, pf) :: m.2 | none => m.2) rest
    match ps.findIdx? fun p => (p.2.expr.instantiate m.1 (sym := true)).isSome with
    | some i => next (ps[i]?.getD p₀) (ps.eraseIdx i)
    | none => next p₀ rest

/-- Whether a pattern has a bit-vector literal pattern `(@bv v w)`. -/
partial def Pat.hasBvLit : Pat → Bool
  | .bvLit .. => true
  | .app _ ps | .indexed _ _ ps => ps.any Pat.hasBvLit
  | _ => false

/-- Rewrite `n` to `target`, which is `n` with some bit-vector literals written
`((_ int_to_bv w) v)`: each by `evaluate` and `symm`, under congruence. -/
partial def toSymbolic (n target : Node) : Option (Rw n) :=
  if n == target then some (Rw.id n) else
  match target with
  | .app (.indexed .INT_TO_BITVECTOR _) #[_] =>
    if h : EvalConst.Ok target n then some ⟨target, .static .evalConstRev h (.refl _)⟩
    else none
  | .app op' ds =>
    let cs := n.getChildren
    if n.getOperator? == some op' && cs.size == ds.size then
      (List.range cs.size).foldlM (init := Rw.id n) fun r i =>
        r.next? fun m => Rw.congrArg m i fun c => toSymbolic c ds[i]!
    else none
  | _ => none

/-- Whether a node has an `int_to_bv` application. -/
def hasIntToBv (n : Node) : Bool := n.intToBv

/-- CPC leaves some bit-vector applications unevaluated. An enclosing
operator that needs their value cannot produce a literal either. Inspect
only required operands, sharing visits to repeated subterms. -/
private partial def blocksLiteralEval (n : Node) : Bool := (go n).run' {}
where
  go (n : Node) : StateM (Std.HashSet Node) Bool := do
    if n.isConst || (← get).contains n then return false
    modify (·.insert n)
    let cs := n.getChildren
    match n.getKind with
    | .BITVECTOR_ITE | .BITVECTOR_COMP | .BITVECTOR_ROTATE_LEFT | .BITVECTOR_ROTATE_RIGHT |
      .BITVECTOR_SDIV | .BITVECTOR_SREM | .BITVECTOR_SMOD => return true
    | .ITE => match cs[0]? with | some c => go c | none => return false
    -- Dividing by zero produces all ones regardless of the dividend.
    | .BITVECTOR_UDIV => match cs[1]? with | some c => go c | none => return false
    | .EQUAL | .NOT | .XOR | .AND | .OR | .BITVECTOR_NOT | .BITVECTOR_NEG |
      .BITVECTOR_EXTRACT | .BITVECTOR_CONCAT | .BITVECTOR_ZERO_EXTEND | .BITVECTOR_SIGN_EXTEND |
      .BITVECTOR_UREM | .BITVECTOR_ULT | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_AND |
      .BITVECTOR_OR | .BITVECTOR_XOR => cs.anyM go
    | _ => return false

/-- The `int_to_bv` applications of `n` evaluated to literals, under
congruence: each maximal variable-free subterm that has one and evaluates to a
constant, such as `(bvnot ((_ int_to_bv 4) 0))`. Logos writes the `(@bv v w)` of
a rule's right-hand side this way; cvc5's rules produce the constant. -/
partial def foldIntToBv (n : Node) : Rw n :=
  let cs := n.getChildren
  let evaluated := if n.vars.isEmpty then
      (RuleSpec.evalStatic n).orElse fun _ =>
        if blocksLiteralEval n then none else
        (applyCmds (.cons (.step .evaluate (.cons n.toEo .nil) .nil) .nil) n).filter (·.1.isConst)
    else none
  if let some r := evaluated then r
  else
    (List.range cs.size).foldl (init := Rw.id n) fun r i =>
      r.next fun m => Rw.congrArg m i fun c =>
        if hasIntToBv c then
          let rc := foldIntToBv c
          if rc.1 == c then none else some rc
        else none

/-- Whether every application of an n-ary kind in a pattern's instance has two or
more children, and so is a node telos builds. -/
partial def Pat.fullApps (σ : Subst) : Pat → Bool
  | .app k ps => ps.all (Pat.fullApps σ) &&
    (match k.eoShape with
      | .rightAssocNil .. => 2 ≤ ((Pat.instantiateList σ ps true).getD []).length
      | _ => true)
  | .indexed _ is ps => is.all (Pat.fullApps σ) && ps.all (Pat.fullApps σ)
  | .elim _ ps => ps.all (Pat.fullApps σ)
  | .bvLit v w => Pat.fullApps σ v && Pat.fullApps σ w
  | .var _ | .listVar _ | .const _ => true

namespace RuleSpec

/-- The first match of the rule's left-hand side against `n`, with its premises,
for which `f` succeeds. The premises of a match are bound (and proven) only once
the matches before it have failed: proving a premise may run the rewriter. -/
def firstMatch (r : RuleSpec) (n : Node) (prove : Option PremiseProver) (f : PMatch → Option α) :
    Option α :=
  Profile.time "strategy: RARE matching" (fun _ => r.name) fun _ =>
    matchPatFirst (Array.replicate r.numVars none) r.lhs n fun σ =>
      (Profile.time "strategy: RARE premises" (fun _ => r.name) fun _ =>
        bindPremises prove (σ, []) (List.range r.premises.length |>.zip r.premises)).findSome? f

/-- `[k-1, …, 1, 0]`: the positions of `k` premises proven by the last `k` steps,
the first premise being the oldest. -/
def premiseIndices (k : Nat) : CIndexList :=
  (List.range k).foldl (fun acc i => .cons (Int.ofNat i) acc) .nil

/-- The steps proving one premise: an `evaluate` step, then `symm` for a
premise written `(= value expr)`. -/
def premiseSteps (p : Premise) (a : Term) (b : Option Term) : List CCmd :=
  match b with
  | some b =>
    -- `(= a v)`, `(= b v)`, `(= v b)`, then `(= a b)`.
    [CCmd.step .evaluate (.cons a .nil) .nil, CCmd.step .evaluate (.cons b .nil) .nil,
      CCmd.step .symm .nil (.cons 0 .nil), CCmd.step .trans .nil (.cons 2 (.cons 0 .nil))]
  | none =>
    [CCmd.step .evaluate (.cons a .nil) .nil] ++
      (if p.symm then [CCmd.step .symm .nil (.cons 0 .nil)] else [])

/-- The translation of `n`, and `c` knowing its type. -/
private def seeded (c : Node.TermTyCache) (n : Node) : Term × Node.TermTyCache :=
  let t := n.toEoShared
  (t.1, c.seed n t.1 t.2)

/-- `Binding.toEo`, and `c` knowing the types of the nodes in it. -/
private def _root_.Telos.Binding.toEoSeeded (c : Node.TermTyCache) : Binding → Option (Term × Node.TermTyCache)
  | .node n => some (seeded c n)
  | .list k elems seed =>
    match k.eoShape with
    | .rightAssocNil op nil =>
      let (xs, c) := elems.foldl (fun (xs, c) e => let (t, c) := seeded c e; (xs.push t, c)) (#[], c)
      let endTerm := match nil with
        | .const t => t
        | .typed =>
          let ty := ((elems.head? <|> seed).map Node.smtTypeF).getD .None
          typedNilOfType op ty
      some (eoRightAssocNil op endTerm xs.toList, c)
    | _ => none

/-- The CPC command list for applying the rule under the assignment `σ`, and
a typing cache that knows the types of its arguments (their nodes keep them),
so that checking its side conditions does not type them again. -/
def cmds (r : RuleSpec) (m : PMatch) : Option (CCmdList × Node.TermTyCache) := do
  let σ := m.1
  let (vargs, c) ← r.args.foldlM (init := (#[], ({} : Node.TermTyCache))) fun (ts, c) i => do
    let (t, c) ← (← σ[i]?.join).toEoSeeded c
    return (ts.push t, c)
  let vargs := vargs.toList
  let targs ← r.typeArgs.mapM fun (p, i) => do
    return (p, (CheckType.inferType (← (← σ[i]?.join).toEo)).1)
  let args := targs.foldl (fun acc (p, t) => acc.take p ++ [t] ++ acc.drop p) vargs
  -- Premises are written as the rule writes them: `(@bv v w)` as `((_ int_to_bv w) v)`.
  let (prems, c) ← (List.range r.premises.length |>.zip r.premises).foldlM (init := ([], c))
    fun (acc, c) (i, p) => do
    let b : Option Term ← match p.other with
      | some o => (o.instantiate σ (sym := true)).map fun n => some n.toEo
      | none => some none
    let a ← p.expr.instantiate σ (sym := true)
    match m.2.lookup i with
    | some pf => return (acc ++ [← pf.toCmds], c)
    | none =>
      let (ta, c) := seeded c a
      return (acc ++ [premiseSteps p ta b], c)
  let steps := prems.flatten
  -- The position of the last step of each premise, and its offset from the rule.
  let ends := (prems.scanl (fun n s => n + s.length) 0).tail
  let indices := ends.foldr (fun e acc => .cons (Int.ofNat (steps.length - e)) acc) .nil
  let ruleStep := CCmd.step r.rule (toArgList args) indices
  return ((steps ++ [ruleStep]).foldr .cons .nil, c)

/-- `t` evaluates to `v`: statically (`evalStatic`), else by an `evaluate` step
run by Logos's checker. -/
def evalTo (t v : Node) : Option (Certified t v) :=
  if h : t = v then some (h ▸ .refl t) else
  if let some r := evalStatic t then
    if h : r.1 = v then some (h ▸ r.2) else none
  else (applyCmdsTo (.cons (.step .evaluate (.cons t.toEo .nil) .nil) .nil) t v).bind fun r =>
    if h : r.1 = v then some (h ▸ r.2) else none

/-- A premise `(= a b)` proven: certified rewrites of `a` and of `b` to a
common term. -/
structure PremCert where
  a : Node
  b : Node
  c : Node
  ca : Certified a c
  cb : Certified b c

/-- The certificate of the premise `p`, `(= a b)` as the rule writes it: the
prover's certified rewrite, or its commands run by Logos's checker, or else by
evaluation (statically where `evalTo` can). -/
def premCert (σ : Subst) (p : Premise) (pf : Option PremProof) (a b : Node) : Option PremCert := do
  match pf with
  | some (.cert e v c) =>
    if h : e = a ∧ v = b then return ⟨a, b, b, h.1 ▸ h.2 ▸ c, .refl b⟩ else none
  | some (.cmds steps) =>
    let r ← applyCmdsTo (steps.foldr .cons .nil) a b
    if h : r.1 = b then some ⟨a, b, b, h ▸ r.2, .refl b⟩ else none
  | none =>
    match p.other with
    | some _ =>
      let v ← p.expr.eval σ
      return ⟨a, b, v, ← evalTo a v, ← evalTo b v⟩
    | none =>
      -- `(= value expr)` for `symm`, `(= expr value)` otherwise
      if p.symm then return ⟨a, b, a, .refl a, ← evalTo b a⟩
      else return ⟨a, b, b, ← evalTo a b, .refl b⟩

/-- The step under the assignment `σ` by a rule with premises, from their
certificates (`Certified.prem`): the rule's step is not run. -/
private def premStep (r : RuleSpec) (mt : PMatch) (tr : TRule) (args : List Node) (n : Node) :
    Option (Rw n) := do
  let σ := mt.1
  let m ← tr.rhs args
  let sides ← tr.prems args
  if r.premises.length != sides.length then none
  let certs ← (List.range r.premises.length |>.zip (r.premises.zip sides)).mapM fun (i, p, (a, b)) =>
    premCert σ p (mt.2.lookup i) a b
  let ps := certs.map fun c => (c.a, c.b, c.c)
  have hlen : ps.length = certs.length := by simp [ps]
  if h : Profile.time "static: side conditions" (fun _ => r.name)
      (fun _ => decide (tr.PremOk args (ps.map fun p => (p.1, p.2.1)) n m)) = true then
    some ⟨m, .prem tr args ps (of_decide_eq_true h)
      (fun i hi => have hi' : i < certs.length := hlen ▸ hi
        cast (by simp [ps]) (certs[i]'hi').ca)
      (fun i hi => have hi' : i < certs.length := hlen ▸ hi
        cast (by simp [ps]) (certs[i]'hi').cb) (.refl m)⟩
  else none

/-- Instantiate a template, expanding literal arguments to `int_to_bv` on the
left before applying either a premise-free or a conditional rule. -/
def staticStep (r : RuleSpec) (n : Node) (mt : PMatch) : Option (Rw n) := do
  let tr ← TRule.ofRule r.rule
  let args ← r.args.mapM fun i => match (mt.1[i]? : Option (Option Binding)) with
    | some (some (Binding.node c)) => some c
    | _ => none
  let step := if r.premises.isEmpty then byTemplate tr args else r.premStep mt tr args
  if r.lhs.hasBvLit then
    let rw ← toSymbolic n (← tr.lhs args)
    rw.next? step
  else step n

private def matchedPremise (a b : Node) (mt : PMatch) : Option (Certified a b) :=
  match mt.2.lookup 0 with
  | some (.cert x y p) =>
    if hx : x = a then
      if hy : y = b then some (hx ▸ hy ▸ p) else none
    else none
  | some (.cmds _) => none
  | none => evalTo a b

private def boolListStep (complement : Option (Bool × Bool)) (n : Node) (mt : PMatch) : Option (Rw n) := do
  let get (i : Nat) : Option Binding := (mt.1[i]? : Option (Option Binding)).join
  let c ← match complement with
  | none => do
    let some (.node a) := get 0 | none
    let some (.node b) := get 1 | none
    let some (.list .AND cs _) := get 2 | none
    let some (.node d) := get 3 | none
    let some (.list .OR ds _) := get 4 | none
    pure (BoolList.distrib a b cs d ds)
  | some (conj, negFirst) => do
    let some (.list _ pre _) := get 0 | none
    let some (.node x) := get 1 | none
    let some (.list _ mid _) := get 2 | none
    let some (.list _ post _) := get 3 | none
    pure (BoolList.complement conj negFirst pre x mid post)
  let m := c.rhs
  if h : c.Ok n m then some ⟨m, .static (.boolList c) h (.refl m)⟩ else none

/-- Apply the containment rule to the list bindings selected by the RARE matcher. -/
private def containsConcatStep (contra : Bool) (n : Node) (mt : PMatch) : Option (Rw n) := do
  let get (i : Nat) : Option Binding := (mt.1[i]? : Option (Option Binding)).join
  let some (.list .STRING_CONCAT pre _) := get 0 | none
  let some (.node piece) := get 1 | none
  let some (.node other) := get 2 | none
  let some (.list .STRING_CONCAT post _) := get 3 | none
  let c : ContainsConcat := ⟨pre, piece, post, other, contra⟩
  if hn : c.lhs = n then
    if hc : c.check = true then
      let p ← matchedPremise c.premise c.rhs mt
      return ⟨c.rhs, hn ▸ .containsConcat c hc p (.refl _)⟩
  none

private def containsSplitCharStep (n : Node) (mt : PMatch) : Option (Rw n) := do
  let get (i : Nat) : Option Binding := (mt.1[i]? : Option (Option Binding)).join
  let some (.node a) := get 0 | none
  let some (.node b) := get 1 | none
  let some (.list .STRING_CONCAT cs _) := get 2 | none
  let some (.node w) := get 3 | none
  let c : ContainsSplitChar := ⟨a, b, cs, w⟩
  if hn : c.lhs = n then
    if hc : c.check = true then
      let p ← matchedPremise c.premise ContainsSplitChar.one mt
      return ⟨c.rhs, hn ▸ .containsSplitChar c hc p (.refl _)⟩
  none

private def substrConcatTailStep (n : Node) (mt : PMatch) : Option (Rw n) := do
  let get (i : Nat) : Option Binding := (mt.1[i]? : Option (Option Binding)).join
  let some (.node a) := get 0 | none
  let some (.node b) := get 1 | none
  let some (.list .STRING_CONCAT cs _) := get 2 | none
  let some (.node start) := get 3 | none
  let some (.node count) := get 4 | none
  let c : SubstrConcatTail := ⟨a, b, cs, start, count⟩
  if hn : c.lhs = n then
    if hc : c.check = true then
      let p ← matchedPremise c.premise Node.mkTrue mt
      return ⟨c.rhs, hn ▸ .substrConcatTail c hc p (.refl _)⟩
  none

/-- The rule's right-hand side under the assignment `σ`, as Logos's program writes
it (`(@bv v w)` as `((_ int_to_bv w) v)`). -/
def rhsNode (r : RuleSpec) (σ : Subst) : Option Node := do
  let p ← r.rhs
  if p.fullApps σ then p.instantiate σ (sym := true) else none

/-- `apply`, before folding `int_to_bv` applications. -/
def applyRaw (r : RuleSpec) (n : Node) (prove : Option PremiseProver := none) : Option (Rw n) :=
  r.firstMatch n prove fun mt =>
    let σ := mt.1
    match r.rule with
    | .bool_and_conf => boolListStep (some (true, false)) n mt
    | .bool_and_conf2 => boolListStep (some (true, true)) n mt
    | .bool_or_taut => boolListStep (some (false, false)) n mt
    | .bool_or_taut2 => boolListStep (some (false, true)) n mt
    | .bool_or_and_distrib => boolListStep none n mt
    | _ =>
      let checked := match r.rule with
        | .str_len_concat_rec => lenConcatStatic n
        | .str_contains_concat_find => containsConcatStep false n mt
        | .str_contains_concat_find_contra => containsConcatStep true n mt
        | .str_contains_split_char => containsSplitCharStep n mt
        | .str_substr_concat2 => substrConcatTailStep n mt
        | _ => r.staticStep n mt
      checked.orElse fun _ => r.cmds mt >>= fun (cs, types) =>
        if r.lhs.hasBvLit then
          -- The rule's left-hand side has `(@bv v w)`, which is `((_ int_to_bv w) v)`:
          -- write the matched literals that way first.
          r.lhs.instantiate σ (sym := true) >>= fun n' =>
            toSymbolic n n' >>= fun rw => rw.next? (applyCmds cs · (r.rhsNode σ) types)
        else applyCmds cs n (r.rhsNode σ) types

/-- Apply the rule to `n`: the first match whose command list Logos's checker
accepts. -/
def apply (r : RuleSpec) (n : Node) (prove : Option PremiseProver := none) : Option (Rw n) :=
  (r.applyRaw n prove).map fun rw => rw.next fun m => if hasIntToBv m then some (foldIntToBv m) else none

end RuleSpec

end Telos
