import Telos.Core.Node.CheckedTypeSound
import Telos.Rewriter.Theory.Common
import Telos.Rewriter.Rewriter

/-!
# The sets rewriter

A port of cvc5's `TheorySetsRewriter` (`src/theory/sets/theory_sets_rewriter.cpp`)
for the set operators of cvc5's safe mode that CPC has: `set.empty`,
`set.singleton`, `set.union`, `set.inter`, `set.minus`, `set.member`,
`set.subset`, `set.choose`, `set.is_empty`, `set.is_singleton` and
`set.insert`. Safe mode excludes `set.card`, the relations, `set.universe`,
`set.complement` and comprehensions; `set.map`, `set.filter`, `set.fold`,
`set.all` and `set.some` have no CPC counterpart.

Each step is a CPC rule:

* `set.insert` and `set.subset` are eliminated in pre-rewriting
  (`sets-insert-elim`, `sets-subset-elim`);
* `set.member` of the empty set is `false` (`sets-member-emp`), of a singleton an
  equality (`sets-member-singleton`), and of a union, intersection or difference
  a disjunction or conjunction of memberships (`sets-union-member`, …);
* `set.minus`, `set.inter` and `set.union` with an empty side
  (`sets-minus-emp1`, …), of a set with itself (`sets-minus-self`), and of two
  constant sets (`sets-eval-op`, with the result computed here); the arguments
  of `set.inter` and `set.union` are ordered (`sets-inter-comm`,
  `sets-union-comm`);
* `set.choose` of a singleton (`sets-choose-singleton`); `set.is_empty` is an
  equality with the empty set (`sets-is-empty-elim`), and `set.is_singleton` of
  the empty set or of a singleton is `false` or `true`, and otherwise an
  equality (`sets-is-singleton-elim`,
  then `sets-eq-singleton-emp`, or `sets-choose-singleton` and `eq-refl`);
* equalities of sets: `true` for equal sides (`eq-refl`), `false` for distinct
  constants (a membership witness, printed as `distinct_values` and
  `false_intro`), and otherwise oriented by the
  term order (`eq-symm`).

The rules whose premise is `(= x (as set.empty (Set T)))` are applied when `x`
is the empty set, with the premise proven by `refl`.

A set constant is cvc5's: `(set.union (set.singleton c₁) (… (set.singleton cₙ)))`
with constant elements `c₁ > … > cₙ` (`NormalForm::checkNormalConstant`), or a
singleton of a constant, or the empty set.

Deviations from cvc5:

* The membership of a constant in a constant set is computed by the general
  membership rewrites, then evaluating the element equalities, where cvc5
  decides it at once (`checkConstantMembership`). The result is the same.
* `set.is_empty` of a constant goes through its equality with the empty set,
  where cvc5 returns the constant at once; the result is the same.
* cvc5 orders set elements and arguments by node id; telos by its term order
  (`Node.lt`).
-/

namespace Telos

namespace SetsRewriter

open Node

/-- The element type of the empty set `n`, if it is one. -/
def emptyElem? : Node → Option TypeNode
  | .const (.emptySet T) => some T
  | _ => none

def isEmptySet (n : Node) : Bool := (emptyElem? n).isSome

/-- The element type of a set term, from its type. -/
def elemType? (n : Node) : Option TypeNode :=
  match n.typeHint with
  | some (.set T) => some T
  | _ => none

mutual

/-- cvc5's `isConst`: constants, and set constants in normal form. -/
partial def isConstNode (n : Node) : Bool :=
  match n with
  | .const _ => true
  | .app (.kind .SET_SINGLETON) #[c] => isConstNode c
  | .app (.kind .SET_UNION) #[_, _] => (normalElems n).isSome
  | _ => false

/-- The elements `c₁ > … > cₙ` of a set constant
`(set.union (set.singleton c₁) (… (set.singleton cₙ)))` (`n ≥ 2`), in that
order (`NormalForm::checkNormalConstant`). -/
partial def normalElems (n : Node) : Option (List Node) :=
  match n with
  | .app (.kind .SET_UNION) #[.app (.kind .SET_SINGLETON) #[c], rest] => do
    if !isConstNode c then none
    let cs ← match rest with
      | .app (.kind .SET_SINGLETON) #[d] => if isConstNode d then some [d] else none
      | _ => normalElems rest
    match cs with
    | d :: _ => if d.lt c then some (c :: cs) else none
    | [] => none
  | _ => none

end

/-- The elements of a set constant (`NormalForm::getElementsFromNormalConstant`). -/
def constElems (n : Node) : Option (List Node) :=
  match n with
  | .const (.emptySet _) => some []
  | .app (.kind .SET_SINGLETON) #[c] => some [c]
  | _ => normalElems n

/-- The set constant with these elements (`NormalForm::elementsToSet`): the
largest element outermost. -/
def elementsToSet (T : TypeNode) (es : List Node) : Node :=
  match (es.eraseDups.mergeSort fun a b => a.lt b) with
  | [] => .const (.emptySet T)
  | e :: es => es.foldl (fun cur x => mkNode .SET_UNION #[mkNode .SET_SINGLETON #[x], cur])
      (mkNode .SET_SINGLETON #[e])

/-- Rebuild and type-check both endpoints before accepting the set identity. -/
def byEmptyRule (r : EmptySetRule) (x : Node) (elem : Option TypeNode) (n : Node) : Option (Rw n) := do
  let E ← elem
  let m := r.rhs x E
  if h : r.Ok x E n m then some ⟨m, .static (.setsEmpty r x E) h (.refl _)⟩ else none

/-- The first difference in descending order belongs to exactly one set. -/
private def witness : List Node → List Node → Option Node
  | [], [] => none
  | x :: _, [] | [], x :: _ => some x
  | x :: xs, y :: ys =>
    if x == y then witness xs ys else some (if x.lt y then y else x)

mutual

/-- Certify that a witness has different membership in the two sets.
Nested set elements use the same test recursively. -/
partial def eqDistinctConsts (a b : Node) (n : Node) : Option (Rw n) := do
  if hn : n = eqNode a b then
    let x ← witness (← constElems a) (← constElems b)
    let p := eqNode (SetsLemma.member x a) (SetsLemma.member x b)
    let r ← Rw.congrArg p 0 constMember
    let r ← r.next? fun m => Rw.congrArg m 1 constMember
    let r ← r.next? RuleSpec.evalStatic
    if hf : r.1 = mkFalse then
      if ht : (eqNode a b).checkedBool then
        if hp : p.checkedType.isSome then
          return ⟨mkFalse, hn.symm ▸ Certified.setNe x (Node.checked_bool ht) (Node.checkedType_wellTyped hp) (hf ▸ r.2) (.refl _)⟩
  none

private partial def constMember (n : Node) : Option (Rw n) := do
  let #[x, s] := n.getChildren | none
  match s with
  | .const (.emptySet e) => byEmptyRule .member x (some e) n
  | .app (.kind .SET_SINGLETON) #[y] =>
    let r ← byTemplate .setsMemberSingleton [x, y] n
    r.next? fun m =>
      if x == y then byTemplate .eqRefl [x] m
      else if (x, y) matches (.const _, .const _) then RuleSpec.evalStatic m
      else eqDistinctConsts x y m
  | .app (.kind .SET_UNION) #[a, b] =>
    let r ← byTemplate .setsUnionMember [x, a, b] n
    let r ← r.next? fun m => Rw.congrArg m 0 constMember
    if r.1.getChildren[0]? == some mkTrue then
      r.next? fun m => byAbsorb m mkTrue
    else
      let r ← r.next? fun m => Rw.congrArg m 1 constMember
      r.next? RuleSpec.evalStatic
  | _ => none

end

def respond {n : Node} (st : RewriteStatus) : Option (Rw n) → RewriteResponse n
  | some ⟨m, h⟩ => ⟨st, m, h⟩
  | none => .done n

/-- cvc5's `SETS_EVAL_OP` (`rewriteViaRule`). When swapping the arguments
already gives a normal constant, certify the union by commutativity alone. -/
def evalOp (n : Node) : Option (Rw n) := do
  let #[a, b] := n.getChildren | none
  if n.getKind == .SET_UNION && isConstNode (mkNode .SET_UNION #[b, a]) then
    return ← byTemplate .setsUnionComm [a, b] n
  let as ← constElems a
  let bs ← constElems b
  let T ← elemType? a
  let es := match n.getKind with
    | .SET_UNION => as ++ bs
    | .SET_INTER => as.filter (SetEval.contains (SetEval.keys bs))
    | _ =>
      let mem := SetEval.contains (SetEval.keys bs)
      as.filter fun x => !mem x
  checkBy .sets_eval_op n (elementsToSet T es)

/-- `set.union`, `set.inter` and `set.minus` (cvc5's `postRewrite`). -/
def rewriteBinary (o : NodeOrder) (n : Node) : RewriteResponse n :=
  match n.getKind, n.getChildren with
  | k, #[a, b] =>
    if a == b && k == .SET_MINUS then respond .REWRITE_DONE (byEmptyRule .minusSelf a (elemType? a) n)
    else if a == b && k == .SET_INTER then respond .REWRITE_AGAIN (byRule "sets-inter-self" n)
    else if a == b && k == .SET_UNION then respond .REWRITE_AGAIN (byRule "sets-union-self" n)
    else if isEmptySet a then
      match k with
      | .SET_MINUS => respond .REWRITE_AGAIN (byEmptyRule .minusL b (emptyElem? a) n)
      | .SET_INTER => respond .REWRITE_AGAIN (byEmptyRule .interL b (emptyElem? a) n)
      | _ => respond .REWRITE_AGAIN (byEmptyRule .unionL b (emptyElem? a) n)
    else if isEmptySet b then
      match k with
      | .SET_MINUS => respond .REWRITE_AGAIN (byEmptyRule .minusR a (emptyElem? b) n)
      | .SET_INTER => respond .REWRITE_AGAIN (byEmptyRule .interR a (emptyElem? b) n)
      | _ => respond .REWRITE_AGAIN (byEmptyRule .unionR a (emptyElem? b) n)
    else if isConstNode a && isConstNode b then respond .REWRITE_DONE (evalOp n)
    else if k != .SET_MINUS && o.lt b a then
      respond .REWRITE_DONE (byRule (if k == .SET_INTER then "sets-inter-comm" else "sets-union-comm") n)
    else .done n
  | _, _ => .done n

/-- `set.member` (cvc5's `postRewrite` and `rewriteMembershipBinaryOp`). -/
def rewriteMember (n : Node) : RewriteResponse n :=
  match n.getChildren with
  | #[x, s] =>
    if isEmptySet s then respond .REWRITE_DONE (byEmptyRule .member x (emptyElem? s) n)
    else match s.getKind with
      | .SET_SINGLETON => respond .REWRITE_AGAIN_FULL (byRule "sets-member-singleton" n)
      | .SET_UNION => respond .REWRITE_AGAIN_FULL (byRule "sets-union-member" n)
      | .SET_INTER => respond .REWRITE_AGAIN_FULL (byRule "sets-inter-member" n)
      | .SET_MINUS => respond .REWRITE_AGAIN_FULL (byRule "sets-minus-member" n)
      | _ => .done n
  | _ => .done n

/-- Equalities of sets (cvc5's `preRewrite` and `postRewrite`). -/
def rewriteEqual (pre : Bool) (o : NodeOrder) (n : Node) : RewriteResponse n :=
  match n.getChildren with
  | #[a, b] =>
    if a == b then respond .REWRITE_DONE (byRule "eq-refl" n)
    else if pre then .done n
    else if isConstNode a && isConstNode b then respond .REWRITE_DONE (eqDistinctConsts a b n)
    else if o.lt b a then respond .REWRITE_DONE (byRule "eq-symm" n)
    else .done n
  | _ => .done n

/-- `set.is_empty`: an equality with the empty set, and for a constant its value. -/
def rewriteIsEmpty (n : Node) : RewriteResponse n :=
  match n.getChildren with
  | #[a] =>
    match byEmptyRule .isEmpty a (elemType? a) n with
    | some r =>
      if isConstNode a then
        let r := r.next fun m => match m.getChildren with
          | #[a', e] => if a' == e then byRule "eq-refl" m else eqDistinctConsts a' e m
          | _ => none
        ⟨.REWRITE_DONE, r.1, r.2⟩
      else ⟨.REWRITE_AGAIN, r.1, r.2⟩
    | none => .done n
  | _ => .done n

/-- `set.is_singleton`: `false` for the empty set, `true` for a singleton, and
otherwise `(= A (set.singleton (set.choose A)))`. -/
def rewriteIsSingleton (n : Node) : RewriteResponse n :=
  match n.getChildren with
  | #[a] =>
    if isEmptySet a then
      respond .REWRITE_DONE <| (byRule "sets-is-singleton-elim" n).bind fun r =>
        -- `(= a (set.singleton (set.choose a)))` is `false` for the empty `a`.
        r.next? fun m => byEmptyRule .eqSingleton (SetsLemma.choose a) (emptyElem? a) m
    else if a.getKind == .SET_SINGLETON then
      respond .REWRITE_DONE <| (byRule "sets-is-singleton-elim" n).bind fun r =>
        -- `(= {x} {(set.choose {x})})` is `(= {x} {x})`, which is `true`.
        r.next? (fun m => Rw.congrArg m 1 fun s => Rw.congrArg s 0 (byRule "sets-choose-singleton"))
          |>.bind fun r => r.next? (byRule "eq-refl")
    -- `(set.is_singleton A)` is `(= A (set.singleton (set.choose A)))`.
    else respond .REWRITE_AGAIN_FULL (byRule "sets-is-singleton-elim" n)
  | _ => .done n

def postRewrite (o : NodeOrder) (n : Node) : RewriteResponse n :=
  if isConstNode n then .done n else
  match n.getKind with
  | .SET_MEMBER => rewriteMember n
  | .SET_SUBSET => respond .REWRITE_AGAIN_FULL (byRule "sets-subset-elim" n)
  | .EQUAL => rewriteEqual false o n
  | .SET_MINUS | .SET_INTER | .SET_UNION => rewriteBinary o n
  | .SET_CHOOSE =>
    if (n.getChildren[0]?.map (·.getKind)) == some .SET_SINGLETON then
      respond .REWRITE_AGAIN (byRule "sets-choose-singleton" n)
    else .done n
  | .SET_IS_EMPTY => rewriteIsEmpty n
  | .SET_IS_SINGLETON => rewriteIsSingleton n
  | _ => .done n

def preRewrite (o : NodeOrder) (n : Node) : RewriteResponse n :=
  match n.getKind with
  | .EQUAL => rewriteEqual true o n
  | .SET_INSERT => respond .REWRITE_AGAIN (byRule "sets-insert-elim" n)
  | .SET_SUBSET => respond .REWRITE_AGAIN (byRule "sets-subset-elim" n)
  | _ => .done n

end SetsRewriter

/-- cvc5's `TheorySetsRewriter`. -/
def TheoryRewriter.sets (o : NodeOrder := {}) : TheoryRewriter where
  preRewrite := SetsRewriter.preRewrite o
  postRewrite := SetsRewriter.postRewrite o

end Telos
