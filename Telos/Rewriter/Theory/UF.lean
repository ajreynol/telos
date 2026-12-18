import Telos.Rewriter.Theory.Common
import Telos.Rewriter.Rewriter

/-!
# The UF rewriter

A port of cvc5's `TheoryUfRewriter` (`src/theory/uf/theory_uf_rewriter.cpp`), for
the nodes it owns that telos has: equalities over uninterpreted sorts and
functions (by `theoryOf`), and `distinct`.

* Equalities (`preRewrite`, `postRewrite`): `(= t t)` is `true` (`eq-refl`). The
  post-rewrite orients the equality (`eq-symm`) so that the smaller side comes
  first. cvc5 compares node ids; telos uses its fixed term order (`Node.lt`), as
  the Boolean and arithmetic rewriters do.
* `distinct` (`rewriteDistinct`, in both): `false` when there are more children
  than values of a Boolean or bit-vector type (`distinct-card-conflict`) or when a
  child repeats (`distinct-false`), `true` when all children are distinct
  constants (`distinct-true`), and otherwise, for at most 10 children, the
  conjunction of the pairwise disequalities (`blastDistinct`, `distinct-elim`).
  Cardinality and distinct primitive literals use `DistinctCheck`. Small
  lists of nullary constructors, empty sets or literal singletons expand
  to pairwise disequalities.
  Other compound constants still use the CPC checker. Repeated children and
  the expansion into disequalities have their own certificates (`distinctDup`, `distinctElim`).

Not ported:
* "uninterpreted constants are all distinct": telos has no uninterpreted
  constants.
* lambdas, `HO_APPLY`, and beta reduction.

Deviation: the children of a `distinct` with more than 10 children are not
rewritten, since its shape has no congruence proof yet
(`AppShape.isChildCongruent`). Smaller ones are expanded before their children
are rewritten, as in cvc5.
-/

namespace Telos

namespace UfRewriter

open Node

/-- Whether the number of values of type `T` is less than `k` (cvc5's
`isCardinalityLessThan`, for the types `DISTINCT_CARD_CONFLICT` handles). -/
def cardLessThan (T : TypeNode) (k : Nat) : Bool :=
  match T with
  | .boolean => DistinctCheck.tooMany k .Bool
  | .bitVector w => w ≥ 0 && DistinctCheck.tooMany k (.BitVec w.toNat)
  | _ => false

private def distinctResult (value : Bool) (n : Node) : Option (Rw n) :=
  let m := Node.const (.boolean value)
  if h : DistinctCheck.check value n m = true then
    some ⟨m, .static (.distinct value) h (.refl m)⟩
  else none

/-- After `distinctElim`, constructor clashes or set membership witnesses
can discharge each disequality on nodes. -/
private def simpleConstant : Node → Bool
  | .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons ..))) #[] => true
  | .const (.emptySet _) => true
  | .app (.kind .SET_SINGLETON) #[c] => (DistinctCheck.literalType c).isSome
  | _ => false

/-- cvc5's `TheoryUfRewriter::rewriteDistinct`. -/
def rewriteDistinct (n : Node) (cs : Array Node) : Option (Rw n) :=
  if ((cs[0]? >>= Node.typeHint).map (cardLessThan · cs.size)).getD false then distinctResult false n
  else if cs.all (fun c => (DistinctCheck.literalType c).isSome) then
    -- The literal check already rules out duplicates on success.
    (distinctResult true n).orElse fun _ =>
      (findDup cs).bind fun (i, j) => distinctDup n i j
  else if let some (i, j) := findDup cs then distinctDup n i j
  else if cs.all (·.isConst) then
    if cs.size ≤ 10 && cs.all simpleConstant then distinctElim n
    else checkBy .distinct_true n mkTrue
  else if cs.size ≤ 10 then distinctElim n
  else none

/-- The rewrites `preRewrite` and `postRewrite` share. -/
def rewriteCommon (n : Node) : Option (Rw n) :=
  match n.getKind, n.getChildren with
  | .EQUAL, #[a, b] => if a == b then byRule "eq-refl" n else none
  | .DISTINCT, cs => rewriteDistinct n cs
  | _, _ => none

/-- cvc5's `rewriteIntToBV`, for a constant argument: its value. telos also
evaluates a variable-free argument here, such as `(+ (* 1 (int.pow2 2)) 1)`,
which CPC rules produce for `(@bv v w)` and which the arithmetic rewriter does not
evaluate (`int.pow2` is not ported); cvc5's rules produce the constant. -/
def rewriteIntToBV (n : Node) : Option (Rw n) :=
  match n.getChildren with
  | #[c] => if c.vars.isEmpty then byEvaluate n else none
  | _ => none

/-- cvc5's `rewriteIntToBV` for `((_ int_to_bv w) (ubv_to_int t))`: `t`, or `t`
extended or truncated to width `w`. -/
def intToBvOfBvToInt (n : Node) : Option (Rw n) :=
  firstOf [fun _ => byRule "uf-bv2nat-int2bv" n, fun _ => byRule "uf-bv2nat-int2bv-extend" n,
    fun _ => byRule "uf-bv2nat-int2bv-extract" n]

/-- cvc5's `rewriteBVToInt`: the value of a constant, and
`(ubv_to_int ((_ int_to_bv w) t))` is `(mod_total t 2^w)`
(`uf-int2bv-bv2nat`). -/
def rewriteBVToInt (n : Node) : Option (Rw n) :=
  match n.getChildren with
  | #[c] =>
    if c.isConst then byEvaluate n
    else if c.getKind == .INT_TO_BITVECTOR then byRule "uf-int2bv-bv2nat" n
    else none
  | _ => none

/-- cvc5's signed conversion rewrite tests the sign bit, then subtracts the
range size from the unsigned value when that bit is set. -/
def rewriteSignedBVToInt : (n : Node) → Option (Rw n)
  | .app (.kind .BITVECTOR_SBV_TO_INT) #[b] => do
    let .BitVec w := b.smtTypeF | none
    if hw : w < 4294967296 then
      let m := SbvElim.rhs b w
      let n := mkNode .BITVECTOR_SBV_TO_INT #[b]
      if h : b.smtTypeF = .BitVec w ∧ (eqNode n m).smtTypeF = .Bool then
        some ⟨m, .static (.sbvElim b w) ⟨rfl, rfl, h.1, hw, h.2⟩ (.refl m)⟩
      else none
    else none
  | _ => none

/-- Build the full expansion and its certificate, for preprocessing or a
conversion lemma at last effort. -/
def reduceConversion (dir : BvConvert.Direction) (arg : Node) (w : Nat) : Option (Rw (BvConvert.lhs dir arg w)) := do
  if hw : w < 4294967296 then
    let n := BvConvert.lhs dir arg w
    let m := BvConvert.rhs dir arg w
    if h : arg.smtTypeF = dir.argType w ∧ (eqNode n m).smtTypeF = .Bool then
      some ⟨m, .static (.bvConvert dir arg w) ⟨rfl, rfl, h.1, hw, h.2⟩ (.refl m)⟩
    else none
  else none

def expandConversion : (n : Node) → Option (Rw n)
  | .app (.kind .BITVECTOR_UBV_TO_INT) #[b] => do
    let .BitVec w := b.smtTypeF | none
    reduceConversion .toInt b w
  | .app (.indexed .INT_TO_BITVECTOR #[w]) #[n] =>
    if hw : 0 ≤ w then
      (Int.toNat_of_nonneg hw) ▸ reduceConversion .toBv n w.toNat
    else none
  | _ => none

/-- cvc5's `TheoryUfRewriter::preRewrite`. -/
def preRewrite (n : Node) : RewriteResponse n :=
  match rewriteCommon n with
  | some ⟨m, h⟩ => ⟨.REWRITE_DONE, m, h⟩
  | none => .done n

/-- cvc5's `TheoryUfRewriter::postRewrite`: also orients equalities. -/
def postRewrite (o : NodeOrder) (n : Node) : RewriteResponse n :=
  let r := (rewriteCommon n).orElse fun _ =>
    match n.getKind, n.getChildren with
    | .EQUAL, #[a, b] => if o.lt b a then byRule "eq-symm" n else none
    | _, _ => none
  match r with
  | some ⟨m, h⟩ => ⟨.REWRITE_DONE, m, h⟩
  | none =>
    let again := fun (r : Option (Rw n)) => match r with
      | some ⟨m, h⟩ => (⟨.REWRITE_AGAIN_FULL, m, h⟩ : RewriteResponse n)
      | none => .done n
    match n.getKind with
    | .INT_TO_BITVECTOR =>
      again ((rewriteIntToBV n).orElse fun _ =>
        if n.getChildren.any (·.getKind == .BITVECTOR_UBV_TO_INT) then intToBvOfBvToInt n else none)
    | .BITVECTOR_UBV_TO_INT => again (rewriteBVToInt n)
    | .BITVECTOR_SBV_TO_INT => again ((RuleSpec.evalStatic n).orElse fun _ => rewriteSignedBVToInt n)
    | _ => .done n

end UfRewriter

/-- cvc5's `TheoryUfRewriter`. -/
def TheoryRewriter.uf (o : NodeOrder := {}) : TheoryRewriter where
  preRewrite := UfRewriter.preRewrite
  postRewrite := UfRewriter.postRewrite o

end Telos
