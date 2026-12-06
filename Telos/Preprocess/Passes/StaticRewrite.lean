import Telos.Preprocess.Pipeline
import Telos.Rewriter.Rewrite
import Telos.Preprocess.Theory.StringsStaticRewrite
import Telos.Preprocess.Theory.BVStaticRewrite
import Telos.Preprocess.Options

/-!
# The `static-rewrite` pass

cvc5's `StaticRewrite` pass (`src/preprocessing/passes/static_rewrite.cpp`): each
assertion is traversed bottom up, and each node is replaced by its theory's
`ppStaticRewrite` of it (`TheoryEngine::ppStaticRewrite`), whose result is
traversed again. The result is not rewritten (the `theory-preprocess` pass that
follows rewrites). Ported theory hooks:

* arithmetic equalities (`PreprocessRewriteEq::ppRewriteEq`): with
  `--arith-rewrite-equalities`, `(= a b)` becomes `(and (<= a b) (>= a b))`
  (`arith-eq-elim-int`/`-real`, then `aci_norm` for the order); otherwise
  normalized (`ArithRewriter::rewriteEqualityExt`; `Arith.normalizeEquality`);
* bounds on unsigned conversions (`ArithRewriter::rewriteIneqToBv`) as
  bit-vector comparisons;
* datatype equalities: `MACRO_DT_CONS_EQ` (`DatatypesRewriter.consEq`);
* `distinct`: blasted into disequalities (`TheoryBuiltin::ppStaticRewrite`,
  `distinct-elim`);
* string equalities: `rewriteStrEqualityExt`, in part
  (`Telos/Preprocess/Theory/StringsStaticRewrite.lean`);
* bit-vector equalities: `SolveEq` (`Telos/Preprocess/Theory/BVStaticRewrite.lean`).

Not ported: regular expression equalities (`RE_EQ_ELIM`).
-/

namespace Telos.Preprocess

open Node

/-- `PreprocessRewriteEq::ppRewriteEq` with `--arith-rewrite-equalities`:
`(= a b)` is `(and (<= a b) (>= a b))`. -/
def arithEqSplit (n : Node) : Option (Rw n) := do
  let #[a, b] := n.getChildren | none
  let rule ← match a.typeHint, b.typeHint with
    | some .integer, some .integer => some Eo.CRule.arith_eq_elim_int
    | some .real, some .real => some Eo.CRule.arith_eq_elim_real
    | _, _ => none
  let r ← byRuleWithPremises rule [a, b] [] n
  let target := mkNode .AND #[mkNode .LEQ #[a, b], mkNode .GEQ #[a, b]]
  if r.1 == target then return r
  return r.trans (← checkBy .aci_norm r.1 target)

/-- The unsigned conversion case of `rewriteIneqToBv`, on a normalized
integer inequality. -/
def rewriteUbvGeq : (n : Node) → Option (Rw n)
  | .app (.kind .GEQ) #[.app (.kind .BITVECTOR_UBV_TO_INT) #[b], .const (.integer c)] => do
    let .BitVec w := b.smtTypeF | none
    if w ≥ 4294967296 then none else
    let n := UbvGeq.lhs b c
    let m := UbvGeq.rhs b c w
    if h : b.smtTypeF = .BitVec w ∧ (eqNode n m).smtTypeF = .Bool then
      some ⟨m, .static (.ubvGeq b c w) ⟨rfl, rfl, h.1, h.2⟩ (.refl m)⟩
    else none
  | _ => none

/-- The theory's `ppStaticRewrite` of a node. -/
def ppStaticRewrite (opts : PPOptions) (n : Node) (o : NodeOrder := {}) : Option (Rw n) :=
  match n.getKind with
  | .EQUAL =>
    match ppTheoryOf opts.termBased n with
    | .THEORY_ARITH => if opts.arithRewriteEq then arithEqSplit n else Arith.normalizeEquality n o
    | .THEORY_DATATYPES => DatatypesRewriter.consEq n
    | .THEORY_BV => bvStaticRewrite n
    | .THEORY_STRINGS => if n.getChildren[0]?.bind (·.typeHint) == some .string then strEqualityExt n else none
    | _ => none
  | .DISTINCT => distinctElim n
  | .GEQ => rewriteUbvGeq n
  | _ => none

/-- The remaining fuel is part of the key so a shared subterm has the same
rewrite as a fresh visit with the same budget. -/
private abbrev StaticRewriteM := StateM (Std.HashMap (Key × Nat) ((n : Node) × Rw n))

/-- `StaticRewrite::rewriteAssertion`: rewrite the children first and then the
node. Traverse any changed result with the remaining fuel. -/
private def staticRewriteM (opts : PPOptions) (o : NodeOrder) : Nat → (n : Node) → StaticRewriteM (Rw n)
  | 0, n => return Rw.id n
  | fuel + 1, n => do
    let key : Key × Nat := (⟨n⟩, fuel)
    let cache ← get
    let cached := Profile.time "static-rewrite" (fun _ => "cache lookup") fun _ => cache[key]?
    if let some ⟨n', r⟩ := cached then
      if h : n' = n then return h ▸ r
    let r ← rewriteChildren (staticRewriteM opts o fuel) n
    let top := Profile.time "static-rewrite" (fun _ => "rule dispatch") fun _ => ppStaticRewrite opts r.1 o
    let r ← match top with
      | some s => if s.1 == r.1 then pure r else do
        let next ← staticRewriteM opts o fuel s.1
        pure ((r.trans s).trans next)
      | none => pure r
    modify (·.insert key ⟨n, r⟩)
    return r

/-- The certified static rewrite of a single term. -/
def staticRewriteWith (opts : PPOptions) (o : NodeOrder := {}) (fuel : Nat) (n : Node) : Rw n :=
  (staticRewriteM opts o fuel n).run' {}

/-- The `static-rewrite` pass. -/
def Pipeline.staticRewrite {input : Node} (p : Pipeline input) (opts : PPOptions := {})
    (o : NodeOrder := {}) : Pipeline input :=
  if p.inConflict then p else
    match p.1 with
    | .app (.kind .AND) cs =>
      let visit (n : Node) : StaticRewriteM ((c : Node) × Rw c) := do
        return ⟨n, ← staticRewriteM opts o 1000 n⟩
      let rs := (cs.pop.toList.mapM visit).run' {}
      (p.applyAssertionRewrites rs.toArray).conflict?
    | _ => p

end Telos.Preprocess
