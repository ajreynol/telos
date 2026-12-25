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
* `distinct`, when UF is not enabled: blasted into disequalities
  (`TheoryBuiltin::ppStaticRewrite`, which `TheoryEngine::ppStaticRewrite`
  calls for a term of a theory that is not enabled; `distinct-elim`). With UF,
  the UF solver takes it (`Telos/Solver/Theory/Uf/DistinctExtension.lean`), and
  the rewriter has already blasted those of at most 10 children;
* string equalities: `rewriteStrEqualityExt`, in part
  (`Telos/Preprocess/Theory/StringsStaticRewrite.lean`);
* regular expression equalities: `RE_EQ_ELIM` (`re_eq_elim`);
* bit-vector equalities: `SolveEq` (`Telos/Preprocess/Theory/BVStaticRewrite.lean`).
-/

namespace Telos.Preprocess

open Node

/-- `PreprocessRewriteEq::ppRewriteEq` with `--arith-rewrite-equalities`:
`(= a b)` is `(and (<= a b) (>= a b))`, by `arith_eq_elim_int` (or `_real`),
statically, then `aci_norm` for the order. Both steps are built over the nodes
`a` and `b`: no check reads them. -/
def arithEqSplit : (n : Node) → Option (Rw n)
  | .app (.kind .EQUAL) #[a, b] => do
    let int ← match a.typeHint, b.typeHint with
      | some .integer, some .integer => some true
      | some .real, some .real => some false
      | _, _ => none
    let m := StaticProc.arithEqElimOf a b
    if h : a.checkedType.isSome ∧ b.checkedType.isSome ∧ (eqNode (eqNode a b) m).checkedBool then
      let r : Rw (.app (.kind .EQUAL) #[a, b]) :=
        ⟨m, .static (.arithEqElim int a b)
          ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩ (.refl m)⟩
      return r.trans (← byAci m (mkNode .AND #[mkNode .LEQ #[a, b], mkNode .GEQ #[a, b]]))
    else none
  | _ => none

/-- The unsigned conversion case of `rewriteIneqToBv`, on a normalized
integer inequality. -/
def rewriteUbvGeq : (n : Node) → Option (Rw n)
  | .app (.kind .GEQ) #[.app (.kind .BITVECTOR_UBV_TO_INT) #[b], .const (.integer c)] => do
    match hw : b.checkedWidth with
    | none => none
    | some w =>
      if w ≥ 4294967296 then none else
      let n := UbvGeq.lhs b c
      let m := UbvGeq.rhs b c w
      if h : (eqNode n m).checkedBool then
        some ⟨m, .static (.ubvGeq b c w) ⟨rfl, rfl, hw, h⟩ (.refl m)⟩
      else none
  | _ => none

/-- The theory's `ppStaticRewrite` of a node. -/
def ppStaticRewrite (opts : PPOptions) (n : Node) (o : NodeOrder := {}) : Option (Rw n) :=
  match n.getKind with
  | .EQUAL =>
    match ppTheoryOf opts.termBased n with
    | .THEORY_ARITH => if opts.arithRewriteEq then arithEqSplit n else Arith.normalizeEquality n o
    | .THEORY_DATATYPES => DatatypesRewriter.consEq n
    | .THEORY_BV => bvStaticRewrite n o
    | .THEORY_STRINGS =>
      match (n.getChildren[0]?).bind Node.typeHint with
      | some .string => strEqualityExt n
      | some .regExp => reEqualityElim n
      | _ => none
    | _ => none
  | .DISTINCT => if opts.ufEnabled then none else distinctElim n
  | .GEQ => rewriteUbvGeq n
  | _ => none

/-- The rewrites of the nodes visited, by node (as cvc5's), with the fuel they
were computed with. A rewrite computed with at least the remaining fuel is
reused: a result is traversed again with one less, so a key with the fuel would
traverse its subterms once per level. -/
private abbrev StaticRewriteM := StateM (Std.HashMap Key (Nat × (n : Node) × Rw n))

/-- `StaticRewrite::rewriteAssertion`: rewrite the children first and then the
node. Traverse any changed result with the remaining fuel. -/
private def staticRewriteM (opts : PPOptions) (o : NodeOrder) : Nat → (n : Node) → StaticRewriteM (Rw n)
  | 0, n => return Rw.id n
  | fuel + 1, n => do
    let key : Key := ⟨n⟩
    let cache ← get
    let cached := Profile.time "static-rewrite" (fun _ => "cache lookup") fun _ => cache[key]?
    if let some ⟨f, n', r⟩ := cached then
      if fuel ≤ f then
        if h : n' = n then return h ▸ r
    let r ← rewriteChildren (staticRewriteM opts o fuel) n
    let top := Profile.time "static-rewrite" (fun _ => "rule dispatch") fun _ => ppStaticRewrite opts r.1 o
    let r ← match top with
      | some s => if s.1 == r.1 then pure r else do
        let next ← staticRewriteM opts o fuel s.1
        pure ((r.trans s).trans next)
      | none => pure r
    modify (·.insert key ⟨fuel, n, r⟩)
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
