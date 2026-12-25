import Telos.Preprocess.Pipeline
import Telos.Rewriter.Rewrite

/-!
# The `rewrite` pass

cvc5's `Rewrite` pass (`src/preprocessing/passes/rewrite.cpp`): each assertion is
replaced by its rewrite (telos's rewriter, `rewriteCertCached`). Certified by
congruence below the conjunction. The assertions share one rewrite cache, as
they do cvc5's: they may be the conjuncts of one formula, over the same terms.
The passes share it too (`PassOrder.takeCreated`).
As `AssertionPipeline::replace`, an assertion that rewrites to `false` is a
conflict, and a conjunction is not split again.
-/

namespace Telos.Preprocess

/-- `n` with each instance of a definition in it replaced by the instance of the
rewritten body (`insts`), the innermost first: the terms cvc5 starts from, as it
rewrites the body of a definition before it is instantiated. This decides, for
one, the order in which nested conjunctions are flattened. The two are equal as
they have the same rewrite (`rw`, in the structural order, in which a rewrite
makes no new variables); an instance for which that fails is rewritten. -/
partial def rewriteInstances (insts : Std.HashMap Key Node) (rw : (c : Node) → StateM Cache (Rw c))
    (n : Node) : StateT CacheMap (StateM Cache) (Rw n) := do
  let .app .. := n | return .id n
  if let some r := (← get).get? ⟨n⟩ then return r
  let r ← rewriteChildren (rewriteInstances insts rw) n
  let r ← match insts[(⟨n⟩ : Key)]? with
    | none => pure r
    | some t =>
      if r.1 == t then pure r else
      let r₁ ← rw r.1
      let r₂ ← rw t
      pure (r.trans (((Rw.reverse r₁.1 r₂).map r₁.trans).getD r₁))
  let r := if r.1 == n then .id n else r
  modify (·.insert ⟨n⟩ r)
  return r

/-- Replace the instances of definitions in the assertions (`rewriteInstances`). -/
def Pipeline.rewriteInstances {input : Node} (p : Pipeline input) (o : NodeOrder)
    (strictUserPatterns : Bool := false) : Pipeline input :=
  if o.instances.isEmpty then p else
  let rw (c : Node) : StateM Cache (Rw c) := (rewriteCertCached · c {} strictUserPatterns)
  let visit (n : Node) : StateT CacheMap (StateM Cache) ((c : Node) × Rw c) :=
    return ⟨n, ← Preprocess.rewriteInstances o.instances rw n⟩
  let ((rs, _), _) := ((p.assertions.toList.mapM visit).run {}).run {}
  p.applyAssertionRewrites rs.toArray

/-- Rewrite every assertion, with the order of node ids `o`. As in cvc5, the pass
stops at an assertion that rewrites to `false`: those after it stay as they are,
which are often most of the terms of the input. Also the rewrite cache `cache`
after it, with the nodes that the rewriter created, numbered in the order of
their creation (`Cache.created`). -/
def Pipeline.rewrite {input : Node} (p : Pipeline input) (o : NodeOrder := {})
    (strictUserPatterns : Bool := false) (cache : Cache := {}) : Pipeline input × Cache :=
  if p.inConflict then (p, cache) else
    let visit (n : Node) : StateM (Cache × Bool) ((c : Node) × Rw c) := fun (cache, conflict) =>
      if conflict then (⟨n, .id n⟩, cache, conflict)
      else
        let (r, cache) := rewriteCertCached cache n o strictUserPatterns
        (⟨n, r⟩, cache, r.1 == Node.mkFalse)
    let (rs, cache, _) := (p.assertions.toList.mapM visit).run (cache, false)
    ((p.applyAssertionRewrites rs.toArray).conflict?, cache)

end Telos.Preprocess
