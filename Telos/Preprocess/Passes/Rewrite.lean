import Telos.Preprocess.Pipeline
import Telos.Rewriter.Rewrite

/-!
# The `rewrite` pass

cvc5's `Rewrite` pass (`src/preprocessing/passes/rewrite.cpp`): each assertion is
replaced by its rewrite (telos's rewriter, `rewriteCertCached`). Certified by
congruence below the conjunction. The assertions share one rewrite cache, as
they do cvc5's: they may be the conjuncts of one formula, over the same terms.
As `AssertionPipeline::replace`, an assertion that rewrites to `false` is a
conflict, and a conjunction is not split again.
-/

namespace Telos.Preprocess

/-- Rewrite every assertion, with the order of node ids `o`. As in cvc5, the pass
stops at an assertion that rewrites to `false`: those after it stay as they are,
which are often most of the terms of the input. Also the nodes that the rewriter
created, numbered in the order of their creation (`Cache.created`). -/
def Pipeline.rewrite {input : Node} (p : Pipeline input) (o : NodeOrder := {})
    (strictUserPatterns : Bool := false) : Pipeline input × FreshIds :=
  if p.inConflict then (p, {}) else
    let visit (n : Node) : StateM (Cache × Bool) ((c : Node) × Rw c) := fun (cache, conflict) =>
      if conflict then (⟨n, .id n⟩, cache, conflict)
      else
        let (r, cache) := rewriteCertCached cache n o strictUserPatterns
        (⟨n, r⟩, cache, r.1 == Node.mkFalse)
    let (rs, cache, _) := (p.assertions.toList.mapM visit).run ({}, false)
    ((p.applyAssertionRewrites rs.toArray).conflict?, cache.created)

end Telos.Preprocess
