import Telos.Preprocess.Pipeline
import Telos.Rewriter.Rewrite

/-!
# The `rewrite` pass

cvc5's `Rewrite` pass (`src/preprocessing/passes/rewrite.cpp`): each assertion is
replaced by its rewrite (telos's rewriter, `rewriteCertCached`). Certified by
congruence below the conjunction. The assertions share one rewrite cache, as
they do cvc5's: they may be the conjuncts of one formula, over the same terms. As `AssertionPipeline::replace`, an assertion
that rewrites to `false` is a conflict, and a conjunction is not split again.
-/

namespace Telos.Preprocess

/-- Rewrite every assertion, with the order of node ids `o`. -/
def Pipeline.rewrite {input : Node} (p : Pipeline input) (o : NodeOrder := {})
    (strictUserPatterns : Bool := false) : Pipeline input :=
  if p.inConflict then p else
    let visit (n : Node) : RwM ((c : Node) × Rw c) := fun cache =>
      let (r, cache) := rewriteCertCached cache n o strictUserPatterns
      (⟨n, r⟩, cache)
    let rs := (p.assertions.toList.mapM visit).run' {}
    (p.applyAssertionRewrites rs.toArray).conflict?

end Telos.Preprocess
