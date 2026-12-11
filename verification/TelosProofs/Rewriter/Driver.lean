import Telos.Rewriter.Rewrite
import TelosProofs.Core.Step.Certified

/-!
# Correctness of the rewriting driver

The driver (`rewriteWith`) returns a certified rewrite (`Rw`): it chains the
certificates of the theory rewriters' responses, and certifies rewriting under
operators by congruence (`Certified.congr`, `Certified.congrBody`). So its
correctness is an instance of `Certified.equiv`, whatever the theory rewriters
and the fuel.
-/

namespace Telos

section
variable [LogosFacts]

/-- **Correctness of the driver**, for any theory rewriters and any tables of
rewrites done before. -/
theorem rewriteWith_sound (R : List CacheMap → TheoryId → TheoryRewriter) (fuel : Nat)
    (known : List CacheMap) (n : Node) (h : n.WellTyped) : n.Equiv (rewriteWith R fuel known n).1 :=
  (rewriteWith R fuel known n).2.equiv h

/-- Every theory rewriter returns equivalent nodes: its responses are certified. -/
theorem TheoryRewriter.correct (R : TheoryRewriter) (n : Node) (h : n.WellTyped) :
    n.Equiv (R.preRewrite n).node ∧ n.Equiv (R.postRewrite n).node :=
  ⟨(R.preRewrite n).cert.equiv h, (R.postRewrite n).cert.equiv h⟩

end

end Telos
