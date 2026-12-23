import Telos.Rewriter.Rewrite

/-!
# A form of a term for evaluation in a model

The model evaluator (`Telos/Solver/Theory/ModelEval.lean`) has the operators
that the rewriter keeps (`bvult`), not those that it eliminates (`bvsle`,
`bvnand`, `bvsdiv`, …). cvc5's `SolverEngine::getValue` expands the definitions
in a term and rewrites it before the model evaluates it; `evalForm` is the same,
with the certificate that the term and its form are equal. It introduces no
skolems, unlike preprocessing.
-/

namespace Telos

/-- cvc5's `expandDefinitions` for bit-vectors: the overflow predicates
(`bvuaddo`, …) as bit-vector formulas, which the rewriter itself does only for
constant arguments. -/
partial def expandOverflows (n : Node) : StateM CacheMap (Rw n) := do
  if let some r := Cache.findIn (← get) n then return r
  let r ← rewriteChildren expandOverflows n
  let r := r.next BvRewriter.eliminateOverflows
  modify (·.insert ⟨n⟩ r)
  return r

/-- The form of `n` that the model evaluator evaluates. The first rewrite
eliminates `distinct`, which has no congruence for `expandOverflows` to use. -/
def evalForm (n : Node) : Rw n :=
  let r := rewriteCert n
  let r := r.trans ((expandOverflows r.1).run' {}).run
  r.trans (rewriteCert r.1)

end Telos
