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

/-- `dt-updater-elim`: a datatype or tuple update by its fields. -/
def expandUpdater (n : Node) : Option (Rw n) := do
  byDtRewrite .updaterElim n (← DtRewrite.updaterElimRhs? n)

/-- cvc5's `expandDefinitions`, for what the rewriter keeps and the evaluator
does not know: the overflow predicates of bit-vectors (`bvuaddo`, …), which the
rewriter itself eliminates only for constant arguments, and the updates of
datatypes and tuples. -/
partial def expandDefinitions (n : Node) : StateM CacheMap (Rw n) := do
  if let some r := Cache.findIn (← get) n then return r
  let r ← rewriteChildren expandDefinitions n
  let r := r.next BvRewriter.eliminateOverflows
  let r := r.next expandUpdater
  modify (·.insert ⟨n⟩ r)
  return r

/-- The form of `n` that the model evaluator evaluates. The first rewrite
eliminates `distinct`, which has no congruence for `expandDefinitions` to use. -/
def evalForm (n : Node) : Rw n :=
  let r := rewriteCert n
  let r := r.trans ((expandDefinitions r.1).run' {}).run
  r.trans (rewriteCert r.1)

end Telos
