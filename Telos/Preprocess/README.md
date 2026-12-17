# `Telos/Preprocess/`: preprocessing

cvc5's preprocessing passes (`src/preprocessing/`), in safe mode's order
(`Pipeline.lean`, `Preprocess.lean`).

- `Passes/`: one module per pass (`rewrite`, `static-rewrite`,
  `non-clausal-simp`, `static-learning`, `theory-preprocess`).
- `Theory/`: what the passes do per theory (cvc5's theory preprocessors and
  static rewrites).
- `CircuitPropagator.lean`, `CircuitPure.lean`: the circuit propagator of
  `non-clausal-simp`.
- `Conjunctions.lean`, `ConjProof.lean`, `TriBuild.lean`, `SkolemSteps.lean`,
  `StaticLearningProof.lean`, `ProofExt.lean`: the certified steps of the
  pipeline, on the conjunction of the assertions.

The port includes the assertion pipeline, `rewrite`, `non-clausal-simp`
(with solved variables printed as `define-fun`s), `static-learning`,
`repeat-simp`, part of `static-rewrite`, and `theory-preprocess`. The
theory preprocessing pass handles purification skolems, cvc5's
`OperatorElim`, datatype updaters, and bit-vector overflow predicates.
See the [preprocessor plan](../../docs/preprocessor-plan.md).
