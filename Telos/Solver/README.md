# `Telos/Solver/`: the solver

Laid out as cvc5's `src/`; `docs/cvc5-map.md` says where each of cvc5's files
is ported, and each module's header names what it ports. Namespaces follow the
folders, without `Theory` and `Prop` (`Telos/Solver/Theory/Strings/` is
`Telos.Solver.Strings`).

- `Prop/`: the prop engine (`PropEngine.lean`), the CNF stream, MiniSat
  (`Minisat/`), and the certificates of `unsat` (`SatProof.lean`).
- `Decision/`: the justification heuristic.
- `Theory/`: the theory engine, at the root, and one folder per theory.
- `Expr/`, `Util/`: datatype types, dense maps, random numbers.

## The theory engine (`Theory/`)

The engine is a chain of modules, each importing the one before it, split
along cvc5's classes. Read in order:

1. `Event`, `Config`, `Unknown`, `EngineState`: the engine's state and options.
2. `OutputChannel`: lemmas and conflicts, with their certificates.
3. `SharedTermsDatabase`, `AssertFact`, `TheoryPreprocessor`,
   `QuantifiersCalls`: shared terms, asserting facts to the theories,
   preprocessing lemmas, and calling the quantifiers engine.
4. `Backtrack`, `EngineExplain`, `TermRegistration`: backtracking,
   explanations, and registering terms and lemmas (cvc5's `TheoryProxy`).
5. `TheoryChecks`, `CombinationEngine`, `TheoryEngine`: the theories' checks,
   theory combination, and the engine on conjunctions of literals (the SAT
   solver drives it through `Prop/PropEngine.lean`).

Beside the chain: the model (`ModelValue`, `ModelEval`, `Model`), the proofs
of the equality engine's facts (`EqBuild`), and what the theories' lemma proofs
share (`LemmaProof`, `ProofStepBuffer`).

A theory's folder imports, of the other theories, only `Uf/` (the equality
engine) and a few listed pairs (`scripts/check/hygiene.sh`). Each theory's
`LemmaProof.lean` certifies the lemmas it sends.
