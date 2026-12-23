# Where cvc5's code is in telos

telos is built in layers (`lakefile.toml`): `Telos/Core/`, `Telos/Rewriter/`,
`Telos/Preprocess/`, `Telos/Solver/`, `Telos/Frontend/`. Each layer imports
only the ones before it. So a theory's code is spread over the layers: its
rewriter in `Telos/Rewriter/Theory/`, its preprocessing in
`Telos/Preprocess/Theory/`, and its solver in `Telos/Solver/Theory/<theory>/`.
Below `Telos/Solver/`, the folders follow cvc5's `src/`. Each module's header
names the cvc5 files it ports.

## `src/theory/`: the theory engine (`Telos/Solver/Theory/`)

cvc5's `TheoryEngine` is one module chain in telos, split along cvc5's
classes. Each module imports the one before it:

| cvc5 | telos (`Telos/Solver/Theory/`) |
| --- | --- |
| `LogicInfo`, `SetDefaults::widenLogic`, `Theory::theoryOf` | `Config.lean` |
| `TheoryEngine`'s members, `ResourceManager` | `EngineState.lean` (`State`, `EngineM`) |
| `OutputChannel`, `TheoryEngine::propagate` | `OutputChannel.lean` |
| `SharedTermsDatabase` | `SharedTermsDatabase.lean` |
| `TheoryEngine::assertFact`, `assertToTheory` | `AssertFact.lean` |
| `TheoryPreprocessor` (lemmas) | `TheoryPreprocessor.lean` |
| `QuantifiersEngine`, as the engine calls it | `QuantifiersCalls.lean` |
| `Context::pop` | `Backtrack.lean` |
| `TheoryEngine::getExplanation` | `EngineExplain.lean` |
| `TheoryProxy`, `PreRegisterVisitor`, `TheoryEngine::lemma` | `TermRegistration.lean` |
| `Theory::check`, each theory's `postCheck` | `TheoryChecks.lean` |
| `CombinationCareGraph`, `computeCareGraph` | `CombinationEngine.lean` |
| `TheoryEngine::check`, `solve` | `TheoryEngine.lean` |
| `-o theory-events` (a cvc5 patch) | `Event.lean` |
| proofs of the equality engine's equalities, with each theory's inferences (`ProofEqEngine`) | `EqBuild.lean` |
| `theory_proof_step_buffer.cpp` | `ProofStepBuffer.lean` |
| what the theories' lemma proofs share | `LemmaProof.lean` |
| `IncompleteId`, `UnknownExplanation` | `Unknown.lean` |
| model values (`TheoryModel` holds nodes; these are telos's own) | `ModelValue.lean` |
| `smt/check_models.cpp` (evaluating the input in the model) | `ModelEval.lean` |
| sequence pattern evaluation in models | `ModelSeq.lean` (Logos's derivative matcher over model values) |
| `TheoryEngineModelBuilder`, each theory's `collectModelInfo` | `Model.lean` |

## The theories (`Telos/Solver/Theory/<theory>/`)

| cvc5 `src/theory/` | telos |
| --- | --- |
| `uf/equality_engine.cpp` | `Uf/EqualityEngine.lean`, `Uf/Lookup.lean` (its table of applications), `Uf/Explain.lean` (verified explanations) |
| `uf/eq_proof.cpp`, `uf/proof_equality_engine.cpp` | `Uf/EqProof.lean`, `Uf/EqPath.lean`, `Uf/EqProofCpc.lean`, and `EqBuild.lean` (above) |
| `uf/theory_uf.cpp` | `Uf/TheoryUf.lean` |
| `uf/distinct_extension.cpp` (lazy `distinct`, with `theory_uf.cpp`'s `notifyFact`, `postCheck` and `eqNotifyMerge`) | `Uf/DistinctState.lean`, `Uf/DistinctExtension.lean`, with `distinctLastCall` (`TheoryEngine.lean`) and the certificates `conflictOfDistinct`, `distinctModelCert`, `notDistinctElimProof` (`EqBuild.lean`) |
| `uf/cardinality_extension.cpp`, in small part: the bound literals (`STRAT_UF_CARD`) and a pigeonhole lemma on the first overflowing representatives, not regions, cliques, cardinality conflicts, splits, combined cardinality or symmetry breaking | `Uf/CardinalityExtension.lean`, with `ufCardCheck` (`CombinationEngine.lean`) and `ufCardDecision` (`Prop/PropEngine.lean`) |
| `bv/bitblast/` (incremental, over one AIG) | `Bv/BitBlast.lean` |
| `bv/bitblast/bitblast_proof_generator.cpp` (at proof export) | `Bv/BitBlastProof.lean` |
| `arith/delta_rational.h` | `Arith/DeltaRational.lean` |
| `arith/linear/theory_arith_private.cpp` | `Arith/Linear/TheoryArithPrivate.lean`, `Arith/Linear/State.lean` |
| `arith/linear/{constraint,partial_model,bound_counts}` | `Arith/Linear/Basic.lean` |
| `arith/linear/{matrix,tableau}` | `Arith/Linear/Matrix.lean` |
| `arith/linear/{simplex,dual_simplex,linear_equality,error_set}` | `Arith/Linear/Simplex.lean` |
| `arith/linear/dio_solver.cpp` | `Arith/Linear/DioSolver.lean` |
| `arith/linear/normal_form.cpp` | `Arith/Linear/NormalForm.lean` |
| proofs of the linear solver | `Arith/Linear/Cert.lean`, `Arith/Linear/LinCert.lean` |
| `arith/nl/nonlinear_extension.cpp`, `arith/nl/strategy.cpp` | `Arith/Nl/NonlinearExtension.lean` |
| `arith/nl/ext/ext_state.cpp` | `Arith/Nl/Ext/ExtState.lean` |
| `arith/nl/ext/monomial_check.cpp` | `Arith/Nl/Ext/MonomialCheck.lean` |
| `arith/nl/ext/monomial_bounds_check.cpp` | `Arith/Nl/Ext/MonomialBoundsCheck.lean` |
| `arith/nl/ext/tangent_plane_check.cpp` | `Arith/Nl/Ext/TangentPlaneCheck.lean` |
| `arith/nl/ext/factoring_check.cpp` | `Arith/Nl/Ext/FactoringCheck.lean` |
| `arith/nl/ext/flatten_monomial_check.cpp` | `Arith/Nl/Ext/FlattenMonomialCheck.lean` |
| `ext_theory.cpp` (as the nonlinear extension uses it) | `Arith/Nl/ExtTheory.lean` |
| `arith/nl/nl_model.cpp` | `Arith/Nl/NlModel.lean` |
| `arith/arith_msum.cpp`, `arith/nl/nl_monomial.cpp` | `Arith/Nl/Basic.lean` |
| `arrays/theory_arrays.cpp`, `arrays/array_info.cpp` | `Arrays/TheoryArrays.lean`, `Arrays/State.lean` |
| `datatypes/theory_datatypes.cpp` | `Datatypes/TheoryDatatypes.lean`, `Datatypes/State.lean` |
| `sets/theory_sets_private.cpp`, `sets/solver_state.cpp` | `Sets/TheorySetsPrivate.lean`, `Sets/State.lean` |
| `strings/theory_strings.cpp` | `Strings/TheoryStrings.lean`, `Strings/State.lean` |
| `strings/inference_manager.cpp`, `strings/skolem_cache.cpp`, `strings/theory_strings_utils.cpp` | `Strings/InferenceManager.lean` |
| `strings/base_solver.cpp` | `Strings/BaseSolver.lean` |
| `strings/core_solver.cpp`, `strings/normal_form.cpp` | `Strings/CoreSolver.lean` |
| `strings/extf_solver.cpp`, `strings/code_point_solver.cpp` | `Strings/ExtfSolver.lean` |
| `strings/regexp_solver.cpp` | `Strings/RegExpSolver.lean` |
| `TheoryStrings::postCheck`, `strings/strategy.cpp` | `Strings/PostCheck.lean` |
| `strings/theory_strings_preprocess.cpp` (`reduce`) | `Strings/Reduce.lean` |
| `strings/regexp_operation.cpp`, `strings/regexp_entail.cpp` | `Strings/RegexpOperation.lean` |
| the regular expressions of model values (telos's own) | `Strings/Regex.lean` |
| `strings/infer_proof_cons.cpp` | `Strings/InferProofCons.lean`, `Strings/InferProofSteps.lean` |
| `quantifiers_engine.cpp`, `quantifiers/theory_quantifiers.cpp` | `Quantifiers/QuantifiersEngine.lean`, `Quantifiers/State.lean` |
| `quantifiers/instantiate.cpp` | `Quantifiers/Instantiate.lean` |
| `quantifiers/alpha_equivalence.cpp` | `Quantifiers/AlphaEquivalence.lean` |
| `quantifiers/quant_conflict_find.cpp` | `Quantifiers/QuantConflictFind.lean` |
| `quantifiers/ematching/instantiation_engine.cpp`, `inst_match_generator*.cpp` | `Quantifiers/Ematching/InstantiationEngine.lean` |
| `quantifiers/ematching/{trigger,pattern_term_selector,trigger_database}.cpp` | `Quantifiers/Ematching/Trigger.lean` |
| `quantifiers/cegqi/` | `Quantifiers/Cegqi/InstStrategyCegqi.lean` |
| `quantifiers/inst_strategy_enumerative.cpp` | `Quantifiers/InstStrategyEnum.lean` |
| `quantifiers/quant_split.cpp` | `Quantifiers/QuantSplit.lean` |
| `quantifiers/inst_strategy_mbqi.cpp` | `Quantifiers/Mbqi.lean` |
| finite models of quantified UF (certificates) | `Quantifiers/FiniteModel.lean` |

Each theory's `LemmaProof.lean` (`Arrays/`, `Datatypes/`, `Sets/`, `Strings/`,
`Quantifiers/`, `Arith/Nl/`) proves the lemmas that the theory sends, with
what they share in `Theory/LemmaProof.lean` and `Theory/ProofStepBuffer.lean`.
cvc5 does this in each theory's proof generator.

## `src/prop/`, `src/decision/`, `src/expr/`, `src/util/` (`Telos/Solver/`)

| cvc5 | telos |
| --- | --- |
| `prop/prop_engine.cpp`, `prop/theory_proxy.cpp` | `Prop/PropEngine.lean` |
| `prop/cnf_stream.cpp`, `prop/proof_cnf_stream.cpp` | `Prop/CnfStream.lean` |
| the SAT refutation's proof (`prop/sat_proof_manager.cpp`'s role) | `Prop/SatProof.lean` |
| `prop/minisat/core/Solver.cc` | `Prop/Minisat/Minisat.lean` |
| `prop/minisat/core/SolverTypes.h`, `mtl/` | `Prop/Minisat/SolverTypes.lean` |
| DIMACS input, for testing the SAT solver (telos's own) | `Prop/Minisat/Dimacs.lean` |
| `decision/justification_strategy.cpp` | `Decision/JustificationStrategy.lean` |
| `util/random.cpp` | `Util/Random.lean` |
| `util/dense_map.h` | `Util/DenseMap.lean` |
| `expr/dtype.cpp`, `theory/datatypes/theory_datatypes_utils.cpp` | `Expr/DType.lean` |

The SAT layer (`Prop/Minisat/`) imports nothing else of telos
(`scripts/check/hygiene.sh`).

## Keeping it this way

`scripts/check/hygiene.sh` checks that:
- a hand-written module has at most 1500 lines (a few older ones are capped at
  their size); split a larger one along cvc5's classes;
- each module of `Telos/Solver/` says in its header what of cvc5 it ports, or
  that it has no cvc5 counterpart;
- a theory's folder imports, of the other theories, only `Uf/` (the equality
  engine) and the pairs the script lists.
- a module of a theory's folder is in that theory's namespace, as cvc5's
  `theory::strings`: `Telos/Solver/Theory/Strings/` is `Telos.Solver.Strings`
  (and below it: `Strings.InferProofCons`, `Strings.LemmaProof`). `Theory` and
  `Prop` are left out of the names (a type and a keyword); MiniSat is
  `Telos.Solver.Minisat`, the equality engine `Telos.Solver.Uf.EE`, the
  datatype utilities of `Expr/DType.lean` `Telos.Solver.DType`.

## telos's own layer (`Telos/Core/`)

`Telos/Core/` is what telos adds to cvc5: terms and their translation to
Logos's (`Node/`, cvc5's `src/expr/node.h` in part), the steps it certifies
by Logos's checker (`Step/`: `Certified`, and the static, semantic,
triangular and learned steps), fast native versions of Logos's programs,
proven equal to them (`Native/`), the template rules (`Template.lean`,
`Template/`), proof output (`Proof/`), and the helpers of one theory that
the steps share (`Theory/`). The independent checker lives in
`TelosTests/Check/`. It shares term operations with `ReaderCheck/`.

## Rewriting (`Telos/Rewriter/`)

| cvc5 | telos |
| --- | --- |
| `theory/rewriter.cpp`, `theory/theory_rewriter.h` | `Rewriter.lean` |
| `theory/<theory>/*_rewriter.cpp` | `Theory/<theory>.lean` |
| `theory/strings/arith_entail.cpp`, `strings_entail.cpp` | `Strings/ArithEntail.lean`, `Strings/StringsEntail.lean` |
| `SequencesRewriter` regex concatenation and membership by inclusion | `Strings/ReConcatMerge.lean`, `Strings/ReInclusion.lean` |
| RARE rewrites (`theory/*/rewrites`) | `Rules/` (`Generated.lean` is generated from Logos) |

Helpers of one theory that the proof steps also need are in
`Telos/Core/Theory/<theory>/`, for example `Arith/PolyNorm.lean` (`rewriter::Sum`, `addition.cpp`).

## Preprocessing (`Telos/Preprocess/`)

| cvc5 | telos |
| --- | --- |
| `smt/process_assertions.cpp` | `Preprocess.lean` |
| `preprocessing/assertion_pipeline.cpp` | `Pipeline.lean` |
| `preprocessing/passes/<pass>.cpp` | `Passes/<Pass>.lean` |
| `theory/booleans/circuit_propagator.cpp` | `CircuitPropagator.lean` |
| `theory/<theory>/` (`ppRewrite`, `ppStaticRewrite`) | `Theory/<Theory>Preprocess.lean`, `Theory/<Theory>StaticRewrite.lean` |
| `smt/set_defaults.cpp`, `theory/logic_info.cpp` | `Options.lean` |
