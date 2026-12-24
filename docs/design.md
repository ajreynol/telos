# Design

telos ports cvc5's rewriter, preprocessor and SMT solver to Lean 4. It uses
cvc5's strategies to propose results and verified procedures to check them.
Logos defines the semantics used in the proofs. The [roadmap](#roadmap)
focuses on checking results entirely on telos nodes during solving.

## Scope: cvc5's safe mode

telos targets [single-query scripts](../README.md#scope) accepted by the
[pinned cvc5](../cvc5.toml) with `--safe-mode=safe`. Coverage is partial.
The target includes Booleans, uninterpreted functions and sorts, linear and
nonlinear arithmetic, bit-vectors, arrays, strings, sequences, regular
expressions, finite sets, inductive datatypes, tuples and quantifiers.

Safe mode excludes the following features from the port.

| Area | Outside scope |
| --- | --- |
| Theories | Floating point, bags, separation logic and finite fields |
| Functions and sorts | Higher-order logic, lambdas and cardinality constraints |
| Datatypes | `match`, nullables and codatatypes |
| Arithmetic | Transcendentals, `^`, `iand`, `int.pow2`, `int.log2` and `sqrt` |
| Sets | Cardinality, relations, complement, universe and operators that take functions |
| Arrays | Constant arrays (`store_all`) |

Safe mode also disables quantifier variable elimination by entailed equalities
for string equations and certain bit-vector concatenations. The differential
fuzzer passes `--no-var-ent-eq-elim-quant` explicitly because its diagnostic
options require running cvc5 outside safe mode.

## Architecture

The [front end](../Telos/Frontend/README.md) reads SMT-LIB directly into
`Node` values. A script can request a rewrite, inspect preprocessed assertions
or run the solver. All three paths share the same [core](../Telos/Core/README.md).

1. The [rewriter](../Telos/Rewriter/README.md) applies a theory's pre-rewrite
   strategy, rewrites children and applies the post-rewrite strategy. It
   caches certified results. The [rule generator](../scripts/gen/rules.py)
   extracts patterns from the pinned CPC signature. The strategy decides
   which rule to try and the matcher supplies arguments and premises.
2. The [preprocessor](../Telos/Preprocess/README.md) treats the assertions as
   one conjunction. Each pass supplies a certificate that its output is
   equivalent to its input. This lets a pass use facts from other assertions.
3. The [solver](../Telos/Solver/README.md) combines SAT search with theory
   solvers. An `unsat` answer requires a checked refutation. A `sat` answer
   requires a model that satisfies the original assertions. If search
   exhausts its budget or the result cannot be certified, telos can return
   `unknown`.

See the [cvc5 source map](cvc5-map.md) for the corresponding implementations
and the [development guide](development.md) for build and import boundaries.

### Certified steps

A strategy can miss a rewrite or choose a different normal form from cvc5.
Only a [certified step](../Telos/Core/Step/Certified.lean) can change the
result. The same checks apply whether or not the user requests a CPC proof.

| Step | Runtime check | What Lean proves |
| --- | --- | --- |
| Static | Test a condition on nodes | The condition implies that the CPC checker accepts the step |
| Semantic | Test a condition on nodes | The condition implies equivalence in Logos's semantics |

A rule without a native justification declines the rewrite. The
[emitter](../Telos/Core/Proof/Emit.lean) uses nodes, sorts and operand lists
to reconstruct steps when a proof is requested. The
[static command lists](../Telos/Core/Step/StaticCommands.lean) specify
the steps for verification. [Tests](../TelosTests/ProofCheck.lean)
independently check the emitted steps against the exact equation.
[Writing a theory rewriter](theory-rewriters.md) covers how to implement
and verify these steps.

### Correctness and testing

[`Node.toEo`](../Telos/Core/Node/ToEo.lean) gives each node its meaning as a
Logos term. Two nodes are equivalent when their equality is well typed and
holds in every well-formed model. The translation is part of the
[trusted base](../TRUSTED.md).

The [four correctness theorems](../verification/README.md#the-theorems)
cover equivalence for rewriting and preprocessing and the meaning of
`sat` and `unsat`. They apply to the assertions as telos read them. Reading
and printing are [not part of the theorems](../TRUSTED.md#not-part-of-the-theorems).
Tests compare them with Logos's reader, cvc5 and independent CPC checkers.

[Differential fuzzing](../scripts/README.md#differential-fuzzing) tests
agreement with cvc5. It compares normal forms, accounts for differences in
term order and checks for semantic disagreements. The
[testbed](../test/README.md) tracks solver coverage.

## Roadmap

The solver, rewriter and preprocessor should use native terms and types
throughout ordinary execution, from reading assertions through checking
models and refutations. No path, including a fallback, should construct
`Eo.Term`, `Smtm.SmtTerm` or `Smtm.SmtType`. Logos can remain a dependency
for other services, verification and explicit CPC export. This requirement
also applies to local copies of Logos functions.

### Build dependencies

Follow the imports from `Main.lean` to identify executable code. No module
in that graph may import `Cpc`, `Logos`, the verification project, `TelosTests`
or `ReaderCheck`. CI [checks the imports](../scripts/test-inventory.py) and
builds the same entry point with [standalone.toml](../standalone.toml) in
a fresh checkout without the Logos package.

The matcher and proof printer use [`RuleId`](../Telos/Core/RuleNames.lean).
The rule generator reads the pinned CPC signature and emits the labels,
their printed names and a [conversion to `Eo.CRule`](../Telos/Core/Step/RuleToCpc.lean)
for verification and tests. Keep the choice of labels in
[Step/Rule](../Telos/Core/Step/Rule.lean) or the generated
[template mappings](../Telos/Core/Template/RuleIds.lean).
The node evaluator calls [literal operations](../Telos/Core/Native/Primitives.lean)
directly. The checker imports the proofs that these operations agree with Logos.

Tests and verification share the node and sort translations (`ToEo`, `TypeToEo`),
SMT typing rules and lemmas (`TypeRules`, `SmtGen`, `SmtTypeFast`) and CPC command
specifications (`StaticCommands`). They import these modules explicitly.
The default Lake configuration can still build them as part of Core.

The rewriter instantiates [template patterns](../Telos/Core/Template/Pattern.lean)
as nodes. Their [CPC interpretation](../verification/TelosProofs/Core/Template/Pattern.lean)
lives with the generated proofs. Proof export and verification share
`TRule.tyArgsWith` to insert type arguments in the same positions.

Run `lake env lean --run scripts/LogosImports.lean --files` after building
`Telos`. Each column counts modules in the import closure of `Telos`.
A direct import names a Logos module. A direct reference names a Logos
constant in the type or body of a declaration, including proofs. An import
path can pass through shared modules without any such reference in the
caller. These counts overlap.

`TypeNode` and `Node` contain only Telos data. Constructing a node computes
its hash, two flags used for term ordering, and its native type
(`Node.checkType`). It performs no CPC translation or SMT typing. Quantifier scopes identify variables by name
and native sort. Strategies can ask `Node.typeHint` for a native sort on
well-typed input. A hint cannot certify a rewrite.

### Checking terms

[`Node.checkedType`](../Telos/Core/Node/CheckedType.lean) returns a Telos
`TypeNode` when it can establish the type. It checks declarations, operands,
indices and binder structure directly on nodes. A malformed or unsupported
term returns `none`. The caller must handle this result. The checker has no
translation fallback. In particular, two failed checks do not establish
that two operands have the same type.

The frontend, preprocessing passes, rewrite rules and solver certificates
use these checks. Each `TypeNode` stores its native validity bit. The first
sort constructed from a datatype block checks the block's field types,
scope and productivity. All sorts in the block share the resulting set of
valid names and check their own membership. Each `Node` likewise stores its
checked type, computed from those of its children when the node is built
([`CheckedRules.lean`](../Telos/Core/Node/CheckedRules.lean)). So a query
takes constant time, and no caller needs a cache of types.

[`Node.checkedType_sound`](../verification/TelosProofs/Core/Node/CheckedTypeSound.lean)
proves that every successful result agrees with the SMT type of the
translated node. This is a one-way guarantee. The proof uses the existing
typing lemmas in [`SmtTypeFast.lean`](../Telos/Core/Node/SmtTypeFast.lean).
Their SMT types and the interpretation `TypeNode.asTy` do not enter the
native check.

The [certificate interface](../Telos/Core/Step/Certified.lean) carries
evidence that the native checks succeeded. The
[verification proof](../verification/TelosProofs/Core/Step/Certified.lean)
converts this evidence to the typing facts required for equivalence.
`Node.vars` lives with the [shared node traversals](../Telos/Core/Node/Shared.lean).
The rewriter can use it without importing the inverse translation in `OfEo`.

### Remaining runtime dependencies

The [compiled inventory](../scripts/logos-runtime.py) counts named
references after Lean erases proofs. It also follows named references
from `Main` to uses of Logos terms and types, including constructors.
The latter check distinguishes rule and operator identifiers from terms.
It cannot resolve calls through arbitrary function values.

| Compiled code | Target | Sites |
| --- | --- | ---: |
| Rewriting, preprocessing, solving, frontend and proof export | Logos functions | 0 |
| Same callers | CPC replay helpers | 0 |
| Named paths from `Main` | Logos terms or types | 0 |

The rewriter uses `rewriteByNodes` for RARE rules. [Proof export](../Telos/Rewriter/Rules/Emit.lean)
can reconstruct the arguments and premise references for a matched rule.
It never runs the rule to discover its result.

The [shared printer](../Telos/Core/Proof/Shared.lean) collects declarations
and names repeated closed subterms directly on the Telos node graph.
[Proof syntax](../Telos/Core/Proof/Eunoia.lean) uses `Kind.smtLibName`,
`SkolemId.name` and the reader's sort and datatype names. Steps still
carry CPC rule identifiers. Rendering a proof builds no Logos terms or SMT
types. The [reference printer](../ReaderCheck/Eunoia.lean) and the
[test translation of proof arguments](../TelosTests/ProofCheck.lean)
serve only the reader comparison and tests.

The CLI exports the rendered commands directly. With `--check-proof`,
it passes those commands to the standalone Kairos checker before releasing
each proof. Kairos is proven to accept only refutations that Logos accepts,
and is not part of telos or of its proofs. The [test checker](../TelosTests/PrintedProof.lean)
proves that its cached verdict agrees with Logos. CI also checks exported
proofs independently with Ethos.

The [model](../Telos/Solver/Theory/ModelValue.lean) uses Telos sorts for
constants, auxiliary symbols, function tables and aggregate values. A
function and its nested tables share validated sorts. Quantifier environments
and witness search use the binder's declared sort. `MVal.sort?` checks the
component sorts of sets, sequences and arrays and the constructor fields
and arity of datatypes and tuples. The value definitions, evaluator,
sequence operations, finite-domain checking and MBQI queries build with
Lean, Std and native Telos modules alone. Model construction also imports
the equality engine. The script reader and model printer use
[Telos S-expressions](../Telos/Core/Sexp.lean). The independent reader
comparison converts them to Logos syntax in
[ReaderCheck](../ReaderCheck/Logos.lean).

The [soundness proof](../verification/TelosProofs/Solver/Theory/Model.lean)
interprets these keys and values in Logos. The SMT types and datatype
declarations, including `MVal.ty`, live on the verification side of this
boundary. Model lookup uses the input names of constants and binders.
Auxiliary functions have distinct `ModelSymbol` keys. Only the soundness
proof encodes these as Logos names. The proof also establishes that MBQI's
binder positions give distinct query constants.

The [baseline](../scripts/logos-runtime-baseline.json) counts
all compiled declarations that handle Logos terms, types or identifiers by
area, including helpers used only by verification. It tracks paths from
`Main` separately.
The stricter `--check-no-spec` check also counts calls to functions defined
in telos's own specification files, including ordinary node operations.

### Next steps

1. Separate the remaining CPC names and verification specifications from
   the solver.
2. Extend native rules where unsupported inputs now cause a missed rewrite.

Run `python3 scripts/logos-runtime.py --scope all --files --symbols` for
static references after proof erasure. CI checks the baseline with
`--check-baseline`. Record reductions with `--update-baseline`.

## Working conventions

- Keep commits small. Build both projects and run `scripts/check/hygiene.sh`.
- Never weaken a theorem to make a proof go through. If an obligation fails,
  stop and report it.
- When a Logos theorem is awkward to use, write a local adapter lemma and
  flag it for upstream. Leave the pinned Logos checkout unchanged.
