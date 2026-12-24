# Trusted base

This page lists everything that telos's correctness theorems rely on without a
proof. That means the definitions that say what the theorems mean, and the
tools that check and run them. It also lists the parts of telos that are *not*
trusted and explains why they need not be. For what the theorems state, see
[What telos proves](verification/README.md).

## The specification

These definitions say what the theorems *mean*. A mistake in them would make
the theorems true of the wrong thing. Review them as specifications, not as
code.

- **Logos's specification**: the term datatype (`Cpc/LogosTerm.lean`), the
  translation of terms to SMT terms, `__eo_to_smt` (`Cpc/SmtTranslate.lean`),
  the SMT type checker `__smtx_typeof` (`Cpc/SmtTyping.lean`) and the model
  semantics (`Cpc/SmtModel.lean`, `Cpc/Spec.lean`). The Logos commit is pinned
  in `lakefile.toml`. Logos's proof checker and rules (`Cpc/Logos.lean`,
  compiled from the CPC signature `Cpc.eo`) are not part of the specification,
  because Logos proves them sound against it.
- **The meaning of telos's terms**: the translation of telos's terms and types
  to Logos terms (`Telos/Core/Node/ToEo.lean`, `TypeToEo.lean`), together with
  the datatypes it translates (`Kind.lean`, `TypeNode.lean`, `SkolemId.lean`,
  `Node.lean`). The translation must match how cvc5 prints each term in CPC.
  Most of it is a table that gives each operator's CPC symbol and arity. The
  parts written by hand need the closest review:
  - the numbering of free constants (`constId` in `Node.lean`), shared with
    the printer and native comparisons of constant names.
  - the nil terminators of n-ary operators such as `+` and `str.++`
    (`typedNilOfType`);
  - skolems, each of which is the CPC term that cvc5 prints, such as
    `(@purify t)`;
  - datatypes, which mirror Logos's constructor by constructor.
- **The statements of the theorems**:
  - `Node.Equiv`, equivalence in Logos's semantics
    (`verification/TelosProofs/Core/Spec.lean`);
  - `Frontend.Script.satisfiability`, the satisfiability of a script's
    assertions (`verification/TelosProofs/Solver/Correct.lean`).

The translation and `Node.Equiv` use only Logos's specification. In
particular, they do not use Logos's checker or rules, and a check in CI
(`scripts/check/hygiene.sh`) enforces this. Some code next to the
specification is proven correct, so it adds nothing to the trusted base:

- the native sort checks stored in `TypeNode.lean`. The theorem
  `TypeNode.valid_sound` in `verification/TelosProofs/Core/Node/CheckedSort.lean`
  proves that a successful check gives a valid translation, including for
  mutually recursive datatypes.
- the type stored in each node (`Node.checkType` in `Node.lean`, using the
  rules in `CheckedRules.lean`). `Node.checkedType_sound` proves that a type it
  returns is the Logos type of the node's translation.
- the on-demand typing query (`Node.fastTy` in `SmtTypeFast.lean`, using the rules
  in `KindTy.lean` and `TypeRules.lean`). Whenever it returns a type,
  `Node.fastTy_sound` proves it is the Logos type of the node's translation.
- faster versions of Logos's functions that these files run
  (`Native/SmtGen.lean`, `LogosNative.lean`), each proven equal to Logos's
  definition.

## Not trusted

The rewriter, the preprocessor and the solver are outside the trusted base. A
bug in any of them can make telos miss a rewrite, answer `unknown` or differ
from cvc5. It cannot make telos return a term that is not equivalent, or give
a wrong `sat` or `unsat`. Each result is checked at run time by code that is
proven sound.

**Rewriting and preprocessing.** Every rewrite is a chain of certified steps
(`Telos/Core/Step/`). telos takes a step only if a run-time check passes, and
that check is proven to imply equivalence (`Certified.equiv`). The two
kinds of basic step are

- **Static** (`Certified.static`): telos checks a side condition on its own
  terms. A theorem proves once that the condition implies that Logos's
  checker accepts the step (`StaticProc.provesEq`). No checker runs. The CPC
  proof is built only when a proof is printed.
- **Semantic** (`Certified.semantic`): telos checks a side condition. A
  theorem proves once that the condition implies that the step preserves
  equivalence in Logos's semantics (`SemProc.equiv`). No CPC proof is
  involved unless a proof is printed.

The ways of combining steps, such as congruence, substitution and rules with
premises, are proven once in the same way. So none of the following is
trusted:

- the theories' rewriting strategies (`Telos/Rewriter/Theory/`) and the
  rewriter's control flow;
- the preprocessing passes (`Telos/Preprocess/`);
- the table of CPC rewrite rules (`Telos/Rewriter/Rules/Generated.lean`), the
  script that generates it (`scripts/gen/rules.py`) and the matcher
  (`Telos/Rewriter/Rules/Match.lean`);
- the term order (`Order.lean`) and the printer (`Print.lean`).

The reader comparison and tests translate Logos terms back to nodes
(`ReaderCheck/Node/OfEo.lean`). The independent checker in
`TelosTests/Check/` replays CPC steps with a dispatcher proved equivalent to
Logos's (`TelosTests/Native/Rules.lean`). These checks run outside the solver.

**Solving.** None of the solver is trusted. This covers the SAT solver and
the CNF conversion (`Telos/Solver/Prop/`), the equality engine, the theory
solvers, the model builder, and the code that builds certificates
(`Telos/Solver/Theory/EqBuild.lean`).

- **`unsat`** stands only if a certificate of the refutation passes a proven
  checker (`Telos/Solver/Prop/SatProof.lean`, `Cert.check_sound`). Each clause
  that the SAT solver learned must follow from the clauses before it by unit
  propagation. Each theory conflict or lemma must be certified in one of
  three ways:
  - by an explanation from input literals that a proven procedure recomputes
    (`Telos/Solver/Theory/Uf/Explain.lean`, `EE.explainLitV_sound`). The
    procedure checks each fact it uses, so it is sound whatever state the
    equality engine is in;
  - by a linear arithmetic certificate
    (`Telos/Solver/Theory/Arith/Linear/LinCert.lean`): Farkas combinations,
    case splits and cuts, checked on telos's terms;
  - by an equality proof from input literals
    (`Telos/Solver/Theory/Uf/EqProof.lean`), whose theory steps are of the
    three kinds above.
- **`sat`** stands only if telos's model (`Telos/Solver/Theory/Model.lean`)
  satisfies the input assertions. telos evaluates them in the model with an
  evaluator proven to agree with Logos's evaluation in a well-formed Logos
  model (`Solver.satisfies_sound`).

**Reading and printing.** The theorems are about telos's terms (`Node`). The
code that turns text into terms, and terms into text, is not covered:

- **The SMT-LIB front end** (`Telos/Frontend/Script.lean`, `Simplify.lean`)
  and its reader of terms (`Telos/Frontend/Elab.lean`). The reader uses a
  table of CPC's symbols (`SmtOpsGen.lean`) that is generated from Logos's
  parser. The front end is not verified. A separate tool,
  `telos-reader-check` (`ReaderCheck/`), tests it against Logos's parser. A
  reading bug can make telos work on a different term from the one written,
  but the result is still correct for the term telos read.
- **Proof output** (`Telos/Core/Proof/`, `Telos/Core/RuleNames.lean`,
  `Telos/Preprocess/ProofExt.lean`, `Telos/Solver/Theory/Uf/EqProofCpc.lean`).
  Printed proofs are meant for external checkers such as Ethos or Kairos.
  By default telos exports the rendered commands directly. With
  `--check-proof`, the CLI runs the standalone Kairos executable on each
  proof and requires its `correct` verdict before export. This optional
  check is separate from the verified checks on native certificates.

**Input text checked by Noesis.** The [separate Noesis theorems](verification/README.md#what-noesis-proves-about-the-input-text)
state their conclusions in [Noesis's specification of SMT-LIB](https://github.com/ajreynol/noesis/blob/f924cec439dd9abf4d5df85d82e64471eb0a6bf4/docs/frontend.md#10-what-has-to-be-trusted).
Its grammar and its semantics for Booleans and integers define what the
text means. A bug in telos's reader or `Node.toEo` can cause the comparison
to fail. Neither has to be trusted to interpret the text. Applying the
results to a file also relies on correct UTF-8 decoding.

## Tools

- The Lean 4 kernel, compiler, runtime and core library
  (`leanprover/lean4:v4.36.0`). The kernel checks the proofs. The compiler and
  the runtime matter for running telos, as the next section explains.
- The Logos CI run that built Logos's published proofs, which the build of
  the theorems downloads (`scripts/fetch-logos-build.sh`). Lean does not
  recheck the proofs of imported modules. Building Logos's proofs locally
  removes this.

## From the theorems to the executable

The theorems are about Lean definitions, but what runs is their compiled code.
Lean lets a definition carry a separate implementation that the compiler uses
instead (`unsafe`, `implemented_by`, `@[extern]`). That code can differ from
what the theorems are about, even if the compiler is correct. telos declares
no such implementation, and a check in CI (`scripts/check/hygiene.sh`)
rejects any. The executable still relies on a few that Lean itself provides:

- **Addresses of objects.** telos's terms share subterms in memory. Caches
  keyed by address avoid visiting a shared subterm once for each path to it.
  telos uses addresses only through two functions of Lean's core library,
  each of which requires a proof that the result does not depend on the
  address:
  - `withPtrEq` (through `withPtrEqDecEq`), an equality test that succeeds
    immediately for objects that are the same in memory;
  - `withPtrAddr`, which passes an object's address to a function proven to
    give the same result for any address. It is used only in
    `Telos/Core/PtrMemo.lean`. Those caches store each result together with a
    proof that it is the function's result, and they hide their contents
    (`Squash`). A wrong address could cost time, but it could not change a
    result.

  Where a cached result carries no such proof (`Node.ofEo`, `Node.rebuild`,
  the order of created nodes), telos keys the cache by hash and then compares
  for equality.
- **Computed fields** (`Telos/Core/Node/Node.lean`, `TypeNode.lean`): the hash
  and the type that each node stores. Lean generates their implementation,
  which stores the value in the object, as an `implemented_by`.
- **Lean's data structures and numbers**, such as arrays, hash maps, and `Nat`
  and `Int` (by GMP), which Lean's runtime implements.

Anyone who uses `native_decide` to check in Lean that telos answers `unsat`,
as [Hermeneia](https://github.com/ajreynol/hermeneia) does, trusts all of the
above inside the resulting proof.

telos's profiling code needs `unsafe` to time pure code. It is in
`profiling/`, which is not part of telos, and it is built only into a separate
executable for measurements (`scripts/build-profile.sh`).

## Axioms

The proofs contain no `sorry` and declare no `axiom`. The only axioms they use
are Lean's standard `propext`, `Classical.choice` and `Quot.sound`. The
build checks this and fails otherwise
([axiom audit](verification/TelosProofs/Axioms.lean)). In particular, no
theorem relies on `native_decide`, whose auxiliary axioms would trust the Lean
compiler in addition to the kernel. Logos's proofs at the pinned commit do not
rely on it either.

The theorems use a few of Logos's theorems, restated in one place
([`LogosFacts`](verification/TelosProofs/Core/LogosFacts.lean)) and proven from
Logos's proofs in [`TelosFull`](verification/TelosFull/Main.lean).

On every push, [CI](.github/workflows/ci.yml) checks the solver's answers on
its regressions and checks the printed proofs with Ethos. Run manually, it also
builds the theorems and checks the printed refutations with
Kairos, a separate checker that telos's theorems do not depend on.
