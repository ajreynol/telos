# Trusted base

Everything the rewriter's correctness theorem relies on without a proof. Keep this
list current. telos has no `unsafe`, `@[extern]` or `implemented_by`:
`scripts/check/hygiene.sh` fails on any.

## The specification

These define what the theorem *means*. A mistake here makes the theorem true of
the wrong thing, so review them as specifications, not as code.

- The Logos specification: the term datatype (`Cpc/LogosTerm.lean`), the
  translation `__eo_to_smt` (`Cpc/SmtTranslate.lean`), the SMT type checker
  `__smtx_typeof` (`Cpc/SmtTyping.lean`) and the model semantics
  (`Cpc/SmtModel.lean`, `Cpc/Spec.lean`). Logos commit pinned in `lakefile.toml`.
  The Eunoia programs compiled from `Cpc.eo` (`Cpc/Logos.lean`: the rules, the
  checker, `__eo_typeof`, `__eo_nil`) are not part of it; Logos proves the
  checker sound against this specification.
- `Telos/Core/Node/ToEo.lean`: the translation of `Node` to Logos terms. It assigns
  every node its meaning, so it must match how cvc5 prints that node in CPC. The
  per-operator part is a table (`Kind.eoShape`, `indexedEoShape`, `nodeEoShape`)
  giving each operator's CPC head symbol and arity. A declared constant
  (`Node.var`) is a `Term.UConst`, numbered by its name (`constId`, injective),
  and a bound variable a `Term.Var`. A skolem (`Node.skolem id cacheVals`, with
`SkolemId` in `Telos/Core/Node/SkolemId.lean`) is the CPC term cvc5 prints for
it, its identifier's operator applied to its cache values (`SkolemId.eoShape`):
`(@purify t)`, or `@int_div_by_zero`, which is a function, applied with
`APPLY_UF`. The nil terminator of
  `+`, `*`, the bit-vector operators, `str.++` and `distinct` depends on the type
  of the elements; it is a hand-written table (`typedNilOfType`) over the SMT
  type of the first element, given by `__smtx_typeof`. Datatype types
  (`TypeNode.datatype`, with its block `DtDecl`; translated in `TypeToEo.lean`) mirror Logos's
  `Term.DatatypeType` constructor by constructor; constructors and selectors are
  the constants `Const.dtCons` and `Const.dtSel` (`Term.DtCons`, `Term.DtSel`),
  applied as spines (`nodeEoShape`). Their names are only printed, and are not
  part of the specification. `ToEo.lean` does not
  import `Cpc/Logos.lean` (`scripts/check/hygiene.sh` checks this for every
  specification file).
- `Telos/Core/Node/TypeToEo.lean`: the translation of types (`TypeNode.toEo`, with
  the datatype blocks), part of the translation of `ToEo.lean`. It comes before
  `Node` so that the type each node keeps can be that of its type's translation
  (`smtTyOf`, `Telos/Core/Node/KindTy.lean`).
- `verification/TelosProofs/Core/Spec.lean`: the definition of `Node.Equiv`.
- `verification/TelosProofs/Solver/Correct.lean`: the definition of
  `Frontend.Script.satisfiability`, what the solver's theorems state of a
  script: Logos's `eo_satisfiability` of the conjunction of its assertions
  (`Preprocess.inputNode`), translated by `Node.toEo`. The assertions are read
  by `Frontend.inputAssertions` (front end, not verified: see below).
- `Telos/Core/Node/Node.lean` keeps in each node its SMT type (`Node.fastTy`, a
  computed field, by the rules of `Telos/Core/Node/KindTy.lean`), as it keeps
  its hash. It is a cache, not part of a node's meaning: `Node.fastTy_sound`
  (`Telos/Core/Node/SmtTypeFast.lean`) proves it is `__smtx_typeof` of the
  node's translation. It sits here only because a computed field is declared
  with the datatype; `KindTy.lean` uses the operators' typing rules
  (`Telos/Core/Node/TypeRules.lean`, which also type CPC terms, `Node.termTyF`)
  and the translation of types (`TypeToEo.lean`). These import the proven
  compiler replacements in `Native/SmtGen.lean` and `LogosNative.lean`, so
  their compiled code uses telos's typing, translation, equalities and
  primitives. The replacements are proved equal to Logos's specification;
  they add no trusted facts and do not change the translation's meaning.
  `scripts/check/hygiene.sh` also audits those helpers and their proof tactic
  (`CopyEq.lean`), keeping the whole layer independent of `Cpc/Logos.lean`.
  `TypeNode.lean` imports the same replacements for its cached sort metadata.

## Not trusted

The rewriting logic itself is outside the trusted base. Every rewrite is a
chain of `Certified` steps, each taken only if a check that is proven sound
holds at run time (`Certified.equiv`). A step is of one of three kinds
(`Telos/Core/Step/`):

- a replayed CPC step (`Certified.step`). telos translates the step's command
  list to Logos terms, runs the CPC checker on it and compares the fact it
  proves with the rewrite. Logos proves the checker sound. What runs is
  telos's compiled copy of it (`Telos/Core/Native/Rules.lean`), proven equal
  to Logos's; this is still proof checking at run time;
- a static step (`Certified.static`, `StaticProc`). telos decides a side
  condition on nodes, proven once to imply that the checker accepts the step's
  CPC commands (`StaticProc.provesEq`). The checker does not run; the commands
  are built only to print a proof;
- a semantic step (`Certified.semantic`, `SemProc`). telos decides a side
  condition on nodes, proven once to imply that the step preserves equivalence
  in Logos's semantics (`SemProc.equiv`). No CPC proof is involved; proof
  output builds one when a proof is asked for.

The steps that combine certified rewrites (congruence, substitution, rules
with premises) are proven once in the same way. A bug in any of the following
can make telos miss a rewrite or differ from cvc5, but not return a
non-equivalent node:

- the theory strategies (`Telos/Rewriter/Theory/`) and the driver's control flow;
- the preprocessing passes (`Telos/Preprocess/`), whose steps are of the same
  kinds (`preprocess_correct`);
- the generated rule table (`Telos/Rewriter/Rules/Generated.lean`), its generator
  (`scripts/gen/rules.py`) and the matcher (`Telos/Rewriter/Rules/Match.lean`);
- `Node.ofEo` (`Telos/Core/Node/OfEo.lean`), the term order (`Telos/Core/Node/Order.lean`)
  and the printer (`Telos/Core/Node/Print.lean`).

The theorem is about `Node`s. The following turn text into nodes and nodes into
text, and are not covered by it:

- the SMT-LIB front end (`Telos/Frontend/Script.lean`, `Simplify.lean`), its reader
  of terms (`Telos/Frontend/Elab.lean`, with the table of CPC's symbols
  `SmtOpsGen.lean`, generated from Logos's parser by `scripts/gen/smt-ops.py`).
  It is unverified; `telos-reader-check` (`ReaderCheck/`, not part of telos)
  tests it against Logos's parser. A parsing bug can make telos rewrite a different term than the one
  written; the result is still equivalent to the term telos read.
- proof output (`Telos/Core/Proof/`, `Telos/Core/RuleNames.lean`,
  `Telos/Preprocess/ProofExt.lean`, `Telos/Solver/Theory/Uf/EqProofCpc.lean`). A rewriter
  proof is checked by Logos's checker before it is printed; a preprocessing
  proof only with `--check-proof`; a refutation of the theory engine never.
  Each is meant to be checked by its reader (Ethos or Logos).

The solver (`Telos/Solver/`) is not trusted either: the SAT solver and the CNF
stream (`Telos/Solver/Prop/`), the equality engine, the theories, and the
builder of certificates (`Telos/Solver/Theory/EqBuild.lean`). An `unsat`
answer stands only if the certificate of its refutation passes a proven check
(`Telos/Solver/Prop/SatProof.lean`, `Cert.check_sound`): each clause the SAT
solver learned follows by unit propagation from the clauses before it, and
each theory conflict or lemma is certified:
- by the verified explanation (`Telos/Solver/Theory/Uf/Explain.lean`), whose reasons
  must be closed input literals. Its soundness is proven
  (`EE.explainLitV_sound`) whatever the state of the equality engine, since it
  checks what it uses as it goes;
- by a certificate of linear arithmetic
  (`Telos/Solver/Theory/Arith/Linear/LinCert.lean`): Farkas combinations, case
  splits and cuts, checked on nodes;
- or else by a certificate (`Telos/Solver/Theory/Uf/EqProof.lean`) whose assumptions are
  input literals and which the proven checker accepts. Its theory reasoning
  is by steps of the three kinds above: static steps on nodes
  (`EqProof.staticT`), certified rewrites, and CPC proofs replayed through
  the checker (`EqProof.valid`).

In every case the answer is correct (`Telos.solve_unsat_correct`). A bug in the solver can make it answer `unknown`,
or differ from cvc5, but not answer `unsat` on a satisfiable input.

A `sat` answer stands only if its model (`Telos/Solver/Theory/Model.lean`), built
from the equality engine, satisfies the input assertions: telos evaluates them
in it. The model builder is not trusted; the evaluation is proven to be
Logos's, in a well-formed Logos model of the model (`Solver.satisfies_sound`),
so the answer is correct (`Telos.solve_sat_correct`). A bug in the engine or
the builder can make telos answer `unknown`, but not `sat` on an
unsatisfiable input.

## Tools

- The Lean 4 kernel, compiler, runtime and core library
  (`leanprover/lean4:v4.36.0`). See the next section for what running compiled code adds.

## From the theorems to the executable

The theorems are about Lean definitions; what runs is their compiled code. A
definition with an `unsafe` implementation (`implemented_by`, `@[extern]`) can run
code that differs from what the theorems are about, even if the Lean compiler is
correct. telos declares no such implementation. The executable still uses some of
Lean's own:

- **Addresses of objects.** Terms share subterms in memory, and caches by address
  avoid visiting a shared subterm once per path to it. telos uses addresses only
  through two functions of Lean's core library, each of which demands a proof that
  the result does not depend on the address:
  - `withPtrEq` (through `withPtrEqDecEq`): equality that is immediate for objects
    that are the same in memory;
  - `withPtrAddr`: the address of an object, given to a function proven to have one
    result whatever the address is. It is used only in `Telos/Core/PtrMemo.lean`,
    whose caches keep each result with the proof that it is the function's, and
    hide their contents (`Squash`). A wrong address could cost time, not change a
    result.

  Caches of functions whose results carry no such proof (`Node.ofEo`,
  `Node.rebuild`, the order of created nodes) use hashes instead: the hash each
  node stores, or `Node.termHash` for CPC terms, followed by equality.
- **Computed fields** (`Telos/Core/Node/Node.lean`, `TypeNode.lean`): the hash and
  the type that each node keeps. Lean generates their implementation, which stores
  the value in the object, as `implemented_by`.
- **Lean's data structures and numbers** (arrays, hash maps, `Nat` and `Int` by
  GMP), which its runtime implements.

Whoever checks with `native_decide` that telos answers `unsat`, as Hermeneia does,
trusts all of the above inside a Lean proof.

`Profile.time` (`Telos/Core/Profile.lean`) does nothing in telos. Timing pure code
takes `unsafe` code, which is in `profiling/Profile.lean` and is built only by
`scripts/build-profile.sh`, into a separate executable for measurements.

## Axioms

The development contains no `sorry` or declared `axiom`. The default verification
build proves theorems such as `Telos.rewrite_correct_of_logos` with the Logos
theorems they need supplied as `[LogosFacts]`. `TelosFull` supplies that instance
from Logos's published proofs and proves unconditional theorems such as
`Telos.rewrite_correct`. Both builds audit the resulting theorems for
`propext`, `Classical.choice` and `Quot.sound` as the only axioms.
[`LogosFacts`](verification/TelosProofs/Core/LogosFacts.lean) ·
[`TelosFull`](verification/TelosFull/Main.lean) ·
[Axiom audit](verification/TelosProofs/Axioms.lean)

Push and pull-request CI checks the level 0 solver answers. Manual CI runs
Lean verification, reports whether the pinned Logos proof build was available
for `TelosFull`, and separately checks the bundled printed CPC refutations with
standalone Logos. [CI workflow](.github/workflows/ci.yml) · [Proof build fetcher](scripts/fetch-logos-build.sh)

In particular, no theorem relies on `native_decide`, whose auxiliary axioms
would trust the Lean compiler in addition to the kernel. Logos's proofs used it
when this was first written (trusting it was decided on 2026-11-12); at the
pinned commit they do not.
