# Trusted base

Everything telos's correctness theorems rely on without a proof. Keep this
list current. For what the theorems state, see
[What telos proves](verification/README.md). telos has no `unsafe`, `@[extern]` or `implemented_by`:
`scripts/check/hygiene.sh` fails on any.

## The specification

These define what the theorems *mean*. A mistake here makes the theorems true of
the wrong thing, so review them as specifications, not as code.

- **Logos's specification**: the term datatype (`Cpc/LogosTerm.lean`), the
  translation `__eo_to_smt` (`Cpc/SmtTranslate.lean`), the SMT type checker
  `__smtx_typeof` (`Cpc/SmtTyping.lean`) and the model semantics
  (`Cpc/SmtModel.lean`, `Cpc/Spec.lean`). Logos commit pinned in `lakefile.toml`.
  The Eunoia programs compiled from `Cpc.eo` (`Cpc/Logos.lean`: the rules, the
  checker, `__eo_typeof`, `__eo_nil`) are not part of it; Logos proves the
  checker sound against this specification.
- **The meaning of telos's terms**: the translation of nodes and types to
  Logos terms (`Telos/Core/Node/ToEo.lean`, `TypeToEo.lean`), over the
  datatypes it translates (`Kind.lean`, `TypeNode.lean`, `SkolemId.lean`,
  `Node.lean`). It must match how cvc5 prints each term in CPC. Most of it is
  a table of each operator's CPC symbol and arity. Review these hand-written
  parts most closely: the nil terminators of n-ary operators such as `+` and
  `str.++` (`typedNilOfType`), skolems (each is the CPC term cvc5 prints, such
  as `(@purify t)`), and datatypes (which mirror Logos's constructor by
  constructor).
- **The statements of the theorems**: `Node.Equiv`, equivalence in Logos's
  semantics (`verification/TelosProofs/Core/Spec.lean`), and
  `Frontend.Script.satisfiability`, the satisfiability of a script's
  assertions (`verification/TelosProofs/Solver/Correct.lean`).

The translation and `Node.Equiv` use nothing from Logos beyond its
specification, not its checker or rules (`Cpc/Logos.lean`), and
`scripts/check/hygiene.sh` enforces this. Two kinds of code next to them add
nothing to the trusted base. The first is the type that each node caches
(`Node.fastTy`, by the typing rules of `KindTy.lean` and `TypeRules.lean`),
which is proven to be the Logos type of its translation (`Node.fastTy_sound`).
The second is the faster versions of Logos's functions that these files run
(`Native/SmtGen.lean`, `LogosNative.lean`), each proven equal to Logos's
definition (with the tactic of `CopyEq.lean`).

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
