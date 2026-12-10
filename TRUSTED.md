# Trusted base

Everything the rewriter's correctness theorem relies on without a proof. Keep this
list current: `scripts/check/hygiene.sh` fails on any `unsafe`, `@[extern]` or
`implemented_by` in a file not named below.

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
  with the datatype; `KindTy.lean` imports only Logos's specification, the
  operators' typing rules (`Telos/Core/Node/TypeRules.lean`, which also type
  CPC terms, `Node.termTyF`) and the translation of types (`TypeToEo.lean`).

## Not trusted

The rewriting logic itself is outside the trusted base: every rewrite is a CPC
step checked by Logos's checker, whose soundness Logos proves
(`Certified.equiv`). A bug in any of the following can make telos miss a
rewrite or differ from cvc5, but not return a non-equivalent node:

- the theory strategies (`Telos/Rewriter/Theory/`) and the driver's control flow;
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

The theory engine (`Telos/Solver/`: the equality engine, UF, the engine, and
the builder of certificates `Telos/Solver/Theory/EqBuild.lean`) is not trusted either. An `unsat`
answer stands only if its conflict is certified:
- by the verified explanation (`Telos/Solver/Theory/Uf/Explain.lean`), whose reasons
  must be closed input literals. Its soundness is proven
  (`EE.explainLitV_sound`) whatever the state of the equality engine, since it
  checks what it uses as it goes;
- or else by a certificate (`Telos/Solver/Theory/Uf/EqProof.lean`) whose assumptions are
  input literals and which the proven checker accepts. The certificate's
  theory reasoning (the theory of datatypes') is by CPC rule instances run
  through Logos's checker, as the rewriter's steps are (`EqProof.valid`).

Either way the answer is correct (`Telos.solve_unsat_correct`). A bug in the engine can make it answer `unknown`,
or differ from cvc5, but not answer `unsat` on a satisfiable input.

A `sat` answer stands only if its model (`Telos/Solver/Theory/Model.lean`), built
from the equality engine, satisfies the input assertions: telos evaluates them
in it. The model builder is not trusted; the evaluation is proven to be
Logos's, in a well-formed Logos model of the model (`Solver.satisfies_sound`),
so the answer is correct (`Telos.solve_sat_correct`). A bug in the engine or
the builder can make telos answer `unknown`, but not `sat` on an
unsatisfiable input.

## Tools

- The Lean 4 kernel, compiler and runtime (`leanprover/lean4:v4.36.0`).

## `unsafe` / `@[extern]` / `implemented_by` in this repository

- `Telos/Core/Profile.lean`: the profiling probe `Profile.time cat key f`, whose
  definition is `f ()`, is `implemented_by` an `unsafe` function that also reads
  the clock and records the time in a global table (`unsafeBaseIO`). The
  theorem is about the definition; the compiled rewriter runs the
  implementation, so this is trusted to return `f ()` on every path, which it
  does in four lines. Probes sit in untrusted code only (the checker call
  `applyCmds`, the driver, the matcher and the arithmetic strategy), never in
  the specification files above.

- Memoization by address, for inputs that share subterms (the terms of
  `let`s), which a plain recursion unfolds into an exponentially larger tree.
  Each function's definition is the plain recursion; the implementation
  remembers, by the address of a subterm (`ptrAddrUnsafe`), the result it
  computed for it, and is trusted to return the definition's result. That holds
  because the function is pure and the addresses are those of subterms of one
  argument, alive during the call. The cache is not kept across calls, except
  where noted.
  - `ReaderCheck/Logos.lean` (`telos-reader-check`, not part of telos):
    `nameConsts`, the renumbering of the declared constants of a parsed term
    (`nameConstsImpl`), and `nodeEq`, the equality of nodes that compares each
    pair of shared subterms once (`nodeEqImpl`).
  - `Telos/Core/Node/TermMemo.lean` provides `termAddr`, an opaque function
    giving a term's address. `Node.ofEoC` uses it to remember each subterm read
    outside binders during one read. `TermMemo.find?` checks equality with the
    retained term before reusing a result.
  - `Telos/Core/Node/NodeEq.lean` provides `Node.addr`, an opaque function
    giving a node's address. Caches of nodes that retain each node they index
    use it, as does `Node.decEqShared`, the compiled equality of nodes (by
    `@[csimp]`), which remembers the pairs of subterms found equal during one
    comparison. Both check equality with the retained nodes before reusing a
    result, so a wrong address costs time, not correctness.
  - `Telos/Core/Node/SortTyCache.lean` indexes translated datatype blocks by
    the address of the retained CPC declaration. It checks equality against
    the full declaration before reusing a block. The translation checker
    shares the cache across the commands of one proof.
  - `Telos/Core/Node/Shared.lean`: `Node.rebuild`, a bottom-up rebuild of a
    node (`castMixedArith`), whose implementation also returns equal results
    as one object in memory (`rebuildImpl`).
  - `Telos/Preprocess/Pipeline.lean`: `certAddr`, an opaque function giving a
    certificate's address, by which `certNodes` (the approximation of cvc5's
    node ids, `Pipeline.order`) visits a certificate the rewriter shares once.
    It only orders terms; no theorem depends on it.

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
