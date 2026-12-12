# telos

An **experimental port** of [cvc5](https://github.com/cvc5/cvc5) to Lean 4:
its rewriter, preprocessing passes and theory engine (with its SAT solver). It
is an SMT solver whose `sat` and `unsat` answers are proven correct with
respect to a specification, the semantics of
[Logos](https://github.com/cvc5/logos).
It covers the single-query scripts that cvc5 accepts in its safe mode (see
*Scope*).

> **telos is not the successor of cvc5.** It is currently an experimental port,
> and covers only a part of cvc5.

Four theorems, checked by Lean's kernel, state what telos guarantees:

- **`unsat` is correct**: the input assertions have no model (`Telos.solve_unsat_correct`);
- **`sat` is correct**: the input assertions have a model (`Telos.solve_sat_correct`);
- **rewriting preserves meaning** (`Telos.rewrite_correct`);
- **preprocessing preserves meaning** (`Telos.preprocess_correct`).

Meaning is that of Logos, the verified checker of cvc5's proof format CPC. The
search (the SAT solver, the theory solvers, the model builder) is not trusted:
an `unsat` stands only if a certificate of the refutation passes a checker
proved sound, and a `sat` only if the input assertions evaluate to true in the
model, by an evaluator proved to compute Logos's evaluation. So a bug in the
search can make telos answer `unknown`, but not give an answer that is wrong by
this specification. telos does not claim to be complete, and every `unknown`
says why (see *When telos answers `unknown`*). Which inference to make, and
when, follows cvc5's code and is tested against cvc5 by differential fuzzing;
that part needs no proof.

The theorems rely on Logos's semantics, telos's translation of its terms into
Logos's, and Lean ([`TRUSTED.md`](TRUSTED.md)); parsing and printing are not
verified. See [`verification/README.md`](verification/README.md) for the
precise statements, how answers are certified, and what the theorems do and
do not cover.

## Scope

telos covers what cvc5 accepts in its **safe mode** (`--safe-mode=safe`), and
only **single-query scripts**. Outside that scope it gives an error, not an
answer.

- **Safe mode** is the fragment in which cvc5 has full proof and model
  support. It covers:
  - Booleans, uninterpreted functions and sorts;
  - integer and real arithmetic, linear and nonlinear (no transcendentals);
  - bit-vectors and arrays;
  - inductive datatypes and tuples;
  - strings and sequences;
  - finite sets, without `set.card` or relations;
  - quantifiers.

  Safe mode excludes floating point, finite fields, bags, separation logic,
  codatatypes, higher-order terms and the other theories cvc5's safe mode
  rejects. telos does not model them. Options follow safe mode's rules too,
  on the pinned cvc5's option table (`Telos/Frontend/Cvc5Options.lean`): no
  expert options, at most one regular option, and none lacking proof support.
  An option telos does not implement is an error.
- **A single query**: the declarations and assertions, then `check-sat`.
  There are no assertions after a `check-sat`, and no `push`/`pop`,
  `check-sat-assuming` or `reset`. Other queries (`get-unsat-core`,
  `get-abduct`, `get-interpolant`, `get-qe`, SyGuS) are not supported. After
  the `check-sat`, telos answers the model and proof commands (*Usage*).

Within this scope, telos aims to answer what cvc5 answers, by the same
reasoning. [`cvc5.toml`](cvc5.toml) pins the cvc5 commit it follows (see
[cvc5](#cvc5)). Its yardstick is the safe-mode, single-query part of cvc5's
regressions (the test bed, [`test/README.md`](test/README.md)).

## The name

*Telos* is Greek for "end" or "goal". An SMT solver proven correct with respect
to a specification is the end goal of the verification and Eunoia efforts this
project builds on.

## Usage

```sh
lake build telos
.lake/build/bin/telos test/solve/models.smt2                       # runs the script, as cvc5 does: sat, (get-model), (get-value …)
.lake/build/bin/telos --dump-models test/solve/dump-models.smt2    # ... with the model after each sat
.lake/build/bin/telos --dump-proofs test/solve/proof-lra.smt2      # ... with the full CPC proof after each unsat
.lake/build/bin/telos test/rewriter/bool.smt2                      # rewritten terms
.lake/build/bin/telos --proof test/rewriter/bool.smt2              # ... each with a CPC proof
.lake/build/bin/telos --post-asserts test/preprocess/basic.smt2    # preprocessed assertions
.lake/build/bin/telos --post-asserts --proof test/preprocess/basic.smt2   # ... with a CPC proof
.lake/build/bin/telos --solve test/theory-events/sat-bool.smt2             # sat / unsat / unknown
.lake/build/bin/telos --theory-events test/theory-events/uf-literals.smt2  # theory-engine events, as cvc5 prints them
```

**As an SMT solver**, `telos FILE` runs the script's commands in order and
prints what cvc5 prints: the answer of each `check-sat`, models (`get-model`,
`get-value`, with `--produce-models` or `(set-option :produce-models true)`),
proofs (`get-proof`, with `--produce-proofs`), `echo`, `get-info
:reason-unknown`; errors as `(error "…")`. `--dump-models` and `--dump-proofs`
print the model after each `sat` and the proof after each `unsat`, as cvc5's
options do. Why an answer is `unknown` is printed on standard error. A **full
proof** of `unsat` is a CPC refutation from the input assertions: it connects
the proof of preprocessing, the CNF translation (CPC's `cnf_*` and elimination
rules), the theory conflicts and lemmas (the equality engine's certificates,
and linear arithmetic's Farkas combinations, splits and cuts), and resolution
(`chain_m_resolution`, from the SAT certificate's unit propagation)
([`Telos/Frontend/FullProof.lean`](Telos/Frontend/FullProof.lean)).
`python3 scripts/check/full-proofs.py FILE…` checks them with Ethos.

`--proof` prints CPC proofs for external auditing. `--proof-dir DIR` saves a
`.cpc` file per query. The correctness theorems apply independently of proof
export. To check one with Ethos, drop the outer parentheses and run
`ethos --include=.lake/packages/Cpc/install/defs/Cpc.cached.eo PROOF.cpc`, or run
`python3 scripts/check/proofs.py --fuzz 500`. Ethos uses the `.eo` suffix for
signature files.

**The rewriter.** For each `(simplify t)` in an SMT-LIB script, telos prints
the rewrite of `t`, as cvc5 does. Ported so far, in part: Booleans,
arithmetic, equality and `distinct` over uninterpreted sorts, bit-vectors,
arrays, strings and sequences, finite sets (cvc5's safe mode: no `set.card` or relations),
inductive datatypes and tuples, and quantifiers as far as they are Boolean.
Other operators are reported as unsupported. See
[`docs/theory-rewriters.md`](docs/theory-rewriters.md) to port another theory.

**The preprocessor.** With `--post-asserts`, telos prints a benchmark's
assertions after preprocessing, as cvc5 does with `-o post-asserts`; the output
is equivalent to the input. Ported so far: the assertion pipeline, `rewrite`,
`non-clausal-simp` (solved variables printed as `define-fun`s),
`static-learning`, `repeat-simp`, `static-rewrite` in part, and
`theory-preprocess` (purification skolems, cvc5's `OperatorElim`, datatype
updaters, bit-vector overflow predicates). See
[`docs/preprocessor-plan.md`](docs/preprocessor-plan.md).

**The theory engine (in progress).** `--solve` runs preprocessing, then a port
of cvc5's theory engine (`Telos/Solver/`) with its MiniSat and justification
heuristic. Ported so far: the equality engine, UF, datatypes, arrays, linear
arithmetic (simplex, branch and bound, the Diophantine solver), theory
combination (cvc5's care graph: UF and datatypes with arithmetic) and, in part, cvc5's nonlinear extension, sets, strings and
quantifiers. The BV solver bit-blasts word equality and signed and unsigned less-than
with Lean Std, sharing one circuit across theory facts and backtracks. The
circuit handles constants, arithmetic with addition, multiplication, negation
and subtraction, unsigned division and remainder, logical and arithmetic
shifts, bitwise AND, OR, XOR and NOT, concatenation, extraction, sign extension,
one-bit comparison (`bvcomp`), and word selection (`bvite`).
The remaining word operations are represented as shared inputs. BV refutations
use the Lean SAT certificate. The model checker reconstructs word values from
satisfying bit assignments and checks supported BV operations against the input.
CPC export proves circuit clauses with word-level bit-blasting steps and
propositional resolution. `--theory-events` prints the events at the
theory solvers' interface, as cvc5 does with `-o theory-events` (in the reference build of the cvc5
pin; see [cvc5](#cvc5)), and `--replay TRACE` feeds the theories a cvc5
trace, SAT decisions included. See
[`docs/theory-engine-plan.md`](docs/theory-engine-plan.md).

### When telos answers `unknown`

Every `unknown` of `telos --solve` says why, with a code (`Telos/Solver/Theory/Unknown.lean`):

- `intentional`: a theory declared the model incomplete where cvc5 does
  (cvc5's `IncompleteId`s, such as nonlinear arithmetic's `ARITH_NL`);
- `not-ported`: a part of cvc5 that telos does not port, on which cvc5 would
  decide;
- `resource-out`: the solver reached its deterministic search budget;
- `cert-sat/model-false` (a bug), `cert-sat/not-evaluated` (a gap): the model
  does not make the input true;
- `cert-unsat/missing-proof` (a lemma the refutation needs has no certificate
  yet), `cert-unsat/bad-justification`, `cert-unsat/broken` (bugs);
- `unsupported`, `internal`.

Use `--rlimit=N` or `(set-option :rlimit N)` to cap search in SAT iterations
and theory rounds. In Lean, pass `{ rlimit := N }` as the `Preprocess.UserOptions`
argument to `Telos.Frontend.solve` or `solveAnswer`. Zero is unlimited. With
`--rlimit-per` as well, telos honors the tighter of the two limits (a script
has one query; see *Scope*). Preprocessing and certificate checking are outside
the search budget.

## Using telos from Lean

A Lean project can run telos inside Lean and use its answer as a theorem, as the
`telos` tactic of [Hermeneia](https://github.com/ajreynol/hermeneia) does:
require `verification/`, build a `Frontend.Script` from the goal, decide
`Frontend.solve sc = .ok .unsat` by `native_decide`, and conclude with
`Telos.solve_unsat_correct` (`verification/TelosFull/Main.lean`).

telos is precompiled (`precompileLibrary` in `lakefile.toml`): a file that
imports `Telos` or a module of `Telos/Frontend/` runs the solver as compiled code
rather than in Lean's interpreter, with nothing to set in the importing project.
The first build that imports it compiles that code. The project must use the
Logos commit that telos pins. As always with `native_decide`, Lean's compiler is
trusted, and here also the C compiler it comes with; telos's own theorems do not
use `native_decide`.

## Layout

Two Lake projects, so the solver builds without Mathlib:

- `.` (package `Telos`, requiring Logos's `Cpc`), in layers that each import
  only the ones above (`scripts/check/hygiene.sh` checks this):
  `Telos/Core/` (`Node/`: terms and their translation to Logos; `Step/`:
  certified steps; `Native/`: fast versions of Logos's programs, proven equal,
  and copies of its typing and programs (`SmtGen.lean`, `EvalGen.lean`) that
  the code outside the specification runs in their place (`@[csimp]`; its
  equalities and primitives: `LogosNative.lean`);
  `Template/`: template rules; `Check/`: running Logos's checker fast;
  `Proof/`: proof output; `Theory/`: theory helpers the steps share),
  `Telos/Rewriter/`, `Telos/Preprocess/`, `Telos/Solver/`,
  `Telos/Frontend/`, and `Main.lean`, the `telos` executable. `TelosTests/`
  holds tests checked at build time. `Telos/Solver/` follows cvc5's `src/`:
  `Prop/` (the prop engine, the CNF stream, MiniSat), `Decision/`, `Theory/`
  (the theory engine, split along cvc5's classes, and one folder per theory:
  `Uf/`, `Arith/`, `Arrays/`, `Datatypes/`, `Sets/`, `Strings/`,
  `Quantifiers/`, `Bv/`) and `Util/`. [`docs/cvc5-map.md`](docs/cvc5-map.md)
  says where each of cvc5's files is ported. Each layer's folder has a `README.md`
  saying what it holds and in what order to read it; `scripts/README.md`
  lists the scripts.
- `test/`: inputs and expected outputs, by part: `rewriter/`, `preprocess/`,
  `theory-events/`, `replay/`, `solve/`, with the bundled cvc5 regressions
  (`regress/`) and the test bed (`testbed/`) ([`test/README.md`](test/README.md)).
- `verification/` (package `TelosVerification`): the specification and the
  correctness proofs, in the same layers. Requires `Telos`, Logos's
  `LogosVerification` and Mathlib.

Further documentation: [`docs/design.md`](docs/design.md) (architecture and
roadmap), [`docs/cvc5-map.md`](docs/cvc5-map.md) (cvc5's files in telos), [`docs/solver-plan.md`](docs/solver-plan.md) (the original, broader
plan for a solver), and the pages linked above.

## Building

Push and pull-request CI runs hygiene and generated-file checks, builds the
solver and runs the bundled level 0 regressions. Manual CI also runs the wider
fixture suites and checks printed CPC proofs with the standalone Logos
executable. Its separate Lean verification job builds the soundness theorems
against `LogosFacts` and builds the unconditional `TelosFull` theorems when
Logos's proof build is available at the pinned revision. The manual run
reports these results separately. Dispatch it at a release or downstream
pin to record the checks for that revision. [CI workflow](.github/workflows/ci.yml) ·
[Tests and testbed](test/README.md) · [Trust boundary](TRUSTED.md)

```sh
lake build                              # the solver and build-time Lean tests
lake -d verification exe cache get      # Mathlib binaries (once)
scripts/fetch-logos-build.sh            # Logos's proofs, as Logos's CI built them (2 GB; once a Logos pin)
lake -d verification build              # proofs against LogosFacts
lake -d verification build TelosFull    # unconditional theorems using Logos's published proof build
bash scripts/check/hygiene.sh           # no sorry/axiom; trusted code is listed
scripts/build-ethos.sh                  # Ethos at the pinned Logos's commit; prints its path
python3 scripts/testbed.py check --ethos "$(scripts/build-ethos.sh)"   # bundled regressions, unsat proofs checked by Ethos
python3 scripts/gen/rules.py            # regenerate Telos/Rewriter/Rules/Generated.lean
python3 scripts/gen/term-order.py       # regenerate the generated part of TelosProofs/Core/TermOrder.lean
python3 scripts/check/cvc5-pin.py [--cvc5-src ~/cvc5]   # the cvc5 pin agrees with Logos's; what is recorded from another cvc5
python3 scripts/gen/options.py --cvc5-src ~/cvc5   # regenerate Telos/Frontend/Cvc5OptionsGen.lean (the pinned cvc5's options) from a cvc5 checkout
python3 scripts/gen/smt-ops.py          # regenerate Telos/Frontend/SmtOpsGen.lean (the SMT-LIB symbols of CPC) from Logos's parser
scripts/check/reader.sh [FILE...]        # telos's reader of terms against Logos's parser (test/ by default)
lake build telos-fuzz && python3 scripts/fuzz/fuzz.py --cvc5 PATH   # compare the rewriter with cvc5
python3 scripts/fuzz/pp.py --cvc5 PATH [--proofs]               # compare the preprocessor with cvc5 (and check its proofs)
python3 scripts/fuzz/solve.py --cvc5 PATH                       # compare the theory events with cvc5
python3 scripts/fuzz/lemmas.py --cvc5 PATH [--solver PATH]       # compare the rewriter with cvc5 on its solver's lemmas (-t im)
python3 scripts/check/proofs.py --fuzz 500                      # proofs, with Ethos
python3 scripts/check/full-proofs.py test/solve/*.smt2 test/theory-events/*.smt2   # full proofs of unsat, with Ethos
python3 scripts/testbed.py check --level 0                       # bundled solver regressions used in quick CI
python3 scripts/testbed.py run --regress /path/to/cvc5/test/regress/cli  # full cvc5 testbed
python3 scripts/loc-summary.py                                  # TCB/spec, solver code, verification proofs
python3 scripts/logos-runtime.py                                # runtime references to Logos
python3 scripts/logos-runtime.py --check-baseline               # none added since logos-runtime-baseline.json
bash scripts/profile.sh                                         # where rewriting time goes
```

The two inventory scripts describe their counts and options in their
docstrings (`--help`). The rule table `Telos/Rewriter/Rules/Generated.lean` is
generated from the CPC signature in the pinned Logos checkout; regenerate it
after changing the Logos `rev` (CI fails when it is out of date).

## Updating Logos

Logos is pinned to one commit in **both** `lakefile.toml` (`Cpc`) and
`verification/lakefile.toml` (`LogosVerification`). Change both `rev`s together,
then run `lake update Cpc` and `lake -d verification update`.

To develop against a local Logos checkout, temporarily replace the `git`/`rev`
lines with `path = "../logos"` (and `path = "../../logos/verification"`), and do
not commit that change.

## cvc5

[`cvc5.toml`](cvc5.toml) pins the cvc5 that telos ports and is tested against:

- `commit`, a commit of cvc5 main. telos's port follows its code, accepts its
  options (`Telos/Frontend/Cvc5OptionsGen.lean`), and its regressions make up
  the test bed (`test/testbed/`). Read cvc5 at this commit to see what telos
  reimplements.
- `logos`, the Logos commit that this cvc5 commit pins (`LOGOS_VERSION` in its
  `contrib/get-logos-checker`). cvc5 pins Logos, not the reverse: Logos is
  updated first, and a cvc5 pull request merges once its Logos commit passes
  Logos's CI. telos's Logos pin (`lakefile.toml`) must be this commit, or a
  descendant of it with the same CPC signature.
- `[reference]`, the cvc5 build the fuzzers (`scripts/fuzz/`) compare with and
  that recorded `test/theory-events/*.cvc5`: one that prints the theory events
  (`-o theory-events`). Those output tags are in cvc5 main, so it is `commit`
  itself; a branch with more output would descend from it
  ([`cvc5-theory-events.md`](cvc5-theory-events.md)).

`scripts/check/cvc5-pin.py` checks this (CI runs it), and lists what was
recorded from another cvc5 commit. The fuzzers and the test bed warn when the
cvc5 they run is not the pinned build. To move the pin:

1. Set `commit` and `logos`, and `[reference]` to `commit`.
2. Build cvc5 at `[reference]`, and run the fuzzers with it.
3. Regenerate the options (`scripts/gen/options.py`), the test bed's list and
   record (`scripts/testbed.py compile`, then `run --update`), and the traces of
   `test/theory-events/` (see its README).
4. Fix what moved, until `scripts/check/cvc5-pin.py --strict` passes.

## Licence

telos is distributed under the BSD 3-clause license, as cvc5 and Logos; see
[COPYING](COPYING) and [AUTHORS](AUTHORS).

telos is derived from [cvc5](https://github.com/cvc5/cvc5). It is not a verbatim
copy of cvc5's C++ code: it is written in Lean to match cvc5's behaviour, which
is tested by comparing the two (rewrites, preprocessed assertions, and the theory
engine event by event). Many modules follow the structure of the cvc5 code that
they reimplement, and name it at the top. cvc5's notice is in
[licenses/cvc5-COPYING](licenses/cvc5-COPYING), and its authors are listed in its
repository. Some files are generated from [Logos](https://github.com/cvc5/logos);
`COPYING` lists them.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem**.

The work is written by a human maintainer together with AI coding agents working
under the maintainer's direction; the maintainer reviews changes before they are
committed. That review does not re-check proofs by hand: correctness rests on
Lean's kernel and the trusted base listed in [`TRUSTED.md`](TRUSTED.md), and
agreement with cvc5's choice of rewrites and preprocessing steps is tested by
differential fuzzing, not proved.
