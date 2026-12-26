# telos

telos is an **experimental port** of parts of
[cvc5](https://github.com/cvc5/cvc5) to Lean 4. It provides an SMT solver,
a term rewriter, and an assertion preprocessor for single-query scripts in
cvc5's safe mode.

> **telos is not the successor of cvc5.** It is currently an experimental port,
> and covers only a part of cvc5.

Theorems checked by Lean's kernel state what telos guarantees in the
semantics of [Logos](https://github.com/cvc5/logos), the verified checker for
cvc5's CPC proof format.

- **`unsat` is correct.** The input assertions have no model (`Telos.runScript_unsat_correct`).
- **`sat` is correct.** The input assertions have a model (`Telos.runScript_sat_correct`),
  and the model and values that telos prints are those of such a model, up to how
  they are written (`Telos.runScript_model_correct`).
- **Rewriting preserves meaning.** See `Telos.rewrite_correct`.
- **Preprocessing preserves meaning.** See `Telos.preprocess_correct`.

Each `unsat` requires a checked refutation, and each `sat` requires a checked
model. These guarantees apply whether or not you export a proof. telos can
also answer [`unknown`](#when-telos-answers-unknown). The theorems rely on
Logos's semantics, telos's translation to Logos, and Lean. The solver's search
does not need to be trusted, because proven code checks its results.
Reading the input file, and how models, terms and proofs are written, are
[not part of these theorems](TRUSTED.md#not-part-of-the-theorems). Tests cover
them, and a separate project, [Noesis](https://github.com/ajreynol/noesis),
verifies telos's parser, though not yet for all inputs. See
[What telos proves](verification/README.md) and the [trusted base](TRUSTED.md).

## Scope

telos targets **cvc5's safe mode** (`--safe-mode=safe`), the fragment in which
cvc5 has full proof and model support.

- Booleans, uninterpreted functions and sorts
- Linear and nonlinear integer and real arithmetic, without transcendentals
- Bit-vectors and arrays
- Inductive datatypes, including parametric datatypes, and tuples
- Strings, sequences, and regular expressions
- Finite sets, without `set.card` or relations
- Quantifiers

Coverage within this fragment is still in progress. Floating point, finite
fields, bags, separation logic, codatatypes, and higher-order terms are outside
the scope. See the [detailed safe-mode scope](docs/design.md#scope-cvc5s-safe-mode).

A solver script has declarations and assertions followed by one `check-sat`,
with optional model and proof commands afterward. Scripts outside this scope
produce an error. That includes incremental use (`push`, `pop`, `reset`,
assertions after `check-sat`) and other queries such as `check-sat-assuming`,
`get-unsat-core`, `get-abduct`, `get-interpolant`, `get-qe`, and SyGuS.
Options are those of cvc5's safe mode, which allows at most one regular option.
Setting an option telos does not support is an error. `telos --help` lists the
supported ones, and [`docs/cvc5-options.txt`](docs/cvc5-options.txt) also those
that telos may support in the future and those it won't.

## Usage

```sh
lake build telos
.lake/build/bin/telos test/solve/models.smt2
.lake/build/bin/telos --dump-models test/solve/dump-models.smt2
.lake/build/bin/telos --dump-proofs test/solve/proof-lra.smt2
.lake/build/bin/telos test/rewriter/bool.smt2
.lake/build/bin/telos --proof test/rewriter/bool.smt2
.lake/build/bin/telos --post-asserts test/preprocess/basic.smt2
.lake/build/bin/telos --post-asserts --proof test/preprocess/basic.smt2
```

**Solving.** `telos FILE` runs an SMT-LIB script and prints a `sat`, `unsat`,
or `unknown` answer. Use `telos -` to read from standard input.
Enable `get-model` and `get-value` with
`--produce-models` or `(set-option :produce-models true)`. Enable
`get-proof` with `--produce-proofs` or `(set-option :produce-proofs true)`.
`--dump-models` prints the model after `sat` and `--dump-proofs` prints the
full CPC refutation of the input assertions after `unsat`. Scripts can also
use `echo` and `(get-info :reason-unknown)`. Errors use SMT-LIB's
`(error "…")` format.

The solver supports uninterpreted functions, datatypes, arrays, and linear
arithmetic over integers and reals. It can combine uninterpreted functions or
datatypes with arithmetic. Nonlinear arithmetic, sets, strings, and
quantifiers are partially ported. Bit-vector support includes word equality,
signed and unsigned less-than, constants, addition, multiplication,
negation, subtraction, unsigned division and remainder, logical and
arithmetic shifts, bitwise AND, OR, XOR and NOT, concatenation, extraction,
sign extension, `bvcomp`, and `bvite`.
See the [solver documentation](Telos/Solver/README.md).

**Rewriting.** For each `(simplify t)` in a script, telos prints the rewritten
term. The port covers parts of Boolean and arithmetic rewriting, equality and
`distinct` over uninterpreted sorts, bit-vectors, arrays, strings and
sequences, finite sets, inductive datatypes and tuples, and Boolean rewriting
for quantifiers. Other operators are reported as unsupported. See the
[rewriter documentation](Telos/Rewriter/README.md).

**Preprocessing.** `--post-asserts` prints the preprocessed assertions, as
cvc5 does with `-o post-asserts`. The output is equivalent to the input.
The port includes `rewrite`, `non-clausal-simp` (with solved variables
printed as `define-fun`), `static-learning`, `repeat-simp`, part of
`static-rewrite`, and `theory-preprocess`, including datatype updaters and
bit-vector overflow predicates. See the
[preprocessor documentation](Telos/Preprocess/README.md).

**Proof export and diagnostics.** Use `--proof` for CPC proofs of rewriting
and preprocessing results, or `--proof-dir DIR` to save proofs to files.
Proof export skips validation by default. To check each proof before export,
build the [Kairos](https://github.com/cvc5/kairos) checker with
`scripts/build-kairos.sh` and add `--check-proof`. This also works for full
`unsat` proofs from solver scripts.
Ethos can check the exported proofs independently.

Use `--solve` for just the solver answer, `--theory-events` for a cvc5-style
trace, and `--replay TRACE` to run telos's theories on cvc5's recorded trace.
See the [command and proof reference](Telos/Frontend/README.md) for details.

```sh
.lake/build/bin/telos --solve test/theory-events/sat-bool.smt2
.lake/build/bin/telos --theory-events test/theory-events/uf-literals.smt2
.lake/build/bin/telos --replay test/replay/uf-search-sat.trace test/replay/uf-search-sat.smt2
python3 scripts/check/full-proofs.py test/solve/proof-lra.smt2
```

### When telos answers `unknown`

telos reports the reason on standard error. Reasons include a theory declaring
the model incomplete, a feature of cvc5 that is still being ported, an exhausted
search budget, or a model or refutation that could not be certified. Use
`--rlimit=N` or `(set-option :rlimit N)` for a deterministic search budget.
Zero is unlimited. If `--rlimit-per` is also set, telos uses the tighter limit.
See the [reason codes and limits](Telos/Frontend/README.md#unknown-reasons-and-search-limits).

## Using telos from Lean

A Lean project can call `Frontend.solve` on a `Frontend.Script` and use
`Telos.solve_unsat_correct` to turn an `unsat` result into a theorem.
The `telos` tactic in [Hermeneia](https://github.com/ajreynol/hermeneia)
does this using `native_decide`. The solver runs as compiled code when
imported, and the importing project uses the same Logos pin as telos.
Evaluating with `native_decide` relies on Lean's compiler. See the
[trusted base](TRUSTED.md#from-the-theorems-to-the-executable).

## Building

With only the pinned Lean toolchain, run `lake -f standalone.toml build`
to build `.lake/standalone/bin/telos`. This uses the same `Main.lean` and
checked-in rule tables. Solving, model output and CPC proof export work
without Logos. The optional `--check-proof` flag needs the `kairos` executable.

`lake build` builds the solver and the build-time Lean tests. The solver
build is independent of Mathlib. The proofs live in a separate Lake project
under [`verification/`](verification/README.md), which uses Mathlib.
`lake -d verification build TelosFull` builds the theorems, using Logos's
published proofs (see [checking the proofs](verification/README.md#checking-the-proofs)).

- [Development guide](docs/development.md) for repository layout, CI, and dependency updates.
- [Tests and testbed](test/README.md) for fixtures, bundled regressions, and the full cvc5 testbed.
- [Scripts](scripts/README.md) for generators, proof checks, fuzzing, and profiling.

## cvc5

[`cvc5.toml`](cvc5.toml) records the cvc5 revision that telos ports and
tests against. telos aims to match cvc5's reasoning and uses differential
fuzzing to compare rewrites, preprocessed assertions, and theory events. Its
testbed tracks results on cvc5's single-query safe-mode regressions.
See [the cvc5 source map](docs/cvc5-map.md) and
[how to update the pin](docs/development.md#updating-cvc5).

## The name

*Telos* is Greek for "end" or "goal". An SMT solver proven correct with
respect to a specification is the end goal of the verification and Eunoia
efforts this project builds on.

## Licence

telos is distributed under the BSD 3-clause license, as are cvc5 and Logos.
It is written in Lean and derived from cvc5. Many modules name the cvc5
code they reimplement. See [COPYING](COPYING), [AUTHORS](AUTHORS), and
[cvc5's notice](licenses/cvc5-COPYING). `COPYING` also lists the files
generated from Logos.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem**. The work is written by
a human maintainer together with AI coding agents working under the
maintainer's direction. The maintainer reviews changes before they are
committed. Correctness rests on Lean's kernel and the [trusted base](TRUSTED.md).
