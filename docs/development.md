# Developing telos

Commands in this guide run from the repository root. See the
[documentation index](README.md) for design notes and porting guides.

## Repository layout

The [standalone configuration](../standalone.toml) builds the executable
from the import graph of `Main` using Lean and Std alone. Run
`lake -f standalone.toml build` for this check.

The default configuration of the root package, `Telos`, depends on Logos's
`Cpc` package and builds without Mathlib. Its libraries follow the order
below. Each library imports only earlier layers, which
[`scripts/check/hygiene.sh`](../scripts/check/hygiene.sh) checks.

| Layer | Contents |
|---|---|
| [`Telos/Core/`](../Telos/Core/README.md) | Terms and translation to Logos, certified steps, native versions of Logos programs, and proof output |
| [`Telos/Rewriter/`](../Telos/Rewriter/README.md) | Rewrite rules, theory strategies, and the rewriter |
| [`Telos/Preprocess/`](../Telos/Preprocess/README.md) | The assertion pipeline and preprocessing passes |
| [`Telos/Solver/`](../Telos/Solver/README.md) | The SAT solver, decision heuristic, and theory engine |
| [`Telos/Frontend/`](../Telos/Frontend/README.md) | SMT-LIB scripts, options, and output |

[`Main.lean`](../Main.lean) is the executable, and
[`TelosTests/`](../TelosTests/) holds tests checked at build time.
[`test/`](../test/README.md) holds inputs and expected outputs for rewriting,
preprocessing, theory events, replay, and solving, as well as the bundled
cvc5 regressions and the full testbed.

The [`verification/`](../verification/README.md) project, `TelosVerification`,
contains the specification and correctness proofs in the same layers.
It depends on `Telos`, Logos's `LogosVerification`, and Mathlib.

The [design notes](design.md) describe the architecture and roadmap. The
[cvc5 source map](cvc5-map.md) shows where cvc5's files are ported.
See also the [original solver plan](solver-plan.md), the
[theory engine notes](theory-engine-plan.md), the
[preprocessor plan](preprocessor-plan.md), and the
[guide to writing a theory rewriter](theory-rewriters.md).

## Building and CI

```sh
lake build
bash scripts/check/hygiene.sh
```

`lake build` builds the solver and the build-time Lean tests. See the
[verification build instructions](../verification/README.md) for Lean proofs,
the [testbed instructions](../test/README.md) for regressions, and the
[scripts reference](../scripts/README.md) for proof checks, generators,
fuzzing, and profiling.

Push and pull-request CI runs hygiene and generated-file checks, builds the
solver, and runs the bundled level 0 regressions. Manual CI also runs the
wider fixture suites and checks printed CPC proofs with the standalone Kairos
executable. Its Lean verification job builds the soundness theorems against
`LogosFacts` and builds the unconditional `TelosFull` theorems when Logos's
published proof build is available at the pinned revision. The workflow
reports the two results separately. Dispatch it at a release or downstream
pin to record the checks for that revision. [CI workflow](../.github/workflows/ci.yml)

## Updating Logos

Both [`lakefile.toml`](../lakefile.toml) (`Cpc`) and
[`verification/lakefile.toml`](../verification/lakefile.toml)
(`LogosVerification`) pin the same Logos commit. Change both `rev`s together,
then update the Lake dependencies.

```sh
lake update Cpc
lake -d verification update LogosVerification
python3 scripts/gen/rules.py
python3 scripts/gen/templates.py
python3 scripts/gen/translatable.py
python3 scripts/gen/native-arithmetic.py
python3 scripts/gen/term-order.py
python3 scripts/gen/smt-ops.py
scripts/check/reader.sh
```

The rule generator reads the CPC signature in the pinned Logos checkout and
writes `Telos/Rewriter/Rules/Generated.lean`. Run the template generator next
so the template rules and their proofs use the new table. The other generators
update translation checks, native CPC programs, term order proofs and the
SMT-LIB symbol table. CI checks that the generated files are current.
If the CPC signature has changed, update the cvc5 pin below as well.

`scripts/build-kairos.sh` pins the proof checker Kairos. Move its
`KAIROS_VERSION` together with the Logos pin. If telos pins a later Logos
commit, the script uses the checkout from `lake update Cpc` to verify that
only `Cpc/Proofs/`, `docs/` or `scripts/` changed.

To develop against a local Logos checkout, temporarily replace the
`git` and `rev` entries with `path = "../logos"` and
`path = "../../logos/verification"` respectively. Keep these path overrides
local.

## Updating cvc5

[`cvc5.toml`](../cvc5.toml) records three parts of the pin.

- `commit` is the cvc5 main revision that telos follows. It supplies the
  options in `Telos/Frontend/Cvc5OptionsGen.lean` and the regressions in the
  [testbed](../test/testbed/). Read cvc5 at this commit to see what telos
  reimplements.
- `logos` is the Logos commit that cvc5 pins in
  `contrib/get-logos-checker` (`LOGOS_VERSION`). Logos is updated first,
  and the cvc5 change merges after its Logos commit passes Logos CI. The Logos
  commit in telos's `lakefile.toml` must match this pin or descend from it
  with the same CPC signature.
- `[reference]` is the cvc5 build that the fuzzers use and that produced the
  `test/theory-events/*.cvc5` fixtures. The `-o theory-events` output tags
  are in cvc5 main, so the reference uses `commit` itself. A build with
  additional output would descend from that commit. See the
  [theory event notes](../cvc5-theory-events.md).

`scripts/check/cvc5-pin.py` checks the pins in CI and lists fixtures recorded
at other revisions. The fuzzers and testbed warn if their cvc5 build differs
from the reference.

1. Set `commit` and `logos`, and set the `[reference]` revision to `commit`.
2. Build cvc5 at the reference revision and run the [fuzzers](../scripts/README.md#differential-fuzzing) with it.
3. Regenerate the options with `scripts/gen/options.py`, their comparison with
   `telos --help-cvc5 > docs/cvc5-options.txt`, the testbed list and
   record with `scripts/testbed.py compile` followed by `scripts/testbed.py run
   --update`, and the [recorded theory traces](../test/theory-events/README.md).
4. Fix any remaining differences until `scripts/check/cvc5-pin.py --strict` passes.
