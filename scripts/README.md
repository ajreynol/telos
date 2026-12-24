# Scripts

Run them from anywhere; each finds the repository from its own path.

- `testbed.py`: the test bed, the cvc5 regressions telos aims to solve
  (`check` runs the bundled level-0 ones, as CI does).
- `check/`: checks CI runs.
  - `hygiene.sh`: no proof escape hatches, the layering, module size, headers,
    theory boundaries and namespaces (`docs/cvc5-map.md`).
  - `proofs.py`, `full-proofs.py`: telos's CPC proofs, checked by Ethos (and
    Logos).
  - `models.py`: the models telos prints, evaluated by cvc5.
  - `reader-cvc5.py`: the assertions as telos reads them, against the script, by
    cvc5.
  - `reader.sh`: telos's reader of terms against Logos's parser.
  - `cvc5-pin.py`: the cvc5 pin (`cvc5.toml`) against the Logos pin, and what
    was recorded from another cvc5.
- `cvc5pin.py`: reads the cvc5 pin, for the scripts that run cvc5.
- `gen/`: the generators of the generated modules. Each has `--check`, which
  CI runs, except `extend.py` and `options.py` (which needs a cvc5 checkout;
  `check/cvc5-pin.py` checks that its table is from the pinned cvc5).
- `fuzz/`: differential testing against cvc5: the rewriter (`fuzz.py`,
  `lemmas.py`), the preprocessor (`pp.py`), the SAT solver (`sat.py`), the
  theory engine (`solve.py`), and rewrites cvc5 cannot prove (`find-holes.py`).
- `build-ethos.sh`, `build-kairos.sh`: the external proof checkers' builds.
- `fetch-cvc5.sh`: a release of cvc5, for `check/models.py` and
  `check/reader-cvc5.py`.
- `fetch-logos-build.sh`: Logos's published proof build, for `verification/`.
- `LogosImports.lean` reports direct imports, references in declarations
  (including types and proofs) and import paths to the Logos package.
  Build `Telos` first. Add `--files` to list the individual modules.
- `lean_inventory.py`, `loc-summary.py`, `logos-runtime.py`,
  `test-inventory.py`: lines of code, the trusted base, and where the solver
  runs Logos or uses Logos terms. `logos-runtime.py --check-baseline` (in CI)
  guards compiled Logos references by purpose, calls into Telos's CPC replay
  helpers by caller file, and declarations that use Logos terms, types or
  identifiers by area. It also checks for named paths from `Main` to terms
  and types. This includes constructors and pattern matches and excludes
  uses of only rule and operator identifiers.
  After removing sites, record the lower counts in `logos-runtime-baseline.json`
  with `--update-baseline`.
- `build-profile.sh`: telos with the profiling probes, in `.lake/profile`.
- `check/logos-profile.py` requires zero checker runs, result readbacks,
  typing fallbacks and conversions to CPC terms for
  regex inclusion and consumption, RARE arguments or theory replay. It runs
  ten fixed fuzz samples, all top-level rewriter examples and selected
  solver and preprocessing cases.
- `type-coverage.py`, `profile.sh`: what telos types by its own rules, and the
  rewriter's speed.

## Local checks

Run the examples below from the repository root. The
[testbed documentation](../test/README.md) gives the quick and full regression
commands, and the [proof reference](../Telos/Frontend/README.md#exporting-and-checking-cpc-proofs)
shows how to check a single exported proof.

```sh
scripts/build-ethos.sh
python3 scripts/check/proofs.py --fuzz 500
python3 scripts/check/full-proofs.py test/solve/*.smt2 test/theory-events/*.smt2
python3 scripts/check/models.py --cvc5 "$(scripts/fetch-cvc5.sh)" test/solve/*.smt2
python3 scripts/check/reader-cvc5.py --cvc5 "$(scripts/fetch-cvc5.sh)" test/solve/*.smt2
scripts/check/reader.sh
python3 scripts/check/cvc5-pin.py --cvc5-src ~/cvc5
```

`build-ethos.sh` builds Ethos at the commit the pinned Logos revision
specifies and prints its path. The reader check uses `test/` by default and
accepts a list of files. `--cvc5-src` is optional for the cvc5 pin check.

## Regenerating tables

```sh
python3 scripts/gen/rules.py
python3 scripts/gen/term-order.py
python3 scripts/gen/options.py --cvc5-src ~/cvc5
python3 scripts/gen/smt-ops.py
```

These regenerate the CPC rule table (`Telos/Rewriter/Rules/Generated.lean`),
the generated part of `verification/TelosProofs/Core/TermOrder.lean`,
the pinned cvc5 options (`Telos/Frontend/Cvc5OptionsGen.lean`), and the
SMT-LIB symbol table from Logos's parser (`Telos/Frontend/SmtOpsGen.lean`),
respectively. See the guide to updating the
[Logos pin](../docs/development.md#updating-logos) and
[cvc5 pin](../docs/development.md#updating-cvc5).

## Differential fuzzing

Replace `PATH` with the reference cvc5 binary from the
[`cvc5.toml` pin](../docs/development.md#updating-cvc5).

```sh
lake build telos-fuzz
python3 scripts/fuzz/fuzz.py --cvc5 PATH
python3 scripts/fuzz/pp.py --cvc5 PATH --proofs
python3 scripts/fuzz/solve.py --cvc5 PATH
python3 scripts/fuzz/lemmas.py --cvc5 PATH
```

`pp.py` can also compare preprocessing results without checking proofs.
`lemmas.py` compares rewrites of lemmas from cvc5's solver (`-t im`). Use
`--solver PATH` to get those lemmas from a different cvc5 binary built with
tracing enabled.

## Inventory and profiling

```sh
python3 scripts/loc-summary.py
lake env lean --run scripts/LogosImports.lean
python3 scripts/logos-runtime.py --files --symbols
python3 scripts/logos-runtime.py --check-baseline
bash scripts/profile.sh
python3 scripts/check/logos-profile.py
```

`loc-summary.py` counts the trusted base and specification, solver code, and
verification proofs. `logos-runtime.py` counts static sites after Lean erases
proofs. Use `--sites` to find individual callers or inspect the `logos` and
`replay` arrays in `--json`. One replay site can handle many rules. To count
executions on sample inputs, use `check/logos-profile.py`.
`profile.sh` measures where rewriting spends its time.
