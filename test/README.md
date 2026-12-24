# Tests

The test suite covers the solver, its components and its exported proofs.

| directory | what it tests | how it is run |
|---|---|---|
| `rewriter/` | the rewriter: `(simplify t)` queries, one theory per file | `telos FILE` |
| `rewriter/cvc5-holes/`, `rewriter/cvc5-trust/` | rewrites that cvc5 has no proof of (see their READMEs) | `telos FILE`, `scripts/check/full-proofs.py` |
| `preprocess/` | the preprocessor, as cvc5's `-o post-asserts` | `telos --post-asserts FILE` (and with `--proof --check-proof`) |
| `theory-events/` | the theory engine, event by event against cvc5's recorded traces (`.cvc5`) | `telos --theory-events FILE`, `scripts/fuzz/solve.py --recorded --strict` |
| `replay/` | the theories fed cvc5's own trace (`.trace`) | `telos --replay FILE.trace FILE.smt2` |
| `solve/` | telos as an SMT solver: answers, models, `get-value`, errors, and full proofs | `telos [OPTIONS] FILE`, `scripts/check/full-proofs.py` |
| `regress/cli/` | bundled cvc5 regressions, organized by level and theory | `scripts/testbed.py check --ethos ETHOS` on pushes and pull requests |
| `testbed/` | the full list of cvc5's single-query safe-mode regressions and recorded results | `scripts/testbed.py run` with a cvc5 checkout |

The bundled fixtures keep their paths from cvc5 revision `a307c0f79e`, which
predates the cvc5 pin (`cvc5.toml`); `scripts/check/cvc5-pin.py` lists what is
recorded from another cvc5 than the pin.
Their `; COMMAND-LINE:` comments supply the solver options, and
`; EXPECT:` or `:status` supplies the expected answer.
[Pinned cvc5 inputs](https://github.com/cvc5/cvc5/tree/a307c0f79e8ffaade9c7d518fc092209e99ab178/test/regress/cli) ·
[cvc5 authors](https://github.com/cvc5/cvc5/blob/a307c0f79e8ffaade9c7d518fc092209e99ab178/AUTHORS) ·
[License](regress/cli/COPYING)

Pushes and pull requests run the bundled regressions, and check with Ethos the
printed proofs of their `unsat` answers, the full proofs of `solve/` and of
`rewriter/cvc5-holes/` and `rewriter/cvc5-trust/`, and the rewriter's proofs of
`rewriter/`. They also check with cvc5 the models that telos prints for
`regress/cli/`, `solve/` and `theory-events/` (`scripts/check/models.py`). For
every file here, cvc5 also checks that telos read the assertions as they are
written (`scripts/check/reader-cvc5.py`). Each step lists every run, with its
result and times (`--verbose`). Ethos is built at the commit the pinned Logos
pins (`scripts/build-ethos.sh`). `scripts/check/proof-cli.sh` exercises
`--check-proof` with Kairos on the rewriter and preprocessing fixtures and tests
failure handling for files and script responses. Run it after `lake build telos`
and `scripts/build-kairos.sh`. Dispatch CI manually for the Kairos checks of
printed `unsat` proofs, the other fixture suites and Lean verification. [CI
workflow](../.github/workflows/ci.yml)

Both bundled runs work locally.

```sh
lake build telos
python3 scripts/testbed.py check --level 0
python3 scripts/testbed.py check --ethos "$(scripts/build-ethos.sh)"
python3 scripts/testbed.py check --proofs
```

The full testbed record lists the Telos revision, cvc5 input checkout, per-case
timeout and worker count. The list also records the cvc5 reference binary used
for comparison. To reproduce the record, build Telos at its recorded revision
and point `--regress` to the recorded cvc5 input revision. Add `--update` to
record a fresh full run. [Testbed list](testbed/list.tsv) · [Results](testbed/results.tsv)

```sh
python3 scripts/testbed.py run --regress /path/to/cvc5/test/regress/cli --timeout 20 --jobs 4
```

The local Ethos checks cover rewrite proofs with
`scripts/check/proofs.py test/rewriter/*.smt2`, preprocessing proofs with
`scripts/fuzz/pp.py --proofs`, and full refutations with
`scripts/check/full-proofs.py test/solve/*.smt2 test/theory-events/*.smt2`.
