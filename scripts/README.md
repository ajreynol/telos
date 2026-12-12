# Scripts

Run them from anywhere; each finds the repository from its own path.

- `testbed.py`: the test bed, the cvc5 regressions telos aims to solve
  (`check` runs the bundled level-0 ones, as CI does).
- `check/`: checks CI runs.
  - `hygiene.sh`: no proof escape hatches, the layering, module size, headers,
    theory boundaries and namespaces (`docs/cvc5-map.md`).
  - `proofs.py`, `full-proofs.py`: telos's CPC proofs, checked by Ethos (and
    Logos).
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
- `build-ethos.sh`, `fetch-logos-build.sh`: the external checkers' builds.
- `lean_inventory.py`, `loc-summary.py`, `logos-runtime.py`,
  `test-inventory.py`: lines of code, the trusted base, and where the solver
  runs Logos. `logos-runtime.py --check-baseline` (in CI) fails when there
  are more of those references than `logos-runtime-baseline.json` records;
  after removing some, record the new counts with `--update-baseline`.
- `build-profile.sh`: telos with the profiling probes, in `.lake/profile`.
- `type-coverage.py`, `profile.sh`: what telos types by its own rules, and the
  rewriter's speed.
