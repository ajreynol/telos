# `Telos/Frontend/`: scripts, options and output

What cvc5's `src/main/`, `src/smt/` and parser do for telos.

- `Script.lean`, `Elab.lean`: reading SMT-LIB scripts and terms;
  `DefinitionOrder.lean`: the order in which cvc5 creates the terms of a script
  with definitions, for `NodeOrder`.
- `Run.lean`: running a script, as cvc5 does (`check-sat`, `get-model`, ...);
  `ModelPrint.lean`, `Simplify.lean`.
- `Cvc5Options.lean`: cvc5's options on telos's command line, with
  `Cvc5OptionsGen.lean` generated from cvc5's option definitions; `Help.lean`:
  the help on them.
- `FullProof.lean`, `BvCongruence.lean`: full CPC proofs of `unsat`.
- Test modes, compared with cvc5's: `PostAsserts.lean` (`-o pre-asserts` and
  `-o post-asserts`), `Solve.lean` (`--theory-events`), `Replay.lean` (`--replay`).
- `SmtOpsGen.lean` (generated): what each SMT-LIB symbol of CPC builds.

## Bound variables

telos keeps the names of quantified variables, and follows cvc5 when a nested
quantifier reuses one. If the variable, of the same name and sort, occurs free
in an enclosing `let` value, the inner binder gets a fresh variable, and telos
warns on standard error. As in cvc5, this applies even if the body never uses
that value. For example, telos reads

    (forall ((x Int)) (let ((y x)) (exists ((x Int)) (= y x))))

as `(forall ((x Int)) (exists ((x!1 Int)) (= x x!1)))`, with the warning

    telos: warning: constructing a fresh variable for x since this symbol occurs in a let term that is present in the current context. Use -q to avoid this warning.

Each variable name is reported once. A binder that would capture a variable of
an argument when a `define-fun` is expanded is renamed without a warning.
`-q` (`--quiet`) silences warnings; errors and the reason for an `unknown`
are still printed.

## Script options and diagnostic modes

The options are those cvc5 accepts in safe mode, from the pinned cvc5
(`Cvc5OptionsGen.lean`). At most one regular option can be set. `--help` lists
the ones telos implements and telos's own. `--help-cvc5` lists them all in three
groups, and telos silently ignores none of them:

- **Implemented**, in `Cvc5Opt.apply`.
- **May be supported in the future.** Only cvc5's default value is accepted,
  since that is what telos does. (`--incremental`, on by default in cvc5, is
  an error.)
- **Won't be supported**, with the reason, in `Cvc5Opt.wontSupport`. Any use is
  an error. Tests must not set these, and the testbed drops them from cvc5's
  regressions.

An option that is in neither `apply` nor `wontSupport`, such as a new one of
cvc5's, is in the second group. After a change, record the groups with
`telos --help-cvc5 > docs/cvc5-options.txt`, which CI compares.

`--solve` prints the solver answer after preprocessing. `--theory-events`
also prints events at the theory solvers' interface, as cvc5 does with
`-o theory-events`. Use the [reference cvc5 build](../../docs/development.md#updating-cvc5)
to record comparable traces. `--replay TRACE FILE` uses cvc5's trace,
including SAT decisions, to drive the theory solvers on cvc5's preprocessed
benchmark. See the [replay design](../../docs/theory-engine-plan.md#replay-decoupling-the-sat-solver)
and [theory-event fixtures](../../test/theory-events/README.md).

## Exporting and checking CPC proofs

`--proof` prints a CPC proof for each rewrite or for the result of
preprocessing with `--post-asserts`. Use `--proof-dir DIR` to save the
proofs as `.cpc` files. In a solving script, `get-proof` and
`--dump-proofs` give a full CPC refutation from the input assertions.
Proofs of rewrites and preprocessing can use `define` for shared subterms.
The checker infers intermediate conclusions from the rules and premises.
The correctness theorems apply independently of proof export.

By default telos exports the proof directly. Add `--check-proof` to check
each proof before printing it or writing its file. This works with all the
modes above and with `--theory-events`. The CLI passes the commands inside
the outer parentheses to a separate `kairos` process. It prefers the pinned
checker built by `scripts/build-kairos.sh` in the Lake build tree and otherwise
uses `kairos` on `PATH`. A missing checker or any verdict other than a successful
`correct` stops export with a nonzero status. Earlier output is preserved.

```sh
lake build telos
scripts/build-kairos.sh
.lake/build/bin/telos --proof --check-proof test/rewriter/bool.smt2
```

The full proof connects preprocessing, the CNF translation (CPC's
`cnf_*` and elimination rules), theory conflicts and lemmas (the equality
engine's certificates and linear arithmetic's Farkas combinations, splits,
and cuts), and resolution (`chain_m_resolution` from the SAT certificate's
unit propagation). The exporter is in [`FullProof.lean`](FullProof.lean).

To check a printed proof, drop the outer parentheses and pass the proof file
and the pinned CPC signature to Ethos. Ethos uses the `.eo` suffix for
signature files. Run these commands from the repository root.

```sh
ethos --include=.lake/packages/Cpc/install/defs/Cpc.cached.eo PROOF.cpc
python3 scripts/check/proofs.py --fuzz 500
python3 scripts/check/full-proofs.py FILE…
```

## Unknown reasons and search limits

The solver reports an `unknown` reason and code on standard error.
The codes are defined in [`Unknown.lean`](../Solver/Theory/Unknown.lean).

| Code | Meaning |
|---|---|
| `intentional` | A theory declared the model incomplete where cvc5 does. The message includes cvc5's `IncompleteId`, such as `ARITH_NL`. |
| `not-ported` | The input needs a part of cvc5 that telos has yet to port and that cvc5 would decide. |
| `resource-out` | The solver exhausted its deterministic search budget. |
| `cert-sat/model-false` | The proposed model makes an input assertion false, indicating a bug. |
| `cert-sat/not-evaluated` | The model evaluator could not evaluate an assertion. |
| `cert-unsat/missing-proof` | A lemma needed for the refutation has no certificate yet. |
| `cert-unsat/bad-justification`, `cert-unsat/broken` | A clause's certificate or the refutation itself failed to check, indicating a bug. |
| `unsupported`, `internal` | An unsupported input or an internal failure. |

Use `--rlimit=N` or `(set-option :rlimit N)` to cap search in SAT iterations
and theory rounds. Zero is unlimited. When `--rlimit-per` is also set, telos
honors the tighter limit. Preprocessing and certificate checking are outside
the search budget. In Lean, pass `{ rlimit := N }` as the
`Preprocess.UserOptions` argument to `Telos.Frontend.solve` or `solveAnswer`.
