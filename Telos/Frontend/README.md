# `Telos/Frontend/`: scripts, options and output

What cvc5's `src/main/`, `src/smt/` and parser do for telos.

- `Script.lean`, `Elab.lean`: reading SMT-LIB scripts and terms.
- `Run.lean`: running a script, as cvc5 does (`check-sat`, `get-model`, ...);
  `ModelPrint.lean`, `Simplify.lean`.
- `Cvc5Options.lean`: cvc5's options on telos's command line, with
  `Cvc5OptionsGen.lean` generated from cvc5's option definitions.
- `FullProof.lean`, `BvCongruence.lean`: full CPC proofs of `unsat`.
- Test modes, compared with cvc5's: `PostAsserts.lean` (`-o post-asserts`),
  `Solve.lean` (`--theory-events`), `Replay.lean` (`--replay`).
- `SmtOpsGen.lean` (generated): what each SMT-LIB symbol of CPC builds.
