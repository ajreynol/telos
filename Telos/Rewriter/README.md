# `Telos/Rewriter/`: the rewriter

cvc5's `Rewriter` and its theory rewriters (`src/theory/rewriter.cpp`,
`src/theory/<theory>/*_rewriter.cpp`). Every rewrite is a certified step
(`Telos/Core/Step/`).

- `Rewriter.lean`: the driver (`rewriteWith`) and what each theory supplies
  (cvc5's `TheoryRewriter`); `Rewrite.lean`: `rewrite`, the driver with every
  theory's rewriter.
- `Theory/`: one rewriter per theory (`Arith.lean`, `Strings.lean`, ...).
- `Rules/`: the RARE rewrites in `Generated.lean`, generated from Logos's
  signature by `scripts/gen/rules.py` and matched on nodes by `Match.lean`.
  `Replay.lean` adds CPC reconstruction for proof export and rule tests.
- `Strings/`: the entailments the strings rewriter uses.

`docs/theory-rewriters.md` describes the rewriters; `docs/cvc5-map.md` lists
cvc5's files.
