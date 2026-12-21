# `Telos/Core/`: terms and certified steps

The first layer; it has no cvc5 counterpart but `Node/`. Every other layer
builds on it.

- `Node/` defines terms (`Node`, `TypeNode`, kinds), shared traversals,
  typing and printing. `ToEo` gives their meaning as Logos terms. The
  reader comparison and tests use the inverse translation in
  [`ReaderCheck/Node/OfEo.lean`](../../ReaderCheck/Node/OfEo.lean).
  [`CheckedType.lean`](Node/CheckedType.lean) checks native sorts. Its
  [soundness proof](../../verification/TelosProofs/Core/Node/CheckedTypeSound.lean)
  belongs to the verification project.
- `Step/` defines the certificates for rewriting. `Certified.lean` records
  the results of native checks on nodes, including typing checks. The
  proofs in `verification/TelosProofs/Core/Step/` establish soundness and
  relate these checks to the semantics of the translated terms.
  [`Rule.lean`](Step/Rule.lean) maps rewrite choices to native `RuleId` labels.
  [`RuleToCpc.lean`](Step/RuleToCpc.lean) converts them to `Eo.CRule` for checking.
  [`StaticCommands.lean`](Step/StaticCommands.lean) supplies the CPC
  specifications of template and theory steps to verification and tests.
- `Native/` contains literal evaluation. The evaluator and the checker
  share [`Primitives.lean`](Native/Primitives.lean). The checker also uses
  `LogosNative`, `Native.LogosStrings` and the generated SMT operations.
- `Template.lean`, `Template/`: template rules, the RARE rules whose program
  builds their conclusion from their arguments with no condition
  (`scripts/gen/templates.py` generates `Rules.lean` and the separate
  mappings to and from CPC identifiers in `RuleIds.lean`).
- `Proof/` emits and prints CPC proof steps directly from nodes and sorts.
  Shared subterms have one definition across steps and resolution lists.
- `Theory/<theory>/`: one theory's helpers that the steps share, such as
  arithmetic's polynomial normal form (`Arith/PolyNorm.lean`, cvc5's
  `rewriter::Sum`) and string entailments. Both these helpers and
  `Step.Certified` must build without any imports of Logos, even indirectly.
- `RuleNames.lean` contains the generated labels and their printed names.
  `Sexp.lean` parses native S-expressions. `Profile.lean` supports profiling.

Import the translations (`Telos.Core.Node.ToEo` and `Telos.Core.Node.TypeToEo`),
`Telos.Core.Node.SmtTypeFast` and `Telos.Core.Step.StaticCommands` directly
in verification or tests. The `Telos` module leaves them out. The independent
checker in [`TelosTests/Check/`](../../TelosTests/Check/) uses the same term
operations as [`ReaderCheck/`](../../ReaderCheck/).
