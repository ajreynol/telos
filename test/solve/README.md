# Solving, as an SMT solver

Each `NAME.smt2` is a script that `telos NAME.smt2` runs as cvc5 would
(`Telos/Frontend/Run.lean`); `NAME.expected` is its standard output. A line
`; telos: OPTIONS` gives the options to run it with (`--dump-models`). A
script's first comment, when it has one, says what it tests.

- The front end: `commands` (the errors cvc5 gives without model or proof
  generation, `echo`, `get-info`), `check-sat-assuming*` (not supported, in any
  mode), `cvc5-options`, `resource-limit`,
  `unknown-reason` (an `unknown`, with `:reason-unknown`; telos says why on
  standard error), and the SMT-LIB notations read as cvc5 reads them:
  `notations`, `notations-binder`, `define-fun-numerals`, `numerals-*`, `dotted-symbols`,
  `let-pattern`, `empty-pattern`, `overloaded-*`, `nested-definitions`, `quoted-names`, `sort-names-*`, and binders renamed so that they capture
  no variable of a `let` value or a macro argument (`binders`,
  `quoted-binder-rename`, `binder-rename-*`). telos rejects a `let` that binds
  a name twice (`let-repeated-numeral`).
- Models (printed as cvc5 prints them, and checked against the input;
  `scripts/check/models.py` checks the printed text with cvc5):
  `models`, `dump-models`, `model-preprocessed`, `arrays-models`,
  `arrays-bool-index`, `arrays-string-index`, `arrays-distinct-classes`, `bv-purify-slice-model`,
  `opaque-bv-unknown`, `seq-nth-out-of-bounds`, `set-choose`,
  `set-choose-string`, `sequence-pattern-values`, `signed-values`, `tuples`, `tuple-outputs`,
  `model-defaults`, `finite-model-defaults`, `model-query-functions`, `model-query-casts`, `model-auxiliary-functions`,
  `model-sequence-domain`, `model-sort-applications`.
- Theories: arrays (`arrays-row-unsat`), bit-vectors (`opaque-bv-arrays`,
  `distinct-blast`, `bv-shared-sum`), arithmetic with functions
  (`shared-equality-explained`), nonlinear arithmetic (`nl-compare-pattern-skolem`,
  `nl-flatten-cyclic-subst`, `nl-cong-product-prefix`), sets (`set-choose-unsat`), sequences
  (`sequences`, `sequences-singleton-alphabet`), strings (`strings-*`,
  `proj-issue779-2-extr`), datatypes (`datatype-selector-sum`, `datatypes-many-classes`,
  `datatypes-long-list`), tuples (`tuples-unsat`).
- Quantifiers: `alpha-equiv`, `alpha-equiv-mixed-bv`, `cegqi-*`, `enum-inst`,
  `quant-alpha-skolem`, `quant-dt-split`, `quant-datatype-expand-*`,
  `quant-subst-patterns`, `quant-bv-overflow*`, `sat-quant-bv-operators`.
- `proof-*`: `unsat` answers whose full CPC proofs (`--dump-proofs`) go through
  preprocessing, the CNF translation, a theory (Boolean, UF, LRA, LIA,
  datatypes, sequences, strings) and resolution. `scripts/check/full-proofs.py
  test/solve/*.smt2` checks them with Ethos.
