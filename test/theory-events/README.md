# Theory-engine tests

Each `NAME.smt2` is a benchmark for `telos --theory-events`:

- `NAME.expected` is telos's output (the events, then the answer, or the error),
  checked by CI;
- `NAME.cvc5` is cvc5's trace, recorded with the reference build of the cvc5
  pin (`cvc5.toml`, `[reference]`):
  `cvc5 --safe-mode=safe --ee-mode=central --sat-solver=minisat --produce-proofs -o theory-events NAME.smt2`
  (telos ports MiniSat; cvc5's default SAT solver is CaDiCaL). Record them all
  again when the pin moves.

`scripts/fuzz/solve.py --recorded --strict test/theory-events/*.smt2` compares the two
without cvc5, as CI does: every supported case has the same events as cvc5.
The `sat-*` cases have SAT structure, which telos's SAT solver (a port of
cvc5's MiniSat) solves, with the logic's decision mode:
stop-only for QF_LRA (`sat-lra-ite` has skolem definitions that become
relevant, `sat-lra-ite-unsat` is a certified `unsat` with them), and justification where the script sets it
(`sat-uf-justification`). Their `sat` answers are certified by
the model check, with the arithmetic solver's values. An `unsat` of the SAT solver is
certified by the certificate of its refutation (`sat-or-unsat`; `sat-dt-lemmas*`
need the certificates of datatypes lemmas, `sat-lra-unsat*` the Farkas
certificates of arithmetic conflicts and lemmas, and `sat-lia-unsat` and
`sat-lia-dio-conflict` those of branches and of the Diophantine solver's
conflicts). `sat-lia-*` have branch and bound (`sat-lia-branch`), the
Diophantine solver's cuts (`sat-lia-dio-cut`, with the `pop` of its
speculative scope) and conflicts. `sat-uflra-*` combine UF and arithmetic:
a split of the care graph (`COMBINATION_SPLIT`) that arithmetic then refutes
(`sat-uflra-split-unsat`), and a model with the values of arithmetic for the
classes of the equality engine (`sat-uflra-model`); `sat-uflia-split*` the
same over integers. `sat-dtlia-*` have datatypes with integer fields (`sat-dtlia-fresh-dependent`: a
fresh value that a constructor term depends on): values
of arithmetic applications evaluated from their arguments (`sat-dtlia-model`),
fresh values of datatypes with integer fields (`sat-dtlia-fresh`), datatypes'
split skipped after arithmetic's lemma (`sat-dtlia-needcheck`), and a shared
disequality that rewrites to `true` (`sat-dtlia-constant-fact`). With `--proofs`,
the refutation of each `unsat` is also checked by Ethos.

The `*-unate-*` cases check the order of the disjuncts of unate lemmas, which
is cvc5's order of node ids (`NodeOrder`): of the nodes a rewrite creates
(`sat-uflia-unate-rewrite`), and of an equality split into two inequalities,
over integers (`sat-lia-unate-split`) and over reals (`sat-lra-unate-split`);
of the values of a `let` in a nested sum (`sat-lia-unate-let`), of substitution
(`sat-lia-unate-subst`), of the learned literals (`sat-lia-unate-learned`), of
theory preprocessing (`sat-lia-unate-purify`), and of the terms that the rewriter
leaves unchanged but cvc5 builds again: an atom with an integral constant
(`sat-lra-unate-constant`) and a product (`sat-nia-unate-product`).
`sat-nra-bound-order` checks the order in which the nonlinear extension multiplies
the bounds of a term.
`sat-nia-one-conflict`, `sat-nia-explain-before` and `sat-nia-product-variable`
check that the arithmetic check stops at its first conflict, that a propagation is
explained by the literals asserted before it, and that a product is one variable
of the linear solver.
`sat-nia-zero-product` and `sat-uflra-converted` check the node ids of the terms
beside a zero product, and of those with an integral real constant.
The `quant-*` cases have quantified formulas. The terms cvc5 creates for them, and
the order of their node ids: a trigger in a `define-fun`
(`quant-definition-trigger`), the instances of definitions
(`quant-definition-order`), the terms of a trigger, rewritten
(`quant-pattern-rewrite`), an equality of datatypes (`quant-datatype-equality`)
and a division with an instantiation constant (`quant-div-product`). `quant-last-call`
runs the quantifiers check after the lemmas of the last call, and
`quant-split-certificate` needs the steps of the equality engine in its certificate.
The body of a definition is rewritten before it is instantiated
(`quant-definition-body`), the variables pulled by prenexing and those of miniscoped
conjuncts are new (`quant-new-variables`), and a constant made while solving is newer
than a term of the input (`quant-constant-order`). The empty string is a constant of the
solver, created after the first assertion is parsed (`sat-string-empty-order`).
`quant-cegqi-ite-atoms` instantiates with the atoms of a counterexample lemma that
preprocessing gives an `ite`'s skolem, and `quant-cegqi-nested-phase` sends the
phases of the counterexample literals after the lemmas of the nested formulas. `uflia-late-declaration` has symbols
declared after an assertion, and `sat-dt-pending-lemmas` several lemmas of one datatypes
check, sent one at a time.
`sat-lia-constant-merge` has a conflict of the central equality engine in a pure
arithmetic logic (`EQ_CONSTANT_MERGE`), before the simplex's.
`sat-sets-*` exercise the theory of sets (`Telos/Solver/Theory/Sets/TheorySetsPrivate.lean`): the
disequality lemma `SETS_DEQ` (`sat-sets-deq`), with the upward closure and the
proxies (`sat-sets-up-closure`), a conflict of a member of a set equal to the
empty set during the search (`sat-sets-mem-eq-conflict`), and certified `unsat`
answers whose refutations use the lemmas' and conflicts' certificates
(`Telos/Solver/Theory/Sets/LemmaProof.lean`, `EE.conflictOfSets`): with the downward closure
(`sat-sets-unsat-down-closure`) and the upward one (`sat-sets-unsat`).
