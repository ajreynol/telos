; telos: -q --sat-solver=minisat --decision=justification --no-produce-models
; cvc5's options in safe mode, as cvc5 accepts them (`Cvc5Opts.lean`): common
; ones, and one regular one (`--decision` is common, `--sat-solver` too)
(set-logic QF_LIA)
(set-option :simplification none)
(declare-const x Int)
(assert (and (> x 0) (< x 2)))
(check-sat)
