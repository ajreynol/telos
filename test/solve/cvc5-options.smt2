; telos: -q --sat-solver=cadical --strings-exp --decision=justification --no-produce-models
; The compatibility no-ops can be used alongside a regular safe-mode option.
(set-logic QF_LIA)
(set-option :simplification none)
(declare-const x Int)
(assert (and (> x 0) (< x 2)))
(check-sat)
