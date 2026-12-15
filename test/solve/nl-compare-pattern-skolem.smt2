; ARITH_NL_COMPARISON must preserve the skolem's quantifier pattern
; when building comparisons and products on nodes.
(set-logic UFNIA)
(declare-fun P (Int) Bool)
(declare-const y Int)
(assert (> y 1))
(assert (not (forall ((x Int)) (! (or (<= x 1) (P x) (> (* x y) y)) :pattern ((P x))))))
(check-sat)
