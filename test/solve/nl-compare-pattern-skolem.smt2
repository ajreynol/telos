; ARITH_NL_COMPARISON on a skolem of a quantifier with a pattern: the conclusion
; of arith_abs_*, read back from Logos, keeps the pattern list (StringsCore.conclusionOf)
(set-logic UFNIA)
(declare-fun P (Int) Bool)
(declare-const y Int)
(assert (> y 1))
(assert (not (forall ((x Int)) (! (or (<= x 1) (P x) (> (* x y) y)) :pattern ((P x))))))
(check-sat)
