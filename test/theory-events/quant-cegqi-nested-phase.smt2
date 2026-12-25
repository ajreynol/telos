; The counterexample literals of nested formulas get their phase after the
; lemmas of all of them.
(set-logic LRA)
(declare-const a Real)
(assert (forall ((x Real)) (=> (< x a) (exists ((y Real)) (and (< x y) (< (+ y y) (+ x a (- 1.0))))))))
(assert (< 0.0 a))
(check-sat)
