; A product with a zero factor is rewritten before its other factors.
(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (or (>= (* 0 (+ (* y x) (* z y))) (* z y)) (>= (+ (* z y) (* y x)) 4)))
(assert (<= (+ y x) (* 2 z)))
(assert (>= (* x y) 1))
(check-sat)
