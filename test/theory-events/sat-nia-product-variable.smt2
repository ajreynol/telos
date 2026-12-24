; The factors of a product are not variables of the linear solver.
(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (<= (+ (* (- 1) (* y z)) (* 2 (* x x y))) 16))
(assert (= (+ (* y z) (* x y) (* x z)) (- 5)))
(assert (>= (+ z (* 2 x) (* x z)) 1))
(check-sat)
