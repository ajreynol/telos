; A propagation is explained by literals asserted before it.
(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (= (+ (* 3 (* x y y)) (* 3 (* x y)) (* x y y)) 13))
(assert (> (+ (* (- 1) (* x y y)) (* x y) (* x y y)) 9))
(check-sat)
