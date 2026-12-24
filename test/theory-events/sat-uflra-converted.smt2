; A term with an integral real constant is numbered when the constant is converted.
(set-logic QF_UFLRA)
(declare-fun f (Real) Real)
(declare-fun x () Real)
(declare-fun y () Real)
(assert (= (f (+ x 1.0)) (f y)))
(assert (or (= (f (f (+ y 2.0))) (f (+ x 1.0))) (= (f x) (f (f (* 3.0 y))))))
(assert (not (= x y)))
(check-sat)
