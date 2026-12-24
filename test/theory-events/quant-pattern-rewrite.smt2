; The terms of a trigger are rewritten, as cvc5 rewrites them.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun g (Int Int) Int)
(declare-fun p (Int) Bool)
(assert (forall ((x Int) (y Int)) (! (=> (p x) (> (g x y) (f y))) :pattern ((g (+ x 0) (* 1 y))) :pattern ((p (- x 0)) (f y)))))
(assert (p 1))
(assert (< (g 1 2) (f 2)))
(check-sat)
