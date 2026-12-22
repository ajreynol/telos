; EXPECT: unsat
; The multi-trigger is kept as written when y could be eliminated.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-const a Int)
(assert (forall ((x Int) (y Int))
  (! (=> (= y (- x 1)) (= (f y) (f x)))
     :pattern ((f x) (f y)))))
(assert (not (= (f a) 0)))
(assert (= (f (- a 1)) 0))
(check-sat)
