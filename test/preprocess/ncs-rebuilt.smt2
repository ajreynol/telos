; Applying f(0) = 0 to the argument of f(f(0)) exposes f(0) again.
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(assert (= (f 0) 0))
(assert (not (= (f (f 0)) 0)))
(check-sat)
