; The arithmetic check stops at its first conflict.
(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (= (+ (* x y) (* x y)) 4))
(check-sat)
