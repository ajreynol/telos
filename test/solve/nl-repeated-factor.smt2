; A repeated factor gets its value first: the equation is then linear in a.
(set-logic QF_NRA)
(declare-const a Real)
(declare-const b Real)
(assert (= 1.0 (* b b a)))
(check-sat)
