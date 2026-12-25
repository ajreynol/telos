; The order of the empty string, a constant of the solver, created after the first
; assertion is parsed.
(set-logic ALL)
(declare-fun k (Int) Int)
(declare-fun s (Int) String)
(assert (= (k 0) 5))
(assert (= (s 0) (s 1)))
(check-sat)
