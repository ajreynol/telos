; The divisor's purification skolem is created before the quotient's.
(set-logic ALL)
(declare-const a Real)
(declare-const b Real)
(assert (> (mod (to_int a) (to_int b)) 0))
(check-sat)
