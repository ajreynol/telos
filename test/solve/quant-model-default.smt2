; A model of the quantified assertion is found and checked without --mbqi.
(set-logic UFLIA)
(declare-const i Int)
(assert (forall ((x Int)) (or (<= x 0) (> x i))))
(check-sat)
