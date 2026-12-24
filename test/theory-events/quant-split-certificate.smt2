; A step of the equality engine in a certificate is proved from its own explanation,
; without the clause that it is used to prove.
(set-logic UFNIA)
(declare-fun pow2 (Int) Int)
(assert (= (pow2 0) 1))
(assert (= (pow2 1) 2))
(assert (forall ((i Int) (j Int)) (=> (< i j) (< (pow2 i) (pow2 j)))))
(assert (not (forall ((s Int) (t Int)) (=> (and (>= s 0) (>= t 0)) (= (<= s (div 0 (pow2 t))) (= s 0))))))
(check-sat)
