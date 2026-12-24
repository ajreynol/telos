; In the product of a division's elimination, an instantiation constant comes
; before the skolem of the division.
(set-logic UFNIA)
(declare-fun a () Int)
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (or (<= x 3) (<= (div a x) (- 0 1)))))
(assert (> a 100))
(assert (= (f a) 0))
(check-sat)
