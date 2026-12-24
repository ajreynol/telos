; the body of a definition is rewritten before it is instantiated: the ranges are
; conjunctions, and the condition `skip` a disjunction, when the terms are flattened
(set-logic UFLIA)
(declare-fun g (Int) Int)
(declare-fun r (Int Int) Bool)
(define-fun range ((x Int)) Bool (and (<= 1 x) (<= x 100)))
(define-fun inv ((x Int) (skip Bool)) Bool (=> (or (= skip true) (<= 1 100)) (range x)))
(define-fun bounds ((x Int) (skip Bool)) Bool (=> (not (= skip true)) (and (range (g x)) (range x))))
(assert (forall ((x Int) (i Int) (j Int)) (! (=> (and (and (and (inv x true) (inv i true)) (inv j true)) (and (and (<= (g 0) i) (<= i (g 1))) (and (<= (g 2) j) (<= j (g 3))))) (r (+ x i) j)) :pattern ((r x i) (r i j)))))
(assert (forall ((x Int) (i Int)) (! (=> (r x i) (and (bounds x false) (and (< (g i) x) (< (g x) i)))) :pattern ((r x i)))))
(assert (not (r 2 3)))
(check-sat)
