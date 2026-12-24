; the variables pulled by prenexing are new, so that they come after those of the
; input in a product or sum; and so are those of the conjuncts of a quantifier
(set-logic UFNIA)
(declare-fun p (Int Int) Bool)
(declare-fun q (Int) Bool)
(assert (forall ((x Int)) (or (q x) (forall ((y Int)) (or (p x y) (not (forall ((k Int)) (! (p (* y k) (+ y k)) :pattern ((p k k))))))))))
(assert (forall ((a Int)) (and (or (q a) (not (forall ((b Int)) (! (p (* a b) b) :pattern ((p b b)))))) (p a 0))))
(assert (not (q 0)))
(check-sat)
