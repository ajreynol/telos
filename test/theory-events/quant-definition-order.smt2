; The sides of an equality in the body of a function definition are ordered by
; the node ids of cvc5, which builds an instance when it expands the function.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun g (Int Int) Int)
(declare-fun p (Int) Bool)
(define-fun c () Int 7)
(define-fun h ((z Int)) Int (f z))
(define-fun k ((x Int) (y Int)) Bool (=> (p x) (= (g x y) (h (+ y 1)))))
(assert (forall ((x Int) (y Int)) (! (=> (k x y) (= (h x) (g y c))) :pattern ((g x y)))))
(assert (p 1))
(assert (= (g 1 2) (f 3)))
(assert (not (= (f 1) (g 2 7))))
(check-sat)
