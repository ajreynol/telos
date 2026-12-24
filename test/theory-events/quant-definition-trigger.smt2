; The trigger of a quantified formula in a define-fun is kept.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun p (Int) Bool)
(define-fun ax () Bool (forall ((x Int)) (! (=> (p x) (> (f x) x)) :pattern ((f x)))))
(assert ax)
(assert (p 3))
(assert (< (f 3) 2))
(check-sat)
