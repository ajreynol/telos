; the binder of a macro must not capture the variable of its argument
; (captured, the first assertion would only say (P 3 3))
(set-logic UFLIA)
(declare-fun P (Int Int) Bool)
(define-fun f ((x Int)) Bool (forall ((y Int)) (P x y)))
(assert (forall ((y Int)) (=> (> y 2) (f y))))
(assert (not (P 3 4)))
(check-sat)
