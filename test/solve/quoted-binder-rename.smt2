; Report the quoted name of the variable that the inner binder would capture.
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun c () Int)
(assert (forall ((|#x!1| Int)) (let ((y (f |#x!1|))) (forall ((|#x!1| Int)) (> (+ y (f |#x!1|)) c)))))
(assert (< (+ (f 3) (f 3)) c))
(check-sat)
