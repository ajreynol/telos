; a bound variable that a `let` around it would capture is renamed; a quoted
; symbol keeps its bars around the new name (`|#x!1_1|`, not `|#x!1|_1`)
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-fun c () Int)
(assert (forall ((|#x!1| Int)) (let ((y (f |#x!1|))) (forall ((|#x!1| Int)) (> (+ y (f |#x!1|)) c)))))
(assert (< (+ (f 3) (f 3)) c))
(check-sat)
