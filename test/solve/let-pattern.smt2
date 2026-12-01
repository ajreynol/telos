; an annotated quantifier in the body of a `let` whose binding is an annotated
; quantifier too: the annotations are read in the `let` without its own
(set-logic UFLIA)
(declare-fun f (Int) Int)
(assert (let ((q (forall ((o Int)) (! (> (f o) 0) :pattern ((f o))))))
  (and q (forall ((p Int)) (! (> (f p) 1) :pattern ((f p)))) (< (f 2) 0))))
(check-sat)
