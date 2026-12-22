; a renamed binder (x!1) must not be captured by an inner one of that name, and
; its pattern is renamed too
(set-logic UFLIA)
(declare-fun P (Int Int Int) Bool)
(assert (forall ((x Int)) (let ((y x)) (forall ((x Int))
  (! (forall ((x!1 Int)) (! (P y x x!1) :pattern ((P y x x!1)))) :qid inner)))))
(assert (not (P 1 2 3)))
(check-sat)
