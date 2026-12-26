; The definition is about the constant declared before it, not the one after.
(set-logic ALL)
(declare-const c Int)
(define-fun p ((x Int)) Bool (= (+ x c) 0))
(declare-const c Real)
(assert (p 1))
(assert (not (= (as c Int) (- 1))))
(check-sat)
