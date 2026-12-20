; Arithmetic casts in value queries follow the same rules as assertions.
(set-logic ALL)
(set-option :produce-models true)
(declare-const x Int)
(assert (= x 3))
(assert (= (/ x 0) 6))
(check-sat)
(get-value ((/ x 0) (/ x 2) (+ x (/ 1 2)) (< x (/ 7 2))))
