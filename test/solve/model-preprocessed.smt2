; Model validation uses the preprocessed conjunction for the quantified assertion
; and the solved definition to recover x in the model.
(set-logic LIA)
(set-option :produce-models true)
(declare-const x Int)
(assert (= x 17))
(assert (forall ((y Int)) (= (+ y x) (+ x y))))
(check-sat)
(get-value (x))
