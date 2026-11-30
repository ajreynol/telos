; an empty `:pattern ()` is ignored (as cvc5's parser does): the quantifier
; keeps its automatic triggers
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-const a Int)
(assert (forall ((x Int)) (! (= (f x) (+ x 1)) :pattern ())))
(assert (not (= (f a) (+ a 1))))
(check-sat)
