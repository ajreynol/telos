; With no model, the quantifiers check of the last call runs after the lemmas of
; the nonlinear extension.
(set-logic UFNIA)
(declare-fun a () Int)
(declare-fun b () Int)
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (! (>= (* x (f x)) x) :pattern ((f x)))))(assert (= (* a a) 4))(assert (< (f a) 1))
(check-sat)
