; counterexample-guided instantiation: integers with coefficients, a datatype
(set-logic ALL)
(set-option :cegqi true)
(declare-datatypes ((List 0)) (((cons (head Int) (tail List)) (nil))))
(assert (exists ((y Int)) (forall ((x List)) (not (= (head x) (+ y 7))))))
(check-sat)
