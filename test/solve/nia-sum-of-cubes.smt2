; Bounds inferred for monomials, tried in the order of cvc5's node ids.
(set-logic QF_NIA)
(declare-fun x () Int)
(declare-fun y () Int)
(declare-fun z () Int)
(assert (= (+ (* x x x) (* y y y) (* z z z)) 7))
(check-sat)
