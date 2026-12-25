; cvc5's rewriter makes a unit sequence of a constant a constant, a node created
; after the input's: the equalities over it come second.
(set-logic ALL)
(declare-fun x () (Seq Int))
(declare-fun y () (Seq Int))
(declare-fun s () (Seq Real))
(declare-fun t () (Seq Real))
(assert (not (= (= x (str.update x 2 (seq.unit 1))) (= x (str.update x 2 (str.update x 0 y))))))
(assert (not (= (= s (seq.++ (seq.unit 1.0) t)) (= s (seq.++ t t)))))
(check-sat)
