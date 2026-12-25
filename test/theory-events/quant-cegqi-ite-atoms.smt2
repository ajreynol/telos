; A counterexample lemma with an ite: its atoms are those of the lemma sent, in the
; order of node ids.
(set-logic LIA)
(declare-fun c () Int)
(declare-fun d () Int)
(assert (forall ((x Int) (y Int)) (or (> y 2) (> (ite (= d (+ y x)) (+ y d) d) c) (<= (+ x y) d))))
(check-sat)
