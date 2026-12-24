; The model check of a quantified formula evaluates div and mod.
(set-logic NIA)
(declare-fun a () Int)
(declare-fun b () Int)
(assert (forall ((x Int)) (or (<= x (div a 3)) (> (* 2 x) (mod a 5)))))
(assert (forall ((x Int)) (or (<= x a) (> (* x b) (mod a 5)))))
(assert (> a 10))
(assert (> b 1))
(check-sat)
