; A product that rewriting leaves unchanged is a new node of the rewriter.
(set-logic QF_NIA)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(declare-const d Int)
(declare-const e Int)
(assert (and (>= (+ (* a b c) (* (- 0 1) (* a b d)) (- 0 1)) 0) (>= (+ (* e b c) (* (- 0 1) (* b c))) 0) (>= (+ (* b d) (* (- 0 1) (* e b d))) 0) (>= a 0) (>= b 0) (>= c 0) (>= d 0) (>= e 0)))
(check-sat)
