; A satisfying assignment to the Boolean guards and BV equalities gives a
; checked model of the input.
(set-logic ALL)
(declare-const p Bool)
(declare-const q Bool)
(declare-const v (_ BitVec 4))
(assert (or (= v #x1) p))
(assert (or (= v #x2) q))
(check-sat)
