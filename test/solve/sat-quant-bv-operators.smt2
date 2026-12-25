; The model check of a quantified formula takes the overflow predicates and the
; derived comparisons and divisions as they are.
(set-logic ALL)
(declare-const c (_ BitVec 4))
(declare-const d (_ BitVec 4))
(assert (forall ((a (_ BitVec 4))) (not (bvsaddo d a))))
(assert (forall ((a (_ BitVec 4)) (b (_ BitVec 4))) (or (bvuge (bvadd d c) (bvor c a)) (= (bvor b d) #b0110) (bvsge #b0111 (bvsdiv a b)))))
(assert (forall ((a (_ BitVec 4))) (not (bvsmulo a (bvor c #b0001)))))
(check-sat)
