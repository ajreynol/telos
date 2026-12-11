; Boolean propagation learns from a negation of an atom that the rewriter
; changes: its double negation is proven by its own rule
(set-logic QF_LRA)
(declare-fun s () Real)
(declare-fun c () Real)
(assert (and (<= (* (/ 400 441) c) s)
             (or (not (<= (* (/ 400 441) c) s)) (not (<= s (* (/ 400 441) c))))
             (<= (* 2 s) c) (<= 0 c)))
(check-sat)
