; Substitution builds the last child of a node first.
(set-logic QF_LIA)
(declare-fun b () Int)
(declare-fun a () Int)
(declare-fun c () Int)
(assert (and (= a (- b c))
 (or (= c 0) (and (= c 2500) (>= b 2500)) (and (= c b) (<= b 2500)))))
(check-sat)
