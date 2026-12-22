; The learned literals are rewritten in the order they are learned.
(set-logic QF_LIA)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(assert (and (= a (- b c)) (<= 0 b) (<= b 10000) (= a 0)))
(check-sat)
