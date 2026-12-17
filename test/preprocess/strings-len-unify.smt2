; The first three equalities force concatenation components to be empty.
; The last has no length constraint that would justify dropping a component.
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(declare-const w String)
(assert (= x (str.++ y x z)))
(assert (= (str.++ w y x z) (str.++ x y)))
(assert (= (str.substr x 0 1) (str.++ x w)))
(assert (= (str.++ w y) (str.++ x z)))
(check-sat)
