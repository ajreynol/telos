; in a logic with integers, a numeral is an integer, and is cast next to a real
(set-logic ALL)
(declare-const x Real)
(declare-const n Int)
(declare-const c Bool)
(assert (let ((y 5)) (and (< n y) (> x y))))
(assert (= x (ite c 1 (+ n 1))))
(check-sat)
