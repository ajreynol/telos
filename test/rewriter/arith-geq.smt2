; Each case of the normal form of an inequality (`normalizeGeq`): the sign of the
; leading coefficient, integer or real sides, an integral or fractional bound
(set-logic ALL)
(declare-const x Int)
(declare-const y Int)
(declare-const r Real)
(declare-const s Real)
; integers
(simplify (>= (* 2 x) (+ (* 4 y) 6)))
(simplify (>= (* 2 x) (+ (* 4 y) 5)))
(simplify (>= (* (- 2) x) (+ (* 4 y) 6)))
(simplify (>= (* (- 2) x) (+ (* 4 y) 5)))
(simplify (<= (* 3 x) 7))
(simplify (< (* 3 x) 7))
; real sides with integer leaves
(simplify (>= (to_real x) 2.0))
(simplify (>= (to_real x) (/ 5.0 2.0)))
(simplify (>= (* (- 2.0) (to_real x)) 4.0))
(simplify (>= (* (- 2.0) (to_real x)) (/ 1.0 3.0)))
(simplify (>= (+ (* (/ 1.0 2.0) (to_real x)) (* (/ 1.0 3.0) (to_real y))) 1.0))
; reals
(simplify (>= (* 2.0 r) (+ s 1.0)))
(simplify (>= (* (- 2.0) r) (+ s 1.0)))
(simplify (>= (+ r (to_real x)) (/ 1.0 2.0)))
; constant differences
(simplify (>= (+ x 1) x))
(simplify (>= r (+ r 1.0)))
