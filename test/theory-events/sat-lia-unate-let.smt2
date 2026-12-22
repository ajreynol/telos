; A nested sum of terms bound by one `let`: the parser creates them where they are bound.
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const w Int)
(assert (let ((a (ite (< x 0) (+ x 32) x)) (b (ite (< y 0) (+ y 32) y)) (c (ite (< z 0) (+ z 32) z)) (d (ite (< w 0) (+ w 32) w)))
  (<= (+ (+ a b) (+ c d)) 7)))
(check-sat)
