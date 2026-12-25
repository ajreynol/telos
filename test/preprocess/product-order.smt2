; The order of the products of a sum, which is that of the nodes cvc5's rewriter
; creates for them (`NodeOrder`): it creates one when it visits the product.
(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(declare-const d Int)
(declare-const e Int)
; of (> s t), cvc5 rewrites s first, as of (<= s t)
(assert (> (* y z) (* x y)))
(assert (> (+ (* a b) (* b b)) (+ a (* a a))))
; the product beside the sum is not visited before the sum
(assert (< (+ (* b c) a) (* a c)))
(assert (or (< (+ x (* z x) (* z z)) (* c d)) (> (- (* d d) a) (* a d))))
; a product that a pre-rewrite uncovers is visited there
(assert (< (ite (>= x y) (* e e) (* e e)) (- x (* e d))))
(check-sat)
