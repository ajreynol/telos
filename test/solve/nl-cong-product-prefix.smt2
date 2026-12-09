; Congruence under an n-ary product whose application is the prefix of
; another's: the equality engine merges (* a b) with the prefix of (* a b c),
; and the certificate's congruence step is over (* a b), not (* a b c).
(set-logic QF_NIA)
(declare-fun a () Int)
(declare-fun b () Int)
(declare-fun c () Int)
(declare-fun d () Int)
(assert (>= (+ (* a b) (* a c b) (- (* a d)) (- 1)) 0))
(assert (>= (+ d (- (* c d)) (- b)) 0))
(assert (>= a 0))
(assert (>= c 0))
(assert (>= d 0))
(check-sat)
