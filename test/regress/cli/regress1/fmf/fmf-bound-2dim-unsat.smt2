; EXPECT: unsat
(set-logic ALL)
(set-option :fmf-bound true)
(declare-fun P (Int Int) Bool)
(declare-fun Q (Int Int) Int)
(declare-const a Int)
(assert (> a 10))

; The range for y depends on x, which is declared second.
; Q has no ground occurrence, so the user trigger yields no instance.
(assert (forall ((y Int) (x Int))
  (! (=> (and (<= a x) (<= x (+ a 5)) (<= 14 y) (<= y (+ 7 x)))
         (P x y))
     :pattern ((Q x y)))))
(assert (not (P a 14)))

(check-sat)
