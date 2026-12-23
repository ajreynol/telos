; The reads over stores in the body are split on the indices
; (cvc5's computeProcessTerms), so that the read of b is a pattern.
(set-logic AUFLIA)
(declare-sort U 0)
(declare-const a (Array Int U))
(declare-const b (Array Int U))
(declare-const i Int)
(declare-const j Int)
(declare-const u U)
(assert (forall ((x Int)) (= (select (store (store b i u) j u) x) (select a x))))
(assert (not (= i 7)))
(assert (not (= j 7)))
(assert (not (= (select a 7) (select b 7))))
(check-sat)
