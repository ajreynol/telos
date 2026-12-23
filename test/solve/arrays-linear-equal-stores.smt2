; The arrays are linear, so the reads of a store at the indices of the array it
; is made from are left to the model.
(set-logic QF_ALIA)
(declare-const a (Array Int Int))
(declare-const b (Array Int Int))
(declare-const c (Array Int Int))
(declare-const d (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(declare-const k Int)
(assert (or (= (store a j 0) (store (store c k j) k 1)) (= (store a i 2) d)))
(assert (or (= k 2) (= (store a i k) (store b (+ i 1) 0))))
(check-sat)
