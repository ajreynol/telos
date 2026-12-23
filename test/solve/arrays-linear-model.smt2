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
(assert (= 1 (select b 3)))
(assert (or (= d a) (= c (store (store c j j) 3 j))))
(check-sat)
