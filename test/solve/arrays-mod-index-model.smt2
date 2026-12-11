; the index (mod t 2) is eliminated with a skolem, whose value the model of the
; arrays takes from the arithmetic solver
(set-logic QF_ANIA)
(declare-fun m () (Array Int (Array Int Int)))
(declare-fun n () (Array Int (Array Int Int)))
(declare-fun b () Int)
(declare-fun o () Int)
(declare-fun t () Int)
(assert (= (store m b (store (select m b) o (select (select n b) o))) n))
(assert (= o (mod t 2)))
(check-sat)
