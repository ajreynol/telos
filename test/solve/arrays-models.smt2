; telos: --dump-models
; the models of arrays: a default per class of arrays that may become equal,
; stored to at the index of each read
(set-logic QF_AUFLIA)
(declare-fun a () (Array Int Int))
(declare-fun b () (Array Int Int))
(declare-fun i () Int)
(declare-fun j () Int)
(assert (= b (store a i 5)))
(assert (= (select a j) 3))
(assert (< i j))
(assert (not (= a b)))
(check-sat)
