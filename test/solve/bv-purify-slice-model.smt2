; Preprocessing solves the bvult as x := (concat #b0 @purify), the skolem
; being the purification of ((_ extract 6 0) x). The model must take the
; skolem's value from the bit-blaster to evaluate x's definition, not the
; default (from QF_BV/sage/app12/bench_3137.smt2, whose model was rejected).
(set-logic QF_BV)
(set-option :produce-models true)
(declare-fun x () (_ BitVec 8))
(assert (bvult ((_ sign_extend 8) x) #x0100))
(assert (= x #x2e))
(check-sat)
(get-model)
