; bit-vectors and arrays have no solver: their atoms are opaque to the SAT
; solver, with Boolean structure around them (no longer sent to the engine
; alone, which took only conjunctions of literals). A refutation that needs
; no bit-vector or array reasoning is `unsat`; else the answer is `unknown`.
(set-logic ALL)
(declare-const p Bool)
(declare-const q Bool)
(declare-const v (_ BitVec 4))
(declare-const r (Array Int Int))
(declare-fun f ((_ BitVec 4)) Int)
(assert (or (= v #x1) p))
(assert (or (bvult v #x2) q))
(assert (or (= (select r 0) 1) (not p)))
(assert (forall ((x (_ BitVec 4))) (= (f x) 0)))
(assert (not (= (f v) 0)))
(check-sat)
