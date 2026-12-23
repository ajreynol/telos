; Preprocessing solves `b`, and its definition has an operator that the model
; evaluates only once it is rewritten.
(set-logic QF_ABV)
(declare-const y (_ BitVec 8))
(declare-const z (_ BitVec 8))
(declare-const w (_ BitVec 8))
(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const b (Array (_ BitVec 8) (_ BitVec 8)))
(declare-const c (Array (_ BitVec 8) (_ BitVec 8)))
(assert (= b (store b y z)))
(assert (= b (ite (bvsaddo #b10011000 w) a c)))
(check-sat)
