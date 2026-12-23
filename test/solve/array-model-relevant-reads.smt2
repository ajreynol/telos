; The second literal of the disjunction is not asserted: the value that the
; bit-blaster gives its read of `a` is not one that the model has to have.
(set-logic QF_ABV)
(declare-const x (_ BitVec 1))
(declare-const y (_ BitVec 1))
(declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
(assert (bvslt (select a x) x))
(assert (or (bvsgt y #b1) (bvsaddo (select a y) y)))
(check-sat)
