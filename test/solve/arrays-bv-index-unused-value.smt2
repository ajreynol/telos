; The SAT assignment has no bits for u, which the model gives an unused value: the
; indices #b111 and (bvxor #b001 u) must be compared by a split.
(set-logic QF_AUFBV)
(declare-const x (_ BitVec 3))
(declare-const y (_ BitVec 3))
(declare-const u (_ BitVec 3))
(declare-const a (Array (_ BitVec 3) (_ BitVec 3)))
(declare-const b (Array (_ BitVec 3) (_ BitVec 3)))
(declare-fun f ((_ BitVec 3)) (_ BitVec 3))
(assert (distinct (select a #b111) (select b (bvxor #b001 u))))
(assert (not (bvult (select b (f y)) x)))
(assert (= (select b y) x))
(check-sat)
