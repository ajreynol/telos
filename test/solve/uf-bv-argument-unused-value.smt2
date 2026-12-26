; The SAT assignment has no bits for u: the arguments of f must be compared by a
; split, not by values.
(set-logic QF_UFBV)
(declare-const x (_ BitVec 3))
(declare-const y (_ BitVec 3))
(declare-const z (_ BitVec 3))
(declare-const u (_ BitVec 3))
(declare-fun f ((_ BitVec 3)) (_ BitVec 3))
(assert (bvult (f (bvadd x z)) (bvmul (f u) (bvor y x))))
(assert (distinct #b010 (bvnot (bvadd z x))))
(check-sat)
