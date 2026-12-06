; EXPECT: unsat
(set-logic ALL)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(declare-fun P ((_ BitVec 8)) Bool)
(assert (forall ((x (_ BitVec 8)))
  (=> (= (bvxor (bvnot x) a) b) (P x))))
(assert (not (P (bvnot (bvxor b a)))))
(check-sat)
