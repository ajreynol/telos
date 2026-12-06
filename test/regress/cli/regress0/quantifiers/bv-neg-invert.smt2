; EXPECT: unsat
(set-logic ALL)
(declare-const r (_ BitVec 8))
(declare-fun P ((_ BitVec 8)) Bool)
(assert (forall ((x (_ BitVec 8))) (=> (= (bvneg x) r) (P x))))
(assert (not (P (bvneg r))))
(check-sat)
