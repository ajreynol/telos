; Alpha-equivalence across different binder sorts and swapped bvadd arguments.
(set-logic ALL)
(declare-sort U 0)
(declare-fun P (U (_ BitVec 8)) Bool)
(assert (forall ((u U) (x (_ BitVec 8))) (P u (bvadd x #x01))))
(assert (not (forall ((y (_ BitVec 8)) (v U)) (P v (bvadd #x01 y)))))
(check-sat)
