; Splitting the second binder exposes the selector's field to E-matching.
(set-logic ALL)
(declare-datatype Box ((box (val Int))))
(declare-fun p (Int Int) Bool)
(assert (forall ((i Int) (b Box)) (p i (val b))))
(assert (not (p 3 4)))
(check-sat)
