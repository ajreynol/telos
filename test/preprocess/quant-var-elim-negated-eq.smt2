(set-logic BV)
(assert (forall ((x Bool) (y Bool) (z Bool))
  (or (= x (or (not y) z)) (= x (not z)) (= y (not z)))))
(check-sat)
