; counterexample-guided instantiation of a quantifier whose body rebinds one of
; its variables: the others are still replaced under that binder
(set-logic LRA)
(assert (not (exists ((a Real)) (forall ((b Real))
  (exists ((c Real)) (exists ((a Real)) (forall ((b Real))
    (exists ((c Real)) (and (not (= (+ b c) 0)) (xor (not (= a 0)) (> c 0)))))))))))
(check-sat)
