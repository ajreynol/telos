; Tester-guided expansion of the second binder exposes all integer fields.
(set-logic ALL)
(declare-datatype T ((ci (fieldInt Int)) (cb (fieldBool Bool))))
(declare-fun p (Int Int) Bool)
(assert (forall ((k Int) (d T))
  (=> ((_ is ci) d) (p k (fieldInt d)))))
(assert (not (p 3 4)))
(check-sat)
