; The value of a strict bound's delta counts the shared terms: (/ 0.0 0.0) is -1 in the model.
(set-logic ALL)
(assert (= 1.0 (* (/ 0.0 0.0) (/ 0.0 0.0) (/ 1.0 0.0))))
(check-sat)
