; Alpha-equivalent formulas under a skolem: after skolemizing x, the formulas
; over y and z are alpha-equivalent, and the skolem's formula binds y and z
; too. CPC's renaming keeps the skolem (its arguments are :opaque).
(set-logic UF)
(declare-sort D 0)
(declare-sort P 0)
(declare-fun m (D P) Bool)
(assert (not (forall ((x D)) (= (exists ((y P)) (m x y)) (exists ((z P)) (m x z))))))
(check-sat)
