; a constant made while solving is newer than a term of the input
(set-logic UFNIA)
(declare-fun mul (Int Int) Int)
(declare-fun clip (Int) Int)
(assert (forall ((x Int) (y Int)) (! (= (mul x y) (* x y)) :pattern ((mul x y)))))
(assert (forall ((x Int)) (! (=> (<= 0 x) (= x (clip x))) :pattern ((clip x)))))
(assert (not (= (clip (mul (clip (mul 512 512)) 4)) (clip (mul (mul 512 512) 4)))))
(check-sat)
