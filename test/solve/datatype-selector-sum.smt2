; A selector of a constructor term is the constructor's argument as it is. The
; order of the sum's monomials is that of the declarations, `g` before `f`.
(set-logic ALL)
(declare-sort T 0)
(declare-fun g (T) Int)
(declare-fun f (T) Int)
(declare-datatypes ((D 0)) (((c (s Int) (r Int)))))
(declare-const a T)
(declare-const x D)
(assert (or (= x (c 0 (+ (g a) (f a)))) (= x (c 1 (+ (g a) (f a))))))
(assert (not (= (r x) (+ (g a) (f a)))))
(check-sat)
