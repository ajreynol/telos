; overloaded names, resolved by the sorts and the number of the arguments:
; `(f x)` is the unary `f`, not a partial application of the binary one, and
; `(c 0)` is the constructor
(set-logic QF_UFDTLIA)
(set-option :produce-models true)
(declare-datatypes ((D 0)) (((c (val Int)) (d))))
(declare-fun f (Int) Int)
(declare-fun f (Bool) Int)
(declare-fun f (Int Int) Int)
(declare-fun c (Int Int) Int)
(declare-fun c (D) Bool)
(declare-const x Int)
(assert (c (c 0)))
(assert (not (c d)))
(assert (= (f x) 1))
(assert (= (f true) 2))
(assert (= (f x x) (c x x) 3))
(check-sat)
(get-value ((f x) (f true) (f x x) (c x x) (c (c 0)) (c d)))
