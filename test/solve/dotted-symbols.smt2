; a symbol may contain `.` or `/` (Verus writes `lib!config.SIZE.?`): it is not
; a real literal, so the numerals it is compared with stay integers
(set-logic UFLIA)
(declare-fun lib!config.A.? () Int)
(declare-fun lib!config.B.? () Int)
(declare-fun a/b () Int)
(declare-fun p (Int) Bool)
(assert (forall ((x Int)) (= (p x) (and (= lib!config.A.? 1) (= lib!config.B.? 2) (= a/b 3)))))
(assert (= lib!config.A.? 1))
(assert (= lib!config.B.? 2))
(assert (= a/b 3))
(assert (not (p 0)))
(check-sat)
