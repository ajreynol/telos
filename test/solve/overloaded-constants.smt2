; Overloaded constants and functions, and a definition before a later declaration
; of a symbol in it: each ascription, numeral and definition has one meaning.
(set-logic ALL)
(declare-const c Int)
(define-fun p ((x Int)) Bool (= (+ x c) 0))
(declare-const c Real)
(declare-fun f (Int) Int)
(declare-fun f (Real) Int)
(assert (p 1))
(assert (= (as c Real) 2.0))
(assert (= (f 5) 1))
(assert (= (f 5.0) 2))
(check-sat)
