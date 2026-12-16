; A let that binds a name twice is refused (SMT-LIB's variables of a let are
; distinct), also when a binding is a numeral, which an earlier reader put in
; place before its elaborator saw the let. Found by anoieu: 4097ed6be31ed8c4
(set-logic ALL)
(declare-const x Int)
(assert (= x 5))
(assert (let ((a 1) (a x)) (not (= a 5))))
(check-sat)
