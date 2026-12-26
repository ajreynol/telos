; in a logic with reals and without integers, a numeral is a real everywhere, also
; as an argument of a constructor or in an `ite`
(set-logic QF_UFDTLRA)
(set-option :produce-models true)
(declare-datatype D ((mk (sel Real))))
(declare-const d D)
(declare-const c Bool)
(assert (= d (mk (ite c 1 (- 3)))))
(assert (< (sel d) 1))
(check-sat)
(get-model)
(get-value ((sel d) (/ (sel d) 2)))
