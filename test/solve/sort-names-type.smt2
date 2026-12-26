; `Type` is a name like others, although Eunoia declares a sort with it: `x` is a
; constant of the datatype. (telos took it for a sort, and each assertion for the
; one before it.)
(set-logic ALL)
(set-option :produce-models true)
(declare-datatypes ((Type 0)) (((a) (b))))
(declare-const x Type)
(declare-const p Bool)
(assert (not p))
(assert (not (= x a)))
(check-sat)
(get-value (x p))
