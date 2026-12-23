; `(= y "")` from `(= (str.++ y y) "")` (`STRINGS_I_CYCLE_E`) is a part of the
; extended rewrite of its premise.
(set-logic ALL)
(declare-const y String)
(assert (str.<= (str.++ y y) y))
(assert (str.is_digit y))
(check-sat)
