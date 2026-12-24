; A constant with a `\` that is not an escape sequence: six characters. In the
; proof the `\` is written `\u{5c}`, else Ethos reads the constant as "A".
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (= x (str.++ "\u{5c}u{41}" y)))
(assert (= (str.len x) 5))
(check-sat)
