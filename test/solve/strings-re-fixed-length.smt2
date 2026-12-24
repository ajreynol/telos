; A member of a regular expression of a fixed length has that length: cvc5's
; eager reduction of `str.in_re`. Without the lemma, there is no answer.
(set-logic QF_SLIA)
(declare-const x String)
(assert (str.in_re x (re.++ (str.to_re "/-") ((_ re.loop 9 9) (re.union (str.to_re "-") (str.to_re "r") (str.to_re "w") (str.to_re "x"))))))
(assert (< 20 (str.len x)))
(check-sat)
