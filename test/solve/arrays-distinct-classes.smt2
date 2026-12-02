; two arrays the theory never compares (their disequality is UF's) get
; different defaults, as cvc5's model builder gives the classes of arrays that
; cannot become equal
(set-logic AUFNIA)
(declare-sort S0 0)
(declare-const a (Array Int S0))
(declare-const b (Array Int S0))
(assert (distinct b a))
(check-sat)
