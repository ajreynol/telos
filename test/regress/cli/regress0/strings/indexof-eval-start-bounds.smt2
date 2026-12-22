; EXPECT: unsat
; Start positions at, past and far past (2^32) the length of the string.
(set-logic QF_SLIA)
(assert (or
  (not (= (str.indexof "AB" "" 2) 2))
  (not (= (str.indexof "AB" "B" 2) (- 1)))
  (not (= (str.indexof "AB" "" 3) (- 1)))
  (not (= (str.indexof "B" "B" 4294967296) (- 1)))
  (not (= (str.indexof "AB" "" 4294967296) (- 1)))
  (not (= (str.indexof "AB" "B" 4294967297) (- 1)))))
(check-sat)
