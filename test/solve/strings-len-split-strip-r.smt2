; The split of an equality of strings at prefixes of the same length, where
; the one on the right ends inside of a constant (`SPLIT_EQ_STRIP_R`):
; `"ab" ++ z` and `z ++ "bc"` have different letters.
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (= (str.++ "ab" z x) (str.++ z "bcef" y)))
(check-sat)
