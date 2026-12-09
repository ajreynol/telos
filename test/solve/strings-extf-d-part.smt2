; a fact of `STRINGS_EXTF_D` that is a part of its last premise, substituted
; and rewritten: `r` is `(str.++ "ab:cd:x7:ef:" c ":gh/Ij")`, so
; `(not (str.in_re r R))` rewrites to `(not (or (= c "") (str.in_re c D)))`,
; and the solver infers `(not (str.in_re c D))`, which the unfolding of the
; second membership contradicts (`not_or_elim`, as cvc5's `convertAndElim`)
(set-logic QF_SLIA)
(declare-const r String)
(assert (not (str.in_re r (re.++ (str.to_re "ab:cd:") (re.* (re.union (re.range "a" "z") (re.range "0" "9") (str.to_re "-"))) (str.to_re ":ef:") (re.union (str.to_re "") ((_ re.loop 2 2) (re.range "0" "9"))) (str.to_re ":gh/Ij")))))
(assert (str.in_re r (re.++ (str.to_re "ab:cd:") (re.inter (re.* (re.union (re.range "a" "z") (re.range "0" "9") (str.to_re "-"))) (re.++ re.allchar (str.to_re "7"))) (str.to_re ":ef:") (re.union (str.to_re "") ((_ re.loop 2 2) (re.range "0" "9"))) (str.to_re ":gh/Ij"))))
(assert (str.in_re r (re.++ (str.to_re "ab:cd:x7:") (re.* re.allchar))))
(check-sat)
