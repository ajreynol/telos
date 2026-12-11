; Regex equality becomes equality of membership for every string (RE_EQ_ELIM).
; The input stays symbolic so the resulting quantifier remains visible.
(set-logic ALL)
(declare-const s String)
(declare-const t String)
(assert (= (re.* (str.to_re s)) (re.* (str.to_re t))))
(check-sat)
