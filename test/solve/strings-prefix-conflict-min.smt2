; Two memberships with different first characters (`STRINGS_PREFIX_CONFLICT_MIN`):
; only the first component of `x` is in the conflicts, not the choices of the
; other components, which would be tried one after the other.
(set-logic QF_SLIA)
(declare-const x String)
(define-fun r () RegLan (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c") (str.to_re ".")))
(assert (str.in_re x (re.++ (re.union (str.to_re "a") (str.to_re "b") (str.to_re "c")) r r r r r r r r)))
(assert (str.in_re x (re.++ (str.to_re "d") (re.* (re.range "a" "e")) (str.to_re "e"))))
(check-sat)
