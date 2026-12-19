(set-logic QF_SLIA)
(declare-const x String)
(define-fun letters () RegLan (re.range "a" "z"))
(define-fun tail () RegLan (re.++ letters (re.* (str.to_re x))))
(define-fun yes () RegLan (re.comp (re.* (str.to_re "b"))))
(define-fun either () RegLan (re.union yes tail))
(define-fun both () RegLan (re.inter yes tail))
; On "b" only the symbolic concatenation matches.
(simplify (re.union (re.* (re.comp either)) (re.comp (str.to_re "b"))))
(simplify (re.union (re.* (re.comp both)) (re.comp (str.to_re "b"))))
(simplify (re.union (re.* (re.comp both)) (re.comp (str.to_re "a"))))
; The last two alternatives have identical derivatives on "a".
(simplify (re.union (re.* (re.comp (re.union tail (re.comp (re.range "0" "4")) (re.comp (re.range "5" "9"))))) (re.comp (str.to_re "a"))))
; A matching prefix can leave a substring whose nullability is blocked.
(simplify (re.union (re.* (re.comp (re.inter yes (re.* (re.++ letters (str.to_re (str.substr x 0 1))))))) (re.comp (str.to_re "b"))))
(simplify (re.inter (str.to_re "b") (re.comp (re.++ (re.comp either) (re.* re.allchar)))))
