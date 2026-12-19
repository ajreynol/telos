(set-logic QF_SLIA)
(declare-const x String)
(define-fun sx () RegLan (str.to_re (str.substr x 0 1)))
(define-fun cx () RegLan (re.comp (str.to_re x)))
; Empty-word inclusion depends on the body of a complement but skips the body of a star.
(simplify (re.inter (str.to_re "") (re.comp (re.++ cx (re.* re.allchar)))))
(simplify (re.inter (str.to_re "") (re.comp (re.* cx))))
; Testing a character needs a derivative of the symbolic string.
(simplify (re.inter (str.to_re "a") (re.comp (re.* (re.comp sx)))))
(simplify (re.inter (str.to_re "a") (re.comp (re.* (re.comp (str.to_re (str.++ x "a")))))))
(simplify (re.union (re.* (re.comp sx)) (re.comp (str.to_re "a"))))
(simplify (re.inter (str.to_re "") (re.comp (re.++ (re.comp (re.* sx)) (re.* re.allchar)))))
(simplify (str.in_re "a" (re.* (re.comp sx))))
(simplify (str.in_re "" (re.comp (re.union (str.to_re x) (str.to_re "")))))
