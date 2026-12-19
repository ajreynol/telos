(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(define-fun digit () RegLan (re.range "0" "9"))
(define-fun xs () RegLan (re.++ (str.to_re x) (re.* digit)))
(define-fun xd () RegLan (re.++ (str.to_re x) digit))
; A matching symbolic prefix leaves a range and its star.
(simplify (re.inter xd (re.comp xs)))
(simplify (re.union xs (re.comp xd)))
; A different symbolic prefix blocks the same comparison.
(simplify (re.inter (re.++ (str.to_re y) digit) (re.comp xs)))
; Neither variable can be evaluated as a literal, including the empty word.
(simplify (re.inter (str.to_re x) (re.comp (str.to_re y))))
(simplify (re.inter (str.to_re x) (re.comp (str.to_re ""))))
(simplify (re.inter (str.to_re "") (re.comp (str.to_re x))))
; A symbolic star accepts the empty word, including after a literal prefix.
(simplify (re.inter (str.to_re "") (re.comp (re.* (str.to_re x)))))
(simplify (re.inter (str.to_re "a") (re.comp (re.++ (str.to_re "a") (re.* (str.to_re x))))))
; CPC needs the derivative of each union member to test a character.
(simplify (re.union (re.* (re.union (str.to_re x) (str.to_re "a"))) (re.comp (str.to_re "a"))))
(simplify (re.inter (str.to_re "a") (re.comp (re.* (str.to_re x)))))
