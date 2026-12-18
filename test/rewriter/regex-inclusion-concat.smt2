(set-logic QF_SLIA)
(define-fun any () RegLan (re.* re.allchar))
(define-fun digit () RegLan (re.range "0" "9"))
; Match a multi-character literal against a single wildcard and a star.
(define-fun prefix () RegLan (re.++ (str.to_re "a") re.allchar any))
(define-fun abc () RegLan (re.++ (str.to_re "abc") (re.* digit)))
(simplify (re.inter abc (re.comp prefix)))
(simplify (re.union prefix (re.comp abc)))
; The universal star can skip several characters before a fixed suffix.
(simplify (re.inter (re.++ (str.to_re "zab") any)
  (re.comp (re.++ any (str.to_re "ab") any))))
; A mismatching prefix must preserve the intersection.
(simplify (re.inter abc (re.comp (re.++ (str.to_re "b") (re.* digit)))))
