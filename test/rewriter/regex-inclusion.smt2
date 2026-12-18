(set-logic ALL)
(declare-const s String)
(define-fun digit () RegLan (re.range "0" "9"))
(define-fun eps () RegLan (str.to_re ""))
; A star survives flattening, so the concatenation cannot flatten to eps.
(simplify (re.inter (re.++ (re.* re.allchar) (str.to_re s) (re.* re.allchar)) (re.comp eps)))
; Union and intersection use opposite inclusion directions.
(simplify (re.union (re.* digit) (re.comp digit)))
(simplify (re.inter digit (re.comp eps) (re.comp (re.* digit))))
