(set-logic QF_SLIA)
(declare-const x String)
(define-fun tail () RegLan (re.++ (str.to_re "a") (re.* (str.to_re x))))
(define-fun more () RegLan (re.++ (re.* tail) re.allchar))
(define-fun both () RegLan (re.inter more re.allchar))
; The star may be skipped inside either operand of a flattened set.
(simplify (re.union (re.* both) (re.comp (str.to_re "b"))))
(simplify (re.inter (str.to_re "a") (re.comp both)))
(simplify (re.inter (str.to_re "b") (re.comp (re.union (str.to_re "a") more))))
(simplify (re.union (re.* (re.inter more (str.to_re "b"))) (re.comp (str.to_re "a"))))
; Two branches can leave overlapping alternatives.
(define-fun before-b () RegLan (re.++ (re.* tail) (str.to_re "b")))
(simplify (re.inter (str.to_re "b") (re.comp (re.union more before-b))))
(simplify (str.in_re "a" (re.* (re.union more before-b))))
; A complement, union or intersection can itself be a prefix.
(define-fun either () RegLan (re.union (re.* tail) (str.to_re "b")))
(define-fun only-a () RegLan (re.inter tail re.allchar))
(simplify (re.union (re.* (re.inter (re.++ (re.comp tail) re.allchar) re.allchar)) (re.comp (str.to_re "b"))))
(simplify (re.inter (str.to_re "a") (re.comp (re.++ (re.* re.allchar) either re.allchar))))
(simplify (re.inter (str.to_re "a") (re.comp (re.union (re.++ only-a (re.* (str.to_re x))) (str.to_re "b")))))
; The last component has its own empty-word terminator.
(simplify (re.union (re.* (re.++ (re.* tail) (re.comp tail))) (re.comp (str.to_re "b"))))
(simplify (re.inter (str.to_re "a") (re.comp (re.++ (re.* re.allchar) (re.* tail) only-a))))
; A blocked derivative and a missed range lead to different results.
(define-fun sym () RegLan (re.++ (re.range "a" "b") (str.to_re x)))
(define-fun uncertain () RegLan (re.inter (re.++ (re.* sym) re.allchar) re.allchar))
(simplify (re.union (re.* uncertain) (re.comp (str.to_re "a"))))
(simplify (re.inter (str.to_re "c") (re.comp uncertain)))
