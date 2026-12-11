; five nested terms, more than preprocessing has passes: the sums in them keep
; one order of monomials, so that a lemma about the last is about the same term
(set-logic QF_SLIA)
(declare-fun s () String)
(assert (let ((x1 (str.substr s (+ (str.indexof s ":" 0) 1) (- (str.len s) (+ (str.indexof s ":" 0) 1))))) (let ((x2 (str.substr x1 (+ (str.indexof x1 ":" 0) 1) (- (str.len x1) (+ (str.indexof x1 ":" 0) 1))))) (let ((x3 (str.substr x2 (+ (str.indexof x2 ":" 0) 1) (- (str.len x2) (+ (str.indexof x2 ":" 0) 1))))) (let ((x4 (str.substr x3 (+ (str.indexof x3 ":" 0) 1) (- (str.len x3) (+ (str.indexof x3 ":" 0) 1))))) (let ((x5 (str.substr x4 (+ (str.indexof x4 ":" 0) 1) (- (str.len x4) (+ (str.indexof x4 ":" 0) 1))))) (> (str.len x5) 0)))))))
(check-sat)
