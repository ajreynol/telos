; Query-only underspecified operations get their own interpretations.
(set-logic ALL)
(set-option :produce-models true)
(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(declare-const x Int)
(check-sat)
(get-value ((div x 0) (mod x 0) (/ x 0)))
(get-value ((hd nil) (tl nil)))
(get-value ((seq.nth (as seq.empty (Seq Int)) 2)))
