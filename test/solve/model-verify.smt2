; telos: --produce-models
; the search asserts the quantified formula, on which it is incomplete, but the
; candidate model satisfies the input: `sat` (cvc5's --model-verify)
(set-logic ALL)
(declare-const p Bool)
(declare-const x Int)
(assert (forall ((e String))
  (or (exists ((e String))
        (or (ite (str.prefixof "-" (str.at e 0)) false (= 1 (str.to_int (str.at e (+ x (str.len e)))))) p)))))
(check-sat)
(get-value (p))
