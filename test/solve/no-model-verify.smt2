; telos: --produce-models --no-model-verify
; `unknown` without the check of the candidate model
(set-logic ALL)
(declare-const p Bool)
(declare-const x Int)
(assert (forall ((e String))
  (or (exists ((e String))
        (or (ite (str.prefixof "-" (str.at e 0)) false (= 1 (str.to_int (str.at e (+ x (str.len e)))))) p)))))
(check-sat)
