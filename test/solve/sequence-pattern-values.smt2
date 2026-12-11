; Pattern operations evaluated in a model, including a symbol whose value is
; substituted only by the model evaluator, empty patterns and replacements.
(set-logic QF_SLIA)
(set-option :produce-models true)
(declare-const x Int)
(assert (= x 3))
(check-sat)
(get-value (
  (seq.contains (seq.++ (seq.unit x) (seq.unit 2) (seq.unit x))
    (seq.++ (seq.unit 2) (seq.unit x)))
  (seq.indexof (seq.++ (seq.unit x) (seq.unit 2) (seq.unit x)) (seq.unit x) 1)
  (= (seq.replace (seq.++ (seq.unit x) (seq.unit x) (seq.unit x))
       (seq.++ (seq.unit x) (seq.unit x)) (seq.unit 9))
     (seq.++ (seq.unit 9) (seq.unit x)))
  (= (seq.replace_all (seq.++ (seq.unit x) (seq.unit 2) (seq.unit x)) (seq.unit x) (seq.unit 9))
     (seq.++ (seq.unit 9) (seq.unit 2) (seq.unit 9)))
  (seq.contains (seq.unit x) (as seq.empty (Seq Int)))
  (seq.indexof (seq.unit x) (as seq.empty (Seq Int)) 1)
  (seq.indexof (seq.unit x) (as seq.empty (Seq Int)) 2)))
