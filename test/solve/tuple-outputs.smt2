; Native tuples in model definitions, nested constructors and sequences.
(set-logic ALL)
(set-option :produce-models true)
(declare-const pair (Tuple Int Bool))
(assert (= pair (tuple 42 true)))
(check-sat)
(get-model)
(get-value (pair tuple.unit (tuple 7) (tuple pair (tuple false 2)) (seq.unit pair)))
