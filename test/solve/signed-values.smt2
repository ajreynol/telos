; Conversion at the sign bit of a word read from the model.
(set-logic ALL)
(set-option :produce-models true)
(declare-const x (_ BitVec 8))
(assert (= x #x80))
(check-sat)
(get-value ((sbv_to_int x) (ubv_to_int x) (sbv_to_int #b01111111) (sbv_to_int #b1) (sbv_to_int #b0)))
(get-value ((div (sbv_to_int x) 3) (mod (sbv_to_int x) 3) (str.from_int (ubv_to_int x)) (str.from_int (sbv_to_int x))))
