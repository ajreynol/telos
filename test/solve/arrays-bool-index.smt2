; arrays indexed by Booleans (whose maps have the default of their element
; type), of arrays, with numerals in `Real` positions
(set-logic QF_AUFLRA)
(declare-fun v () Bool)
(declare-fun r () Real)
(declare-fun r5 () Real)
(declare-fun a6 () (Array Real Real))
(declare-fun a9 () (Array Bool (Array Real Real)))
(assert (= (store a9 true a6) (store a9 false (store a6 r5 0))))
(assert (distinct r r5 (select a6 r)))
(check-sat)
