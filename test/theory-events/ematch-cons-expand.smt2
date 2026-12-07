; E-matching a constructor pattern of a datatype with one constructor against a
; term that is not a constructor application: CandidateGeneratorConsExpand
; matches (g 0) as (mk (fa (g 0)) (fb (g 0)))
(set-logic UFDTLIA)
(declare-datatypes ((R 0)) (((mk (fa Int) (fb Int)))))
(declare-fun P (R) Bool)
(declare-fun Q (Int) Bool)
(declare-fun g (Int) R)
(assert (forall ((x Int) (y Int)) (! (=> (P (mk x y)) (Q x)) :pattern ((P (mk x y))))))
(assert (P (g 0)))
(assert (not (Q (fa (g 0)))))
(check-sat)
