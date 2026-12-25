; A parameter of a datatype may have the name of a sort that the logic does not have.
(set-logic QF_UFDT)
(declare-datatypes ((L 1)) ((par (Real) ((mk (fst Real) (snd Real))))))
(declare-const a (L Bool))
(declare-const b (L Bool))
(assert (distinct (fst a) (snd a) (fst b)))
(check-sat)
