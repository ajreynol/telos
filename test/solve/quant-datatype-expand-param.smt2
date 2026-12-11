; The split proof uses concrete instances of a parametric datatype, retaining
; the declared uninterpreted sort and the constant used in the refutation.
(set-logic ALL)
(declare-sort U 0)
(declare-const @telos.dt.0.taken U)
(declare-datatype Option (par (A) ((none) (some (value A)))))
(declare-fun p (U) Bool)
(assert (forall ((d (Option U))) (=> ((_ is some) d) (p (value d)))))
(assert (not (p @telos.dt.0.taken)))
(check-sat)
