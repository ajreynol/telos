; The lemma of the choice has `(set.union t q)`, as the solver orders it, and is
; proven in that order (`t` is declared first).
(set-logic ALL)
(declare-const t (Set Int))
(declare-const q (Set Int))
(assert (set.is_singleton (set.minus q (set.union t q))))
(check-sat)
