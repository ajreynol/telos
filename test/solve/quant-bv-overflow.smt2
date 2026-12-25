; Overflow predicates under a quantifier: the counterexample lemma and the
; instances have them eliminated, as the assertions have.
(set-logic ALL)
(declare-const d (_ BitVec 4))
(assert (forall ((a (_ BitVec 4))) (or (bvusubo a #b0100) (bvssubo d a))))
(check-sat)
