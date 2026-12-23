; cvc5 answers sat: it may choose any element from the empty set. In the
; semantics of telos it is the default of the sort, so that no model is accepted.
(set-logic ALL)
(assert (= 2 (set.choose (as set.empty (Set Int)))))
(check-sat)
