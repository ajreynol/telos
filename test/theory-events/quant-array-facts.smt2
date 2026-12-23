; The conflict instance needs the reads asserted to the arrays solver to be
; relevant terms of the quantifiers engine.
(set-logic AUFDTLIA)
(declare-datatypes ((B 0)) (((Truth) (Falsity))))
(declare-sort R 0)(declare-sort P 0)
(declare-const null R)(declare-const fr P)(declare-const sk P)
(declare-const ref (Array P R))(declare-const valid (Array R B))
(assert (forall ((p P)) (or (= null (select ref p)) (= Truth (select valid (select ref p))))))
(assert (not (forall ((p P)) (or (= null (select (store ref fr null) p)) (= Truth (select valid (select (store ref fr null) p)))))))
(check-sat)
