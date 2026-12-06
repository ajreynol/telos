; Validate a singleton choice after inserting a duplicate string element.
(set-logic ALL)
(declare-const s (Set String))
(assert (set.member "a" s))
(assert (= (set.choose (set.insert "a" s)) "a"))
(check-sat)
