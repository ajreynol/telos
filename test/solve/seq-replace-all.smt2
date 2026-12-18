; The occurrence count, position and replacement skolems all use Seq Bool.
(set-logic ALL)
(declare-const x (Seq Bool))
(declare-const y (Seq Bool))
(assert (distinct (seq.replace_all x y (seq.unit true)) x))
(check-sat)
