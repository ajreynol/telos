; A fact that strings inferred is a reason of a propagation, and becomes a literal
; of the SAT solver after it: conflict analysis needs the earlier reasons.
(set-logic ALL)
(declare-const i Int)
(declare-const j Int)
(declare-const n (Seq Int))
(declare-const k (Seq Int))
(assert (seq.contains (seq.extract n j j) (seq.unit (seq.nth k j))))
(assert (not (seq.contains (seq.replace n (as seq.empty (Seq Int)) (seq.++ n k)) (seq.rev n))))
(assert (= 1 (seq.nth (as seq.empty (Seq Int)) (seq.nth n i))))
(check-sat)
