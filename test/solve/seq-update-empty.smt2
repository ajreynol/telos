; The reduction of an update by the empty sequence.
(set-logic ALL)
(declare-const n (Seq Int))
(declare-const k (Seq Int))
(assert (seq.contains (as seq.empty (Seq Int)) k))
(assert (not (seq.prefixof (seq.update n 0 k) n)))
(check-sat)
