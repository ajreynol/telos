; telos: --rlimit-per 100
(set-logic ALL)
(set-option :rlimit 1)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(assert (distinct a b))
(check-sat)
(get-info :reason-unknown)
