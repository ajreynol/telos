; A query telos does not support: an error, not the answer without its assumptions
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(check-sat-assuming ((not p)))
