; telos: --solve
; `--solve` gives no answer (the error is on standard error): `sat` would ignore
; the assumptions
(set-logic QF_UF)
(declare-const p Bool)
(assert p)
(check-sat-assuming ((not p)))
