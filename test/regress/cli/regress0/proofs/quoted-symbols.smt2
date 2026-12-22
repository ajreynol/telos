; EXPECT: unsat
; Symbols that need their bars: a number, reserved words, one that starts as a number.
(set-logic QF_UF)
(declare-const |-1| Bool)
(declare-const |-1a| Bool)
(declare-const |!| Bool)
(declare-const |par| Bool)
(declare-const |let| Bool)
(assert (and |-1| |-1a| |!| |par|))
(assert (=> (and |-1| |-1a| |!| |par|) |let|))
(assert (not |let|))
(check-sat)
