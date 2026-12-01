; a satisfiable input that uses bit-vectors is `unknown`: their atoms are
; opaque, so a model of the SAT solver is not one of the input
(set-logic ALL)
(declare-const p Bool)
(declare-const q Bool)
(declare-const v (_ BitVec 4))
(assert (or (= v #x1) p))
(assert (or (= v #x2) q))
(check-sat)
