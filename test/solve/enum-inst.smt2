; telos: --enum-inst
; enumerative instantiation (`QuantEnum.lean`): there is no ground term for
; E-matching, so the instances come from a fresh ground term of the sort `U`
; (cvc5 answers `unknown` without `--enum-inst`, as telos does)
(set-logic UF)
(declare-sort U 0)
(declare-fun P (U) Bool)
(declare-fun Q (U U) Bool)
(assert (forall ((x U)) (not (P x))))
(assert (forall ((x U) (y U)) (or (P x) (Q x y))))
(assert (forall ((x U)) (not (Q x x))))
(check-sat)
