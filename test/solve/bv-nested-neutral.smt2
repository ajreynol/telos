; A neutral constant is dropped from a bitwise operator whose other operand is
; an application of the same operator.
(set-logic QF_BV)
(declare-fun a () (_ BitVec 8))
(declare-fun b () (_ BitVec 8))
(assert (not (and
  (= (bvand #xff (bvand a b)) (bvand a b))
  (= (bvor #x00 (bvor a b)) (bvor a b))
  (= (bvxor #x00 (bvxor a b)) (bvxor a b))
  (= (bvxor #xff (bvxor a b)) (bvnot (bvxor a b))))))
(check-sat)
