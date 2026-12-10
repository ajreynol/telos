; A term and its negation cancel in a bvxor to a constant, as in cvc5's
; XorSimplify; the rules of CPC make a negation of it.
(set-logic QF_BV)
(declare-fun a () (_ BitVec 8))
(declare-fun b () (_ BitVec 8))
(declare-fun c () (_ BitVec 8))
(assert (not (and
  (= (bvxor a (bvnot a) b) (bvnot b))
  (= (bvxor (bvnot a) b a c (bvnot c)) b)
  (= (bvxor a b #x12 a #x34 c) (bvxor c #x26 b #x00)))))
(check-sat)
