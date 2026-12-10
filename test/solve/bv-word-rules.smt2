; The rules of bit-vector operators that are one step each (`WordRule`,
; `BitNorm`): slicing by a constant, negations, extracts, differences,
; extensions and shifts by constants, also of constants, which CPC's rules
; evaluate.
(set-logic QF_BV)
(declare-fun a () (_ BitVec 8))
(declare-fun b () (_ BitVec 8))
(assert (not (and
  (= (bvand a #x3c b) (concat #b00 ((_ extract 5 2) (bvand a b)) #b00))
  (= (bvor #x0f a) (concat ((_ extract 7 4) a) #xf))
  (= (bvxor a #xf0 b) (concat (bvnot ((_ extract 7 4) (bvxor a b))) ((_ extract 3 0) (bvxor b a))))
  (= (bvand a (bvnot a) b) (bvand #x00 b))
  (= (bvor b a #x11 (bvnot b)) #xff)
  (= (bvand a b a #x7f #xfe) (bvand b #x7e a))
  (= ((_ extract 6 1) (bvnot a)) (bvnot ((_ extract 6 1) a)))
  (= ((_ extract 3 1) ((_ extract 6 2) a)) ((_ extract 5 3) a))
  (= (bvsub a b) (bvneg (bvsub b a)))
  (= ((_ zero_extend 4) a) (concat #x0 a))
  (= (bvshl a #x03) (concat ((_ extract 4 0) a) #b000))
  (= (bvlshr a #x03) (concat #b000 ((_ extract 7 3) a)))
  (= (bvashr a #x05) ((_ sign_extend 5) ((_ extract 7 5) a)))
  (= (bvadd b (bvshl #x01 #x01)) (bvadd (bvlshr #x7f #x06) b #x01))
  (= (bvor b (bvashr #x80 #x03)) (bvor #xf0 b))
  (= (bvadd a (bvsub #x05 #x07)) (bvsub a #x02))
  (= (concat b ((_ zero_extend 6) ((_ extract 5 4) #x0f))) (concat b #x00)))))
(check-sat)
