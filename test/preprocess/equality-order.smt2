; The order of the sides of equalities and of the operands of bit-vector
; operators, by the ids of the nodes in cvc5 (`NodeOrder`).
(set-logic ALL)
(declare-fun s ((_ BitVec 2)) (_ BitVec 4))
(declare-const c (_ BitVec 4))
(declare-const b (_ BitVec 4))
(declare-const a (_ BitVec 4))
(declare-fun P ((_ BitVec 4)) Bool)
(declare-fun h (Int) Int)
(declare-fun R (Int Int) Bool)
(declare-const V Int)
(declare-const W Int)
; the constant is created after the term it is compared with
(assert (= (s #b00) #b0000))
(assert (or (P c) (not (= (_ bv3 4) a))))
(assert (P (bvand b (bvnot a) c)))
(assert (P (bvor (bvand c a) b)))
(assert (P (bvadd a b c b)))
(assert (P (bvxor (s #b01) c a)))
(assert (or (P a) (= (bvadd b c) (bvadd a c b (s #b10)))))
; a substitution visits the last child first
(assert (= V (h 1)))
(assert (forall ((x Int) (y Int)) (= (= x V) (= y V))))
(assert (= W (h 2)))
(assert (forall ((x Int)) (= (forall ((y Int)) (R x (+ y W))) (forall ((y Int) (z Int)) (R (h y) (+ z W))))))
; what a `let` binds is created after the arguments before it, and after all
; variables of a quantifier around it
(assert (or (P (s #b11)) (let ((q (bvneg b))) (and (P q) (= q (s #b11))))))
(assert (forall ((v Int) (x1 Int) (y1 Int)) (let ((q (R v y1))) (or (= y1 x1) q))))
(assert (forall ((v Int) (x2 Int) (y2 Int)) (or (R x2 v) (let ((q (R v y2)) (r (R y2 x2))) (or (and q (= y2 x2)) (and r (= x2 v)))))))
(check-sat)
