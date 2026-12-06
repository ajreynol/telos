; EXPECT: unsat
; Two-bit reduction of cvc5's tpp-unit-fail-qbv.smt2.
(set-logic BV)
(declare-fun t () (_ BitVec 2))
(declare-fun s () (_ BitVec 2))
(assert
  (distinct (bvult t (bvnot (bvneg s)))
            (exists ((x (_ BitVec 2))) (bvugt (bvurem x s) t))))
(check-sat)
