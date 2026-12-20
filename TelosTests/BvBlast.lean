import Cpc.Api
import Telos

open Telos Telos.Frontend Telos.Solver

-- The three comparisons reuse bits and need a BV circuit clause in the proof.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 8))
      (declare-const y (_ BitVec 8))
      (declare-const z (_ BitVec 8))
      (assert (bvult x y))
      (assert (bvult y z))
      (assert (not (bvult x z)))
      (check-sat)"
    let (prepared, r) ← solveScriptPrepared sc (wantProof := true)
    let some (inputs, cert) := r.satCert | return false
    let text ← fullProof sc {} prepared.assertions r (saved := prepared.proof)
    let verdict ← Eo.logos_check_proof (((text.drop 2).dropEnd 2).toString)
    return r.answer == Answer.unsat && cert.check inputs && cert.bvTerms.size == 3 &&
      cert.clauses.any (fun (_, j) => match j with | .bv _ => true | _ => false) &&
      decide (verdict = Eo.Verdict.correct)).toOption == some true

-- A unit polynomial contradiction has a short CPC proof even when solving
-- used a bit-blasted multiplication.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 3))
      (declare-const y (_ BitVec 3))
      (assert (not (= (bvneg (bvmul x #b011 y)) (bvmul x #b101 y))))
      (check-sat)"
    let (prepared, r) ← solveScriptPrepared sc (wantProof := true)
    let some (_, cert) := r.satCert | return false
    let text ← fullProof sc {} prepared.assertions r (saved := prepared.proof)
    let verdict ← Eo.logos_check_proof (((text.drop 2).dropEnd 2).toString)
    return cert.clauses.any (fun (_, j) => match j with | .bv _ => true | _ => false) &&
      (text.splitOn ":rule bv_bitblast_step").length == 1 &&
      decide (verdict = Eo.Verdict.correct)).toOption == some true

-- Signed remainder can use congruence and sign tests in its exported proof.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 3))
      (declare-const y (_ BitVec 3))
      (assert (bvslt #b000 x))
      (assert (bvslt #b000 y))
      (assert (not (= (bvsrem x y)
        (ite (bvuge x #b100) (bvneg (bvurem x y)) (bvurem x y)))))
      (check-sat)"
    let (prepared, r) ← solveScriptPrepared sc (wantProof := true)
    let some (_, original) := r.satCert | return false
    let some restored := BvCongruence.refutation prepared.assertions original | return false
    let text ← fullProof sc {} prepared.assertions r (saved := prepared.proof)
    let verdict ← Eo.logos_check_proof (((text.drop 2).dropEnd 2).toString)
    return restored.clauses.any (fun (_, j) => match j with | .bv _ => true | _ => false) &&
      (text.splitOn ":rule bv_bitblast_step :args ((= (bvurem").length == 1 &&
      decide (verdict = Eo.Verdict.correct)).toOption == some true

-- A fixed-width sum wraps at the maximal value.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 8))
      (declare-const y (_ BitVec 8))
      (assert (bvult (bvadd x #x01) x))
      (assert (bvult x y))
      (check-sat)"
    solve sc).toOption == some .unsat

-- The comparisons in the disjunction reach BV through SAT decisions.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 4))
      (declare-const y (_ BitVec 4))
      (declare-const z (_ BitVec 4))
      (assert (or (bvult x y) (bvult y z)))
      (assert (= x y))
      (assert (= y z))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    return r.answer).toOption == some .unsat

-- Quantifier instantiation adds an atom to the same BV circuit.
#guard
  (do
    let sc ← readScript "
      (set-logic UFBV)
      (declare-sort U 0)
      (declare-const a U)
      (declare-fun f (U) (_ BitVec 4))
      (declare-fun g (U) (_ BitVec 4))
      (declare-fun h (U) (_ BitVec 4))
      (assert (forall ((x U)) (! (bvult (f x) (g x)) :pattern ((f x)))))
      (assert (bvult (g a) (h a)))
      (assert (not (bvult (f a) (h a))))
      (check-sat)"
    solve sc { cbqi := some false, strictUserPatterns := true }).toOption == some .unsat

-- The model has to reconstruct the word from the comparison circuit.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 8))
      (assert (bvult #x03 x))
      (assert (bvult (bvadd x #x02) #x0a))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    return r.answer == Answer.sat &&
      r.bvModel.any (fun (t, _) => t == Node.var "x" (TypeNode.bitVector 8))).toOption == some true

-- A shared array-read equality constrains its two word circuits.
#guard
  (do
    let sc ← readScript "
      (set-logic ALL)
      (declare-const a (Array (_ BitVec 1) (_ BitVec 4)))
      (assert (not (= #x0 (select a ((_ extract 2 2) (select a #b0))))))
      (check-sat)"
    let (_, r) ← solveScript sc
    let some m := r.model | return false
    let inputs ← inputAssertions sc
    return r.answer == Answer.sat && m.satisfies inputs).toOption == some true

-- Quantifier-free arrays have ordinary model certificates in finite model finding mode.
#guard
  (do
    let sc ← readScript "
      (set-logic ALL)
      (declare-const a (Array (_ BitVec 2) (_ BitVec 3)))
      (assert (= (select a #b01) #b101))
      (assert (= (store a #b01 #b101) a))
      (check-sat)"
    solve sc { finiteModelFind := true }).toOption == some .sat

-- BV care splits must reach congruence closure even when the initial
-- assertions are all UF literals (cvc5's regress1/bug593.smt2).
#guard
  (do
    let sc ← readScript "
      (set-logic QF_UFBV)
      (declare-sort U 0)
      (declare-fun f ((_ BitVec 1)) U)
      (declare-fun g (U) (_ BitVec 1))
      (declare-const x U)
      (declare-const y U)
      (declare-const z U)
      (assert (distinct (f (g x)) (f (g y)) (f (g z))))
      (check-sat)"
    let (_, r) ← solveScript sc
    return r.answer == Answer.unsat && r.satCert.isSome).toOption == some true

-- A slice of a word-level bitwise operation shares its circuit inputs with
-- the operation on the sliced words.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 8))
      (declare-const y (_ BitVec 8))
      (declare-const z (_ BitVec 8))
      (assert (not (= ((_ extract 3 0) (bvand x y z))
        (bvand ((_ extract 3 0) x) ((_ extract 3 0) y) ((_ extract 3 0) z)))))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    let some (inputs, cert) := r.satCert | return false
    return r.answer == Answer.unsat && cert.check inputs &&
      cert.clauses.any (fun (_, j) => match j with | .bv _ => true | _ => false)).toOption == some true

#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 4))
      (assert (= ((_ extract 4 1) (concat #b10 x)) #b0101))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    return r.answer == Answer.sat && r.model.isSome).toOption == some true

-- Exercise SMT-LIB division by zero and sign fill on an oversize shift.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 4))
      (declare-const y (_ BitVec 4))
      (declare-const s (_ BitVec 4))
      (assert (= x #b1001))
      (assert (= y #b0000))
      (assert (= s #b1111))
      (assert (= (bvudiv x y) #b1111))
      (assert (= (bvurem x y) #b1001))
      (assert (= (bvashr x s) #b1111))
      (assert (= (bvlshr x s) #b0000))
      (assert (= (bvshl x s) #b0000))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    return r.answer == Answer.sat && r.model.isSome).toOption == some true

#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const c (_ BitVec 1))
      (declare-const x (_ BitVec 2))
      (declare-const y (_ BitVec 2))
      (assert (= x #b11))
      (assert (= y #b00))
      (assert (= (bvite c x y) #b11))
      (assert (= (bvite (bvnot c) x y) #b00))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    return r.answer == Answer.sat && r.model.isSome).toOption == some true

-- Equal word arguments close the n-ary congruence proof in the equality engine.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const a (_ BitVec 32))
      (declare-const b (_ BitVec 32))
      (declare-const c (_ BitVec 32))
      (declare-const d (_ BitVec 32))
      (declare-const e (_ BitVec 32))
      (assert (= a d))
      (assert (= b e))
      (assert (not (= (bvadd a b c) (bvadd d e c))))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    let some (inputs, cert) := r.satCert | return false
    return r.answer == Answer.unsat && cert.check inputs &&
      cert.clauses.all (fun (_, j) => match j with | .bv _ => false | _ => true)).toOption == some true

-- Recover a model for the same words used by the signed comparison and the circuit.
#guard
  (do
    let sc ← readScript "
      (set-logic QF_BV)
      (declare-const x (_ BitVec 2))
      (declare-const y (_ BitVec 2))
      (assert (bvslt x #b00))
      (assert (= ((_ sign_extend 1) y) #b110))
      (assert (= (bvor (bvcomp x y) (bvnot #b1)) #b1))
      (check-sat)"
    let (_, r) ← solveScript sc (preprocess := false)
    return r.answer == Answer.sat && r.model.isSome).toOption == some true
