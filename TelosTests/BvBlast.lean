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
    let result ← solveScript sc
    let r := result.2
    let some (inputs, cert) := r.satCert | return false
    return r.answer == Answer.unsat && cert.check inputs && cert.bvTerms.size == 3 &&
      cert.clauses.any (fun (_, j) => match j with | .bv _ => true | _ => false)).toOption == some true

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
