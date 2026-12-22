import Cpc.Api
import Telos

open Telos Telos.Frontend Telos.Solver

#guard
  (do
    let (ss, _) ← Cvc5Opt.parseCli ["--no-cbqi", "--user-pat=strict"]
    Cvc5Opt.checkSettings ss
    let opts := (← Cvc5Opt.apply ss).pp
    return opts.cbqi == some false && opts.strictUserPatterns).toOption == some true

private def script (body pattern : String) : String := s!"
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-fun p (U) Bool)
(declare-fun f (U) U)
(assert (forall ((x U)) (! {body} :pattern (({pattern} x)))))
(assert (not (p a)))
(check-sat)
"

private def run (body pattern : String) (u : Preprocess.UserOptions := {}) : Except String Solver.Result := do
  let sc ← readScript (script body pattern)
  return (← solveScript sc u).2

private def hasInstance (r : Solver.Result) (id : String) : Bool :=
  r.events.any fun
    | .lemma _ .THEORY_QUANTIFIERS tag _ => tag == id
    | _ => false

-- The trigger has no ground match. Conflict-based instantiation refutes the input by default.
#guard
  (do
    let r ← run "(p x)" "f"
    return r.answer == Answer.unsat && hasInstance r "QUANTIFIERS_INST_CBQI_CONFLICT").toOption == some true

#guard
  ((run "(p x)" "f" { cbqi := some false }).map (·.answer)).toOption == some .unknown

#guard
  ((run "(p x)" "f" { strictUserPatterns := true }).map (·.answer)).toOption == some .unknown

-- Strict mode preserves the quantifier and its trigger through preprocessing.
#guard
  (do
    let r ← run "(=> (= x a) (p x))" "p" { cbqi := some false, strictUserPatterns := true }
    return r.answer == Answer.unsat && hasInstance r "QUANTIFIERS_INST_E_MATCHING_SIMPLE").toOption == some true

private def nestedPatterns (innerPattern : String) : String := s!"
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-fun enabled (U) Bool)
(declare-fun p (U U) Bool)
(declare-fun f (U U) U)
(assert (forall ((x U))
  (! (=> (enabled x)
         (forall ((y U)) (! (p x y) :pattern (({innerPattern} x y)))))
     :pattern ((enabled x)))))
(assert (enabled a))
(assert (not (p a b)))
(check-sat)
"

#guard
  (do
    let sc ← readScript (nestedPatterns "f")
    let (_, r) ← solveScript sc { cbqi := some false, strictUserPatterns := true } (triggerEvents := true)
    let isUserTrigger : Event → Bool
      | .trigger _ _ _ true => true
      | _ => false
    return r.answer == Answer.unknown && (r.events.filter isUserTrigger).size == 2).toOption == some true

#guard
  (do
    let sc ← readScript (nestedPatterns "p")
    solve sc { cbqi := some false, strictUserPatterns := true }).toOption == some .unsat

-- No constant of sort U occurs in the input. Multiple instances share
-- the same fresh constant, which must be declared before any definitions.
#guard
  (do
    let sc ← readScript (include_str "../test/solve/enum-inst.smt2")
    let opts : Preprocess.UserOptions := { enumInst := true }
    let (prepared, r) ← solveScriptPrepared sc opts (wantProof := true)
    let text ← fullProof sc opts prepared.assertions r (saved := prepared.proof)
    let verdict ← Eo.logos_check_proof (((text.drop 2).dropEnd 2).toString)
    return r.answer == Answer.unsat && (text.splitOn "(declare-const @ground_term.").length == 2 &&
      decide (verdict = Eo.Verdict.correct)).toOption == some true
