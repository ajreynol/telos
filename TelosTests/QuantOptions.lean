import Telos

open Telos Telos.Frontend Telos.Solver

#guard
  (do
    let (ss, _) ← Cvc5Opt.parseCli ["--no-cbqi", "--user-pat=strict"]
    Cvc5Opt.checkSafe ss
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
