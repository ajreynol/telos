import Telos

open Telos Telos.Frontend

-- Hermeneia's enumerative-instantiation example generates terms indefinitely.
private def commutingFunctions := "
(set-logic ALL)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-fun g (U) U)
(declare-const a U)
(assert (forall ((x U)) (= (f (g x)) (g (f x)))))
(assert (distinct (f a) (g a)))
(check-sat)
"

private def runsOut (input : String) (u : Preprocess.UserOptions) (viaSat : Bool := false) : Bool :=
  (do
    let sc ← readScript input
    let (_, result) ← solveScript sc u (viaSat := viaSat) (events := false)
    return result.answer == Solver.Answer.unknown && result.why.any Solver.Unknown.isResourceOut).toOption == some true

example : runsOut commutingFunctions { enumInst := true, rlimit := 32 } = true := by
  native_decide

private def disequality := "
(set-logic QF_UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(assert (distinct a b))
(check-sat)
"

#guard runsOut disequality { rlimit := 1 }
#guard runsOut disequality { rlimit := 1 } (viaSat := true)
#guard (do
  let sc ← readScript disequality
  solve sc { rlimit := 100 }).toOption == some .sat
#guard (do
  let sc ← readScript disequality
  solve sc { rlimit := 0 }).toOption == some .sat

private def quantifierConflict := "
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-fun p (U) Bool)
(assert (forall ((x U)) (p x)))
(assert (not (p a)))
(check-sat)
"

-- Four steps suffice in SAT. The engine's first pass spends part of that budget.
#guard runsOut quantifierConflict { rlimit := 4 }
#guard (do
  let sc ← readScript quantifierConflict
  solve sc { rlimit := 4 } (viaSat := true)).toOption == some .unsat
