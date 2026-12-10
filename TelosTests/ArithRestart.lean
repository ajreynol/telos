import Telos.Solver.Prop.PropEngine

open Telos Telos.Solver

private def checkRestart : PropM Bool := do
  Solver.Minisat.Solver.init
  let a ← Solver.Minisat.Solver.newVar
  let b ← Solver.Minisat.Solver.newVar
  let c ← Solver.Minisat.Solver.newVar
  onEngine (modify fun s => { s with cnf := { s.cnf with nVars := c + 1 },
                                     arith := { s.arith with cutCount := 2 } })
  Solver.Minisat.Solver.newDecisionLevel
  Solver.Minisat.Solver.uncheckedEnqueue (Solver.Minisat.Lit.mk a)
  onEngine (modify fun s => { s with arith := { s.arith with cutCount := 7 } })
  Solver.Minisat.Solver.queueClause #[Solver.Minisat.Lit.mk b, Solver.Minisat.Lit.mk c] false
  onEngine (modify fun s => { s with cnf := s.cnf.demandRestart })
  flushOps
  let conflict ← Solver.Minisat.Solver.updateLemmas
  let p ← getThe PropState
  let restart := Solver.Minisat.Lit.mk (c + 1)
  return conflict == Solver.Minisat.CRef.undef &&
    p.sat.decisionLevel == 0 && p.sat.valueVar a == .undef &&
    p.sat.value restart == .tt && p.sat.level restart.var == 0 &&
    p.sat.nVars == p.eng.cnf.nVars && p.sat.clausesPersistent.size == 1 &&
    p.base.isEmpty && p.learned.isEmpty && p.eng.arith.cutCount == 2

-- (with arithmetic on: a theory that is off saves nothing at a new level)
#guard ((checkRestart.run { theories := [.THEORY_BUILTIN, .THEORY_BOOL, .THEORY_ARITH] }).run {}).1
