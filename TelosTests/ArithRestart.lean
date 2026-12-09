import Telos.Solver.Prop.PropEngine

open Telos Telos.Solver

private def checkRestart : PropM Bool := do
  Sat.Solver.init
  let a ← Sat.Solver.newVar
  let b ← Sat.Solver.newVar
  let c ← Sat.Solver.newVar
  onEngine (modify fun s => { s with cnf := { s.cnf with nVars := c + 1 },
                                     arith := { s.arith with cutCount := 2 } })
  Sat.Solver.newDecisionLevel
  Sat.Solver.uncheckedEnqueue (Sat.Lit.mk a)
  onEngine (modify fun s => { s with arith := { s.arith with cutCount := 7 } })
  Sat.Solver.queueClause #[Sat.Lit.mk b, Sat.Lit.mk c] false
  onEngine (modify fun s => { s with cnf := s.cnf.demandRestart })
  flushOps
  let conflict ← Sat.Solver.updateLemmas
  let p ← getThe PropState
  let restart := Sat.Lit.mk (c + 1)
  return conflict == Sat.CRef.undef &&
    p.sat.decisionLevel == 0 && p.sat.valueVar a == .undef &&
    p.sat.value restart == .tt && p.sat.level restart.var == 0 &&
    p.sat.nVars == p.eng.cnf.nVars && p.sat.clausesPersistent.size == 1 &&
    p.base.isEmpty && p.learned.isEmpty && p.eng.arith.cutCount == 2

#guard ((checkRestart.run { theories := [] }).run {}).1
