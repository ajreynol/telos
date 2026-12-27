import Telos.Solver.Theory.QuantifiersCalls

/-!
# Backtracking

cvc5's `Context::pop` as it reaches the theory engine: on backtracking to a
decision level, the theories' states, the equality engine, the shared terms and
the registrations return to what they were at that level (`popTo`).
-/

namespace Telos.Solver

/-- Take back an entry of the log of the shared terms database and the
propagation marks. -/
@[noinline] def State.undo (s : State) : SharedUndo → State
  | .atomTerms a =>
    let last := (s.atomTerms.get? a).bind (·.back?)
    { s with
      atomTerms := s.atomTerms.alter a fun
        | some ts => if ts.size ≤ 1 then none else some ts.pop
        | none => none
      termIndex := match last with
        | some (term, _) => s.termIndex.erase (a, ⟨term⟩)
        | none => s.termIndex }
  | .atomNotified a => { s with atomNotified := s.atomNotified.erase a }
  | .termTheories a i old =>
    { s with atomTerms := s.atomTerms.alter a (·.map (·.modify i fun (term, _) => (term, old))) }
  | .notified t (some v) => { s with notified := s.notified.insert t v }
  | .notified t none => { s with notified := s.notified.erase t }
  | .markedBuiltin l => { s with markedBuiltin := s.markedBuiltin.erase l }
  | .sharedArith l => { s with sharedArith := s.sharedArith.erase l }
  | .propagator l => { s with propagator := s.propagator.erase l }
  | .givenByArith l => { s with givenByArith := s.givenByArith.erase l }

/-- Take back the entries of the log from the `n`-th down to the `k`-th. -/
def State.undoShared (s : State) (log : Array SharedUndo) (k : Nat) : Nat → State
  | 0 => s
  | n + 1 => if n < k then s else (s.undo log[n]!).undoShared log k n

/-- Return to the SAT context level `k` (`Context::pop`), restoring what was
saved when leaving it. -/
def popTo (k : Nat) : EngineM Unit := do
  let some sv := (← get).saved[k]? | return
  -- take the maps and the engine out of the state, so that they are updated in
  -- place, not copied
  let (asg, pv, ee) ← modifyGet fun s =>
    ((s.assignment, s.preregVisited, s.ee), { s with assignment := {}, preregVisited := {}, ee := default })
  let st ← get
  let mut asg := asg
  for i in [sv.assignTrail:st.assignTrail.size] do
    asg := asg.erase st.assignTrail[i]!
  let mut pv := pv
  for k' in [0:st.preregLog.size - sv.preregLog] do
    let (key, old) := st.preregLog[st.preregLog.size - 1 - k']!
    pv := match old with
      | some v => pv.insert key v
      | none => pv.erase key
  let ee := Uf.EE.popTo ee k
  -- (each taken out of the state before it is popped, so that it is not shared)
  let a ← modifyGet fun s => (s.arith, { s with arith := default })
  let a := Id.run do
    let mut a := a
    while a.marks.size > k do a := a.pop
    return a
  modify fun s => { s with arith := a }
  let n ← modifyGet fun s => (s.nl, { s with nl := default })
  let n := Id.run do
    let mut n := n
    while n.marks.size > k do n := n.pop
    return n
  modify fun s => { s with nl := n }
  -- the shared terms database and the propagation marks
  modify fun s =>
    let log := s.sharedLog
    let s := { s with sharedLog := #[] }
    let s := s.undoShared log sv.sharedLog log.size
    { s with sharedLog := log.shrink sv.sharedLog }
  -- the atoms registered above level `k`
  let (reg, rlog) ← modifyGet fun s => ((s.registered, s.registerLog), { s with registered := {}, registerLog := #[] })
  let mut reg := reg
  for i in [sv.registerLog:rlog.size] do reg := reg.erase rlog[i]!
  modify fun s => { s with registered := reg, registerLog := rlog.shrink sv.registerLog }
  -- the skolem definitions activated above level `k`
  modify fun s =>
    let gone := s.skActive.extract sv.skActive s.skActive.size
    { s with skActive := s.skActive.shrink sv.skActive,
             ufFunctionTerms := s.ufFunctionTerms.shrink sv.ufFunctionTerms,
             arithShared := s.arithShared.shrink sv.arithShared,
             setsShared := s.setsShared.shrink sv.setsShared,
             stringsShared := s.stringsShared.shrink sv.stringsShared,
             atomRequests := s.atomRequests.shrink sv.atomRequests,
             skActiveSet := gone.foldl (·.erase ⟨·⟩) s.skActiveSet }
  modify fun s => { s with
    assignment := asg, assignTrail := s.assignTrail.shrink sv.assignTrail,
    preregVisited := pv, preregLog := s.preregLog.shrink sv.preregLog,
    ufFacts := s.ufFacts.shrink sv.ufFacts, ufHead := sv.ufHead,
    dtFacts := s.dtFacts.shrink sv.dtFacts, dtHead := sv.dtHead,
    setsFacts := s.setsFacts.shrink sv.setsFacts, setsHead := sv.setsHead,
    arraysFacts := s.arraysFacts.shrink sv.arraysFacts, arraysHead := sv.arraysHead,
    stringsFacts := s.stringsFacts.shrink sv.stringsFacts, stringsHead := sv.stringsHead,
    stringsFmfIndex := sv.stringsFmfIndex,
    arithFacts := s.arithFacts.shrink sv.arithFacts, arithHead := sv.arithHead,
    factsAsserted := sv.factsAsserted, inConflict := sv.inConflict,
    theoryConflict := sv.theoryConflict, propagated := s.propagated.shrink sv.propagated,
    asserted := s.asserted.shrink sv.asserted,
    saved := s.saved.shrink k, level := k, ee, satQueue := #[] }
  let qst ← modifyGet fun s => (s.quant.st, { s with quant := { s.quant with st := default } })
  let qst := qst.popTo k
  modify fun s =>
    let (qf, qh) := s.quantSaved[k]?.getD (s.quantFacts.size, s.quantHead)
    { s with quant := { s.quant with st := qst }, quantFacts := s.quantFacts.shrink qf,
             quantHead := qh, quantSaved := s.quantSaved.shrink k,
             modelUnsoundAt := s.modelUnsoundAt.filter (· ≤ k) }

/-- Raise the context level to `k` (pushes are implicit in cvc5's traces). -/
def raiseTo (k : Nat) : EngineM Unit := do
  while (← get).level < k do pushLevel

/-- The atoms of a formula, as the CNF stream meets them: left to right, through
the Boolean connectives. -/
partial def formulaAtoms (n : Node) (acc : Array Node) : Array Node :=
  match n with
  | .app (.kind k) cs =>
    let bool := cs.all (·.typeHint == some .boolean)
    if k == .NOT || k == .AND || k == .OR || k == .IMPLIES || k == .XOR || k == .ITE ||
        (k == .EQUAL && bool) then
      cs.foldl (fun a c => formulaAtoms c a) acc
    else if acc.contains n then acc else acc.push n
  | .const (.boolean _) => acc
  | _ => if acc.contains n then acc else acc.push n

end Telos.Solver
