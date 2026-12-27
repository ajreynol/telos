import Telos.Solver.Theory.TheoryEngine
import Telos.Solver.Prop.CnfStream
import Telos.Solver.Prop.Minisat.Minisat
import Telos.Preprocess.Preprocess

/-!
# The prop engine: the SAT solver and the theory engine

A port of cvc5's `PropEngine` and `TheoryProxy` (`src/prop/prop_engine.cpp`,
`src/prop/theory_proxy.cpp`), with MiniSat (`Telos/Solver/Prop/Minisat/Minisat.lean`)
as the SAT solver and the CNF stream (`Telos/Solver/Prop/CnfStream.lean`) between the two:
- the input formulas are translated by the CNF stream; their atoms get SAT
  literals and are preregistered (eagerly, `TheoryPreregistrar`), and again
  after a backtrack above the level they were preregistered at;
- the literals the SAT solver assigns are queued, and asserted to the theory
  engine at its next check (`theoryCheck`), whose propagations the SAT solver
  takes (`theoryPropagate`), and explains when it needs to
  (`explainPropagation`);
- the theories' lemmas, and their conflicts (negated, explained by literals of
  the SAT solver), go through the CNF stream to the SAT solver, which queues
  them, as it is busy;
- the SAT solver's decision levels are context levels of the engine, above
  the level of `check-sat` (1), at which the input is asserted.

The decisions are MiniSat's own (`--decision=internal`, cvc5's default for
QF_UF and QF_UFDT): no theory asks for one, and there is no decision engine.

`TheoryProxy` is all the SAT solver sees of the rest, and `Cnf.SatOp` all the
CNF stream asks of the SAT solver: that is where another CDCL(T) solver goes
(`docs/theory-engine-plan.md`, Stage 6).
-/

namespace Telos.Solver

open Telos.Solver.Minisat

/-! ## The engine's side -/

/-- `TheoryProxy::enqueueTheoryLiteral`: the SAT solver assigned a theory
literal; it is asserted at the next check. The engine's view of the SAT
assignment has it at once (`PropEngine::hasValue`). -/
@[noinline] def State.enqueueSat (l : LitInfo) (s : State) : State :=
  { s with assignment := s.assignment.insert ⟨l.atom⟩ l.pol,
           assignTrail := s.assignTrail.push ⟨l.atom⟩,
           satQueue := s.satQueue.push l }

/-- Keep the record of the literal `x`. -/
@[noinline] def State.setLitInfo (x : Nat) (l : LitInfo) (s : State) : State :=
  let infos := s.litInfos
  let s := { s with litInfos := #[] }
  let infos := if infos.size ≤ x then infos ++ Array.replicate (x + 1 - infos.size) none else infos
  { s with litInfos := infos.set! x (some l) }

/-- `TheoryProxy::theoryCheck`: the queued literals are asserted, then the
theories are checked. -/
def satCheck (e : Effort) (assignment : Array LBool) : EngineM Unit := do
  let q ← modifyGet fun s => (s.satQueue, { s with satQueue := #[], activatedSkDefs := false })
  let mut e := e
  for l in q do
    let lit := l.lit
    modifyInPlace fun s => { s with asserted := s.asserted.push lit }
    assertLit l
    -- (the decisions arrays requested while the literal was asserted, as cvc5
    -- requests them then)
    if (← read).arraysSolver then arraysDecisions
    -- `TheoryProxy::theoryCheck`: the skolem definitions the literal activates
    -- go to the decision engine, and a full check becomes a standard one
    if (← read).decision != .internal then
      let defs ← activateSkolems lit
      if !defs.isEmpty then
        modify fun s => { s with decisionLocalQueue := s.decisionLocalQueue ++ defs, activatedSkDefs := true }
        if e == .full then e := .standard
  flushLemmas
  check e assignment
  if !(← get).resourceOut then flushLemmas

/-- Where a clause given to the SAT solver comes from. -/
inductive BaseTag where
  /-- The CNF stream. -/
  | cnf (tag : Cnf.ClauseTag)
  /-- An explanation of a theory propagation, with its certificate. -/
  | theory (cert : Option SatProof.Just)
  /-- A clause that follows by unit propagation from these clauses, with their
  certificates (`stepClauses`). -/
  | derived (aux : Array (Array Node × Option SatProof.Just))
  deriving Inhabited

/-- The explanation of a propagated literal: the verified explanation
(`Uf.EE.explainLitV`), or else the equality engine's; and the certificate of the
clause it makes (the literal, or the negation of a reason), which refutes the
reasons with the literal's negation. The literals `late` are not to be reasons
(`explainAllSteps`). -/
def satExplainQuiet (lit : Node) (late : Array Node := #[]) : EngineM (Array Node × BaseTag) := do
  let c ← read
  -- (the theory that propagated it explains it)
  let byArith := match (← get).propagatedBy lit with
    | some (T, _) => T == .THEORY_ARITH
    | none => c.theoryOf (atomOf lit).1 == .THEORY_ARITH
  if c.arithSolver && byArith then
    -- the linear solver's explanation, and its certificate
    let (exp, steps) ← explainAllSteps #[lit] false true (late := late)
    let cert ← withArith (Arith.explainCert lit)
    if steps.isEmpty then return (exp, .theory (cert.map (.arith (exp.push (negate lit)) ·)))
    -- the certificate is over the linear solver's own explanation, which the
    -- steps give from the literals of the clause
    let e₀ ← withArith (Arith.explain lit)
    let main := ((e₀.map negate).push lit, cert.map (.arith (e₀.push (negate lit)) ·))
    return (exp, .derived (#[main] ++ (← stepClauses exp steps)))
  -- (the verified explanation, if its literals are all the SAT solver's: one
  -- that another theory propagated, such as a shared equality of arithmetic or
  -- one that arithmetic gave to the equality engine, is explained in turn)
  let asg := (← get).assignment
  let given := (← get).givenByArith
  let fromSat (l : Node) : Bool :=
    let (a, p) := atomOf l
    asg.get? ⟨a⟩ == some p && !late.contains l && !given.contains ⟨l⟩
  let (exp, steps) ← match (Uf.EE.explainLitV (← get).ee lit).filter (·.all fromSat) with
    | some exp => pure (exp, #[])
    | none =>
      modify fun s => { s with unverifiedExplains := s.unverifiedExplains + 1 }
      explainAllSteps #[lit] false true (late := late)
  let ee := (← get).ee
  -- (from the literals of the clause only, and those the linear solver
  -- explained)
  let ariths := steps.filter (·.arith)
  let lits := exp ++ ariths.map (·.lit)
  let r ← withPCache (Uf.EE.conflictOfPropagation ee (lits.push (negate lit)) lits lit (negate lit) true)
  let cert := r.toOption.map
    fun (A, q) => SatProof.Just.theory A q
  if cert.isNone then
    if let some (exp', cs) ← derivedClauses #[lit] false
        (fun ee lits => Uf.EE.conflictOfPropagation ee (lits.push (negate lit)) lits lit (negate lit) true) late then
      if exp' == exp then return (exp, .derived cs)
  if ariths.isEmpty then return (exp, .theory cert)
  let main := match cert with
    | some j@(.theory A _) => (A.map negate, some j)
    | _ => ((lits.map negate).push lit, none)
  return (exp, .derived (#[main] ++ (← stepClauses exp (neededSteps steps))))

/-! ## The SAT solver's side -/


structure PropState where
  sat : Minisat.Solver := {}
  eng : State := {}
  /-- The clauses given to the SAT solver, and those it learned, for the
  certificate of a refutation. -/
  base : Array (Array Lit × BaseTag) := #[]
  learned : Array (Array Lit) := #[]
  /-- The hint of each learned clause (`Minisat.TheoryProxy.notifySatClause`). -/
  learnedHints : Array (Array Nat) := #[]
  /-- The id of the clause that `explainLevelZero` gave each variable. -/
  zeroExpl : Std.HashMap Nat Nat := {}
  /-- The decision engine (`JustificationStrategy`), unless the mode is
  internal. -/
  dec : Decision.State := {}
  /-- The cardinality SAT literals indexed by sort, starting at size one. -/
  ufCardLits : Std.HashMap Nat (Array Lit) := {}
  /-- The total length to minimize and the SAT literals of its bounds, in order.
  The literals are kept across backtracking. -/
  stringsFmfSum : Option Node := none
  stringsFmfLits : Array Lit := #[]

abbrev PropM := ReaderT Config (StateM PropState)

instance : MonadStateOf Minisat.Solver PropM where
  get := do return (← getThe PropState).sat
  set s := modifyThe PropState fun p => { p with sat := s }
  modifyGet f := modifyGetThe PropState fun p =>
    let sat := p.sat
    let p := { p with sat := {} }
    let (a, sat) := f sat
    (a, { p with sat })

/-- Run an operation of the engine; the formulas it gave the decision engine
are added to it (`TheoryProxy::notifyAssertion`). -/
def onEngine (x : EngineM α) : PropM α := do
  let c ← read
  let e ← modifyGetThe PropState fun p => (p.eng, { p with eng := {} })
  let (a, e) := (x.run c).run e
  let q := e.decisionQueue
  let ql := e.decisionLocalQueue
  let e := { e with decisionQueue := #[], decisionLocalQueue := #[] }
  modifyThe PropState fun p =>
    let dec := if c.decision == .internal || q.isEmpty then p.dec else p.dec.addAssertions q
    let dec := if c.decision == .internal || ql.isEmpty then dec else dec.addAssertions ql (isLocal := true)
    { p with eng := e, dec := dec }
  return a

/-- Run an operation of the decision engine, with the SAT solver's values of
the theory atoms. -/
def onDecision (x : Decision.DecM α) : PropM α := do
  let p ← getThe PropState
  let oracle : Decision.Oracle := fun atom =>
    match Cnf.getLiteral? p.eng.cnf atom with
    | some l => match p.sat.value l with
      | .tt => some true
      | .ff => some false
      | _ => none
    | none => none
  let d ← modifyGetThe PropState fun p => (p.dec, { p with dec := {} })
  let (a, d) := (x.run oracle).run d
  modifyThe PropState fun p => { p with dec := d }
  return a

def cnfState : PropM Cnf.State := do return (← getThe PropState).eng.cnf

/-- A failure: the answer will be `unknown`. -/
def satFail (why : String) : PropM Unit :=
  onEngine (modify fun s => { s with satError := s.satError <|> some (.internal why) })

/-- The SAT literal of a node. -/
def satLit (n : Node) : PropM Lit := do
  match Cnf.getLiteral? (← cnfState) n with
  | some l => return l
  | none =>
    satFail s!"{n.toSmtLibLet {}} has no SAT literal"
    return Cnf.trueLit

/-- The node of a SAT literal. -/
def satNode (l : Lit) : PropM Node := do
  match Cnf.getNode? (← cnfState) l with
  | some n => return n
  | none =>
    satFail s!"the SAT literal {l.x} has no node"
    return Node.mkTrue

/-- Give the CNF stream's requests to the SAT solver, in order, from a
callback of the SAT solver: it is busy, so a clause is queued as a lemma
(`addClause_`), which this does without the SAT solver's callbacks. -/
def flushOps : PropM Unit := do
  let ops ← onEngine (modifyGet fun s =>
    (s.cnf.ops, { s with cnf := { s.cnf with ops := #[], unitVars := {} } }))
  for op in ops do
    match op with
    | .newVar isT => modifyThe Minisat.Solver fun s => (Minisat.Solver.addVar s true true isT).2
    | .phase l => modifyThe Minisat.Solver (·.freezePolarity l)
    | .restartUnit l => Minisat.Solver.queueClause #[l] false
    | .clause lits removable tag =>
      let id ← modifyGetThe PropState fun p => (2 * p.base.size, { p with base := p.base.push (lits, .cnf tag) })
      modifyThe Minisat.Solver fun s =>
        if !s.ok then s else
        match Minisat.Solver.filterClause s lits with
        | none => s
        | some (out, _) =>
          if s.busy then
            let s := s.modifyCert fun c => { c with lemmasId := c.lemmasId.push id }
            { s with lemmas := s.lemmas.push out, lemmasRemovable := s.lemmasRemovable.push removable }
          else { s with ok := false }

/-- Run an operation of the engine, then give the SAT solver what it asks. -/
def onEngineF (x : EngineM α) : PropM α := do
  let a ← onEngine do
    let a ← x
    unless (← get).resourceOut do
      flushLemmas
      flushBv
    return a
  unless (← getThe PropState).eng.resourceOut do flushOps
  return a

def toEffort : Minisat.Effort → Effort
  | .standard => .standard
  | .full => .full

/-- The smallest accepted bound of each sort, from the current SAT trail. -/
def noteUfCardBounds : PropM Unit := do
  let p ← getThe PropState
  if p.ufCardLits.isEmpty then return
  let bounds := p.eng.ufCardSorts.filterMap fun s => do
    let lits ← p.ufCardLits.get? s
    let i ← lits.findIdx? (fun l => p.sat.value l == .tt)
    let guard ← Cnf.getNode? p.eng.cnf lits[i]!
    return ({ sort := s, size := i + 1, guard } : Uf.Cardinality.Bound)
  modifyThe PropState fun p => { p with eng := { p.eng with ufCardBounds := bounds } }

/-- `STRAT_UF_CARD`: try upper bounds in increasing order until a true
literal is found. The guard is read by the cardinality solver. -/
def ufCardDecision : PropM (Option Lit) := do
  let p ← getThe PropState
  for s in p.eng.ufCardSorts do
    let lits := p.ufCardLits.getD s #[]
    if let some l := lits.find? (fun l => p.sat.value l != .ff) then
      if p.sat.value l == .undef then return some l
      continue
    let guard := Uf.Cardinality.guard s (lits.size + 1)
    let l ← onEngineF do
      let c ← read
      withCnf (Cnf.newLiteral (cnfHost c) guard false false)
    modifyThe PropState fun p => { p with ufCardLits := p.ufCardLits.insert s (lits.push l) }
    return some l
  return none

/-- Give the quantifiers engine the SAT solver's values of the Boolean constants
that it reads. -/
def noteCeVals : PropM Unit := do
  let p ← getThe PropState
  let bs := p.eng.quant.ceBools
  if bs.isEmpty then return
  let vals : Std.HashMap Key Bool := bs.foldl (fun m g =>
    match Cnf.getLiteral? p.eng.cnf g with
    | some l => match p.sat.value l with
      | .tt => m.insert ⟨g⟩ true
      | .ff => m.insert ⟨g⟩ false
      | _ => m
    | none => m) {}
  onEngine (modify fun s => { s with quant := { s.quant with ceVals := vals } })

/-- The sum of lengths for `STRAT_STRINGS_SUM_LENGTHS`. The preprocessed
assertions already use the solved substitutions. Collect free string-like
variables and string-like applications owned by other theories. -/
def stringsFmfLengthSum (c : Config) (formulas : List Node) : Option Node := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut lengths := #[]
  let mut todo := formulas.reverse.toArray
  while !todo.isEmpty do
    let t := todo.back!
    todo := todo.pop
    if seen.contains ⟨t⟩ || t.getKind.isQuantifier then continue
    seen := seen.insert ⟨t⟩
    todo := todo ++ children t
    let input : Bool := match t with
      | .var .. => !isPurifySkolem t
      | .app .. => c.theoryOf t != .THEORY_STRINGS
      | _ => false
    if input then
      match t.typeHint with
      | some .string | some (.sequence _) => lengths := lengths.push (Strings.mkLen t)
      | _ => pure ()
  match lengths with
  | #[] => return none
  | #[l] => return some l
  | _ => return some (Node.mkNode .ADD lengths)

/-- Try successively larger bounds on total input length. SAT backtracking
restores the current index, and each bound keeps its SAT literal. -/
partial def stringsFmfDecision : PropM (Option Lit) := do
  let p ← getThe PropState
  let some sum := p.stringsFmfSum | return none
  let start := p.eng.stringsFmfIndex
  let mut i := start
  repeat
    let l ← match (← getThe PropState).stringsFmfLits[i]? with
      | some l => pure l
      | none => do
        let bound := Node.mkNode .LEQ #[sum, Strings.intConst i]
        let f ← onEngineF (do let bound ← rewriteC bound; ensureLiteralPP bound)
        let l ← satLit f
        modifyThe PropState fun p => { p with stringsFmfLits := p.stringsFmfLits.push l }
        pure l
    let v := (← getThe Minisat.Solver).value l
    if v != .ff then
      if i != start then
        modifyThe PropState fun p => { p with eng := { p.eng with stringsFmfIndex := i } }
      return if v == .undef then some l else none
    i := i + 1

/-- The decision strategies of the ranges of bounded integers
(`IntRangeDecisionHeuristic`, a `DecisionStrategyFmf`), in the order of their
registration: the literal `n` of the range `r` is `(< r 0)` for `n = 0`, else
`(<= r (n - 1))`, rewritten and given a SAT literal (`getLiteral`, with
`ensureLiteral`); a strategy asks for its current literal while it has no
value, moves to the next when it is false, and is done (in this SAT context)
when it is true (`getNextDecisionRequest`). -/
partial def bintDecision : PropM (Option Lit) := do
  let c ← read
  let ranges := (← getThe PropState).eng.quant.bintRanges
  for i in [0:ranges.size] do
    let r := ranges[i]!
    let (done, cur) := ((← getThe PropState).eng.quant.st.bint[i]?).getD (false, 0)
    if done then continue
    let mut cur := cur
    repeat
      let eng := (← getThe PropState).eng
      let ord := { c.arith.order with fresh := eng.ee.freshIds }
      let lit ← onEngine (rewriteAt (if cur == 0 then Node.mkNode .LT #[r, .const (.integer 0)]
        else Node.mkNode .LEQ #[r, .const (.integer ((cur : Int) - 1))]) ord)
      -- (`getLiteral`'s `ensureLiteral`: the literal is the preprocessed one)
      let lit ← onEngineF (ensureLiteralPP lit)
      let l ← satLit lit
      let set (v : Bool × Nat) : PropM Unit := onEngine (modify fun s =>
        let b := s.quant.st.bint
        let b := if b.size ≤ i then b ++ Array.replicate (i + 1 - b.size) (false, 0) else b
        { s with quant := { s.quant with st := { s.quant.st with bint := b.set! i v } } })
      match (← getThe PropState).sat.value l with
      | .undef => set (false, cur); return some l
      | .ff => cur := cur + 1
      | .tt => set (true, cur); break
  return none

/-- `TheoryEngine::getExplanation`: the explanation of the literal `n` (`l` for
the SAT solver), from literals assigned before it if it is true. A fact that a
theory inferred can become a literal of the SAT solver after `n` was propagated
from it: it is then explained in turn. As a reason, it would come after its
consequence on the trail, which conflict analysis cannot handle. -/
partial def explainEarlier (l : Lit) (n : Node) (late : Array Node := #[]) :
    PropM (Array Node × BaseTag) := do
  let r ← onEngine (satExplainQuiet n late)
  let mut late' := late
  if (← getThe Minisat.Solver).value l == .tt then
    for e in r.1 do
      let v := (← satLit e).var
      let sat ← getThe Minisat.Solver
      if sat.trailIndex v > sat.trailIndex l.var && !late'.contains e then late' := late'.push e
  if late'.size == late.size then return r
  explainEarlier l n late'

instance : TheoryProxy PropM where
  spendSearchStep := do
    if (← read).resourceLimit.isNone then return true
    onEngine spendResource
  theoryCheck e := do
    if e matches .full then
      noteCeVals
      if (← read).finiteModelFind then noteUfCardBounds
    let sat ← getThe Minisat.Solver
    let assignment := if e matches .full then sat.assigns else #[]
    let exhausted ← onEngineF do
      satCheck (toEffort e) assignment
      return (← get).resourceOut
    if exhausted then modifyThe Minisat.Solver fun s => { s with resourceOut := true }
  theoryPropagate := do
    let lits ← onEngine (modifyGet fun s => (s.propagated, { s with propagated := #[] }))
    lits.mapM satLit
  explainPropagation l := do
    let n ← satNode l
    let (exp, tag) ← explainEarlier l n
    onEngineF do emit (.explain (← level) n (Uf.EE.mkAnd exp))
    let mut out := #[l]
    for e in (if exp.isEmpty then #[Node.mkTrue] else exp) do out := out.push (← satLit e).neg
    let clause := out
    let id ← modifyGetThe PropState fun p => (2 * p.base.size, { p with base := p.base.push (clause, tag) })
    return (clause, id)
  enqueueTheoryLiteral l := do
    let info ← match (← getThe PropState).eng.litInfos[l.x]?.join with
      | some info => pure info
      | none =>
        let info := LitInfo.of (← read) (← satNode l)
        modifyThe PropState fun p => { p with eng := p.eng.setLitInfo l.x info }
        pure info
    modifyThe PropState (inPlace fun p => { p with eng := p.eng.enqueueSat info })
  contextPush := do
    onEngine pushLevel
    if (← read).decision != .internal then
      modifyThe PropState fun p => { p with dec := p.dec.push }
  contextPop n := do
    onEngine do
      let lvl := (← get).level
      popTo (lvl - n)
      -- (cvc5 pops one level at a time)
      if (← read).events then for i in [0:n] do emit (.pop (lvl - 1 - i))
    if (← read).decision != .internal then
      modifyThe PropState fun p => { p with dec := p.dec.pop n }
  notifyBacktrack := onEngineF satBacktrack
  getNextDecisionRequest := do
    -- the decision strategies of the counterexample literals (`DecisionManager`),
    -- then the decision engine's
    let p ← getThe PropState
    for g in p.eng.quant.ceLits do
      if let some l := Cnf.getLiteral? p.eng.cnf g then
        if p.sat.value l == .undef then return (l, true, false)
    if let some l ← ufCardDecision then return (l, true, false)
    if let some l ← stringsFmfDecision then return (l, true, false)
    -- the ranges of bounded integers (`STRAT_QUANT_BOUND_INT_SIZE`)
    if let some l ← bintDecision then return (l, true, false)
    -- the theory of arrays' (`STRAT_ARRAYS`): its requests in order, each taken
    -- off its queue (a pop that backtracking undoes); MiniSat asks again when
    -- the literal has a value
    let arr := (← getThe PropState).eng.ee.arrays
    if arr.decHead < arr.decisions.size then
      let lit := arr.decisions[arr.decHead]!
      onEngine (modify fun s => { s with ee := { s.ee with arrays := { s.ee.arrays with decHead := s.ee.arrays.decHead + 1 } } })
      return (← satLit lit, true, false)
    if (← read).decision == .internal then return (Lit.undef, false, false)
    let (d, stop) ← onDecision Decision.getNext
    match d with
    | some (atom, v) =>
      let l ← satLit atom
      return (if v then l else l.neg, false, stop)
    | none => return (Lit.undef, false, stop)
  isDecisionEngineDone := do
    if (← read).decision == .internal then return false
    onDecision Decision.isDone
  theoryNeedCheck := onEngine do
    let s ← get
    return s.outputUsed || s.lemmasAdded || s.activatedSkDefs
  notifySatClause c hint := modifyThe PropState fun p =>
    { p with learned := p.learned.push c, learnedHints := p.learnedHints.push hint }
  notifyRestart := pure ()
  notifyDecision l req := do
    -- (`--trace-events` only, as cvc5's patched `-o theory-events`: not an
    -- event of the theories, so not recorded)
    if (← read).traceEvents then
      let p ← getThe PropState
      let lvl ← onEngine (return (← get).level)
      match Cnf.getNode? p.eng.cnf l with
      | some n => dbgTrace s!"(decide {lvl} {if req then "theory" else "sat"} {n.toSmtLibLet {}})" fun _ => pure ()
      | none => pure ()

/-! ## Solving -/

/-- Give the CNF stream's requests to the SAT solver, which is not busy:
`addClause` adds the clauses (and propagates units). -/
def flushOpsTop : PropM Unit := do
  let ops ← onEngine (modifyGet fun s =>
    (s.cnf.ops, { s with cnf := { s.cnf with ops := #[], unitVars := {} } }))
  for op in ops do
    match op with
    | .newVar isT => let _ ← Minisat.Solver.newVar true true isT
    | .phase l => modifyThe Minisat.Solver (·.freezePolarity l)
    | .restartUnit l => Minisat.Solver.queueClause #[l] false
    | .clause lits removable tag =>
      let id ← modifyGetThe PropState fun p => (2 * p.base.size, { p with base := p.base.push (lits, .cnf tag) })
      let _ ← Minisat.Solver.addClause lits removable id

/-- Run an operation of the engine outside the search. -/
def onEngineTop (x : EngineM α) : PropM α := do
  let a ← onEngine (do let a ← x; flushLemmas; return a)
  flushOpsTop
  return a

/-- `PropEngine`: assert the formulas, and solve. -/
def propSolve (formulas : List Node) : PropM Minisat.Solver.Result := do
  let c ← read
  Minisat.Solver.init
  onEngine do
    initSolvers
    let ctx ← eeCtx
    modify fun s => { s with ee := { Uf.EE.init ctx with dt := { enabled := c.dtSolver }, sets := { enabled := c.setsSolver }, strings := { enabled := c.stringsSolver }, arrays := { enabled := c.arraysSolver, eagerIndex := c.arraysEagerIndex, optLinear := c.arraysOptLinear } } }
  -- `PropEngine::finishInit`: `true` and `(not false)`, at level 0
  -- (the inputs of the certificate: these two, then the formulas)
  onEngineTop do
    let s0 ← newSatSource (.input 0)
    withCnf (Cnf.convertAndAssert (cnfHost c) Node.mkTrue false (src := s0))
    let s1 ← newSatSource (.input 1)
    withCnf (Cnf.convertAndAssert (cnfHost c) (Node.notNode Node.mkFalse) false (src := s1))
  let formulas ← onEngine (formulas.mapM internC)
  -- the context level of `check-sat`
  onEngine pushLevel
  -- the node ids that the arithmetic solver approximates (by first occurrence)
  onEngine (modify fun s => { s with arith := formulas.foldl Arith.State.noteAges s.arith })
  -- `notifyInputFormulas`: the formulas go to the decision engine first, before
  -- the lemmas that their conversion may give
  -- (skolem definitions wait until they become relevant, `jh-skolem-rlv=ASSERT`)
  if c.decision != .internal then
    let mut defs : Std.HashMap Key Node := {}
    let mut plain := #[]
    for f in formulas do
      match skolemOfDefinition f with
      | some k => defs := defs.insert ⟨k⟩ f
      | none => plain := plain.push f
    let defs' := defs
    onEngine (modify fun s => { s with skDefs := defs' })
    let plain' := plain
    modifyThe PropState fun p => { p with dec := { p.dec.addAssertions plain' with mode := c.decision } }
  for (f, i) in formulas.zipIdx do
    onEngineTop do
      let src ← newSatSource (.input (i + 2))
      withCnf (Cnf.convertAndAssert (cnfHost c) f false (src := src))
  -- `TheoryProxy::presolve`: the decision engine's, then the theories'
  modifyThe PropState fun p => { p with dec := p.dec.presolve }
  if c.arithSolver then onEngineTop (withArith Arith.presolve)
  if c.nlSolver then onEngineTop nlPresolve
  if c.stringsFmf && c.stringsSolver then
    modifyThe PropState fun p => { p with stringsFmfSum := stringsFmfLengthSum c formulas }
  onEngine (modify fun s => { s with satBusy := true })
  Minisat.Solver.solve

/-- The inputs of the certificate of a refutation of `formulas`. -/
def certInputs (formulas : List Node) : Array Node :=
  #[Node.mkTrue, Node.notNode Node.mkFalse] ++ formulas.toArray

/-- After a refutation: the theory propagations at level 0 that the SAT solver
did not ask to explain are explained now (their reasons still hold), so that
the certificate has their clauses. Post hoc: nothing is printed. -/
def explainLevelZero : PropM Unit := do
  let s ← getThe Minisat.Solver
  for p in s.trail do
    let d := s.vardata[p.var]!
    if d.level == 0 && d.reason == Minisat.CRef.lazy then
      let n ← satNode p
      let (exp, tag) ← explainEarlier p n
      let mut out := #[p]
      for e in (if exp.isEmpty then #[Node.mkTrue] else exp) do out := out.push (← satLit e).neg
      let clause := out
      modifyThe PropState fun q =>
        { q with base := q.base.push (clause, tag), zeroExpl := q.zeroExpl.insert p.var (2 * q.base.size) }

/-- A clause of a refutation before its certificate: its literals, the clauses
it follows from by unit propagation instead (`derived`), and what justifies
it, made when used. -/
structure BaseClause where
  clause : SatProof.Clause
  derived : Option (Uf.EE.PCM (Array (Array Node × Option SatProof.Just))) := none
  just : Uf.EE.PCM (Option SatProof.Just) := pure none

/-- The clauses given to the SAT solver. -/
def baseClauses (p : PropState) : Option (Array BaseClause) :=
  let proofs := p.eng.ee.strings.factProofs
  -- (without internal facts of strings, no proof has a hole)
  let noHoles := proofs.isEmpty
  let fill (j : Option SatProof.Just) : Uf.EE.PCM (Option SatProof.Just) := if noHoles then pure j else match j with
    | some (.theory A q) => do return (← (Uf.EE.fillHoles proofs q).run).map (SatProof.Just.theory A ·)
    | j => pure j
  let fillAux (aux : Array (Array Node × Option SatProof.Just)) : Uf.EE.PCM (Array (Array Node × Option SatProof.Just)) :=
    aux.mapM fun (d, j) => do return (d, ← fill j)
  let toNodes (c : Array Lit) : Option SatProof.Clause := c.mapM (Cnf.getNode? p.eng.cnf)
  p.base.mapM fun (c, tag) => do
    let clause ← toNodes c
    match tag with
    | .cnf (.defn n) => some { clause, just := pure (some (.defn n)) }
    | .cnf (.src k) => match p.eng.satSources[k]? with
      | some (.derived aux) => some { clause, derived := some (fillAux aux) }
      | some (.input i) => some { clause, just := pure (some (.input i)) }
      | some (.theory cert) => some { clause, just := pure (cert.map fun (A, q) => .theory A q) }
      | some (.lemma cert) => some { clause, just := do return (← cert).map fun (F, q) => .lemma F q }
      | some (.arith cert) => some { clause, just := fun c => ((cert ()).map fun (A, q) => .arith A q, c) }
      | some (.bv i) => some { clause, just := pure (some (.bv i)) }
      | none => some { clause }
    | .theory j => some { clause, just := fill j }
    | .derived aux => some { clause, derived := some (fillAux aux) }

/-- The clauses of `db` (those before `top`) that refute the negations of the
literals of `c` by unit propagation, as indices; none if it finds no conflict. -/
def unitCore (db : Array SatProof.Clause) (top : Nat) (c : SatProof.Clause) : Option (Array Nat) := Id.run do
  -- each true literal, with the clause it is propagated by
  let mut reason : Std.HashMap Key (Option Nat) := c.foldl (fun m l => m.insert ⟨negate l⟩ none) {}
  let mut conflict : Option Nat := none
  let mut changed := true
  while changed && conflict.isNone do
    changed := false
    for i in [0:top] do
      let d := db[i]!
      let mut open_ : Option Node := none
      let mut many := false
      for l in d do
        if !reason.contains ⟨negate l⟩ then
          if open_.isSome then many := true; break
          else open_ := some l
      if many then continue
      match open_ with
      | none =>
        conflict := some i
        break
      | some l =>
        if !reason.contains ⟨l⟩ then
          reason := reason.insert ⟨l⟩ (some i)
          changed := true
  let some k := conflict | return none
  let mut out : Array Nat := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut todo := #[k]
  while !todo.isEmpty do
    let i := todo.back!
    todo := todo.pop
    if seen.contains i then continue
    seen := seen.insert i
    out := out.push i
    for l in db[i]! do
      if let some (some j) := reason.get? ⟨negate l⟩ then todo := todo.push j
  return some out

/-- The clauses of a refutation that it uses, going back from the empty clause
(`base` first, then `learned`, in order); all of them if a step does not
follow. -/
def usedClauses (base learned : Array SatProof.Clause) (indexed ordered : Bool := true) : Array Bool := Id.run do
  let db := base ++ learned
  let all := db.map fun _ => true
  let mut used := db.map fun _ => false
  if indexed && !ordered then
    -- By watched literals (`Watcher`): the hint of each learned clause, from
    -- the clauses before it, then back from the empty clause through them.
    let mut w := SatProof.Watcher.ofClauses base
    let mut hints : Array (Option (Array Nat × Array Nat)) := Array.mkEmpty (learned.size + 1)
    for c in learned do
      let (h, w') := w.traceCore c (full := false)
      hints := hints.push h
      w := w'.add c
    let (h, wEnd) := w.traceCore #[] (full := false)
    hints := hints.push h
    let mut done : Array Bool := #[]
    for k in [0:learned.size + 1] do
      let top := db.size - k
      if k == 0 || used[top]! then
        match hints[learned.size - k]! with
        | some (core, lits) =>
          for j in core do used := used.set! j true
          let (rs, d) := wEnd.baseReasons lits done
          done := d
          for j in rs do used := used.set! j true
        | none =>
          let c : SatProof.Clause := if k == 0 then #[] else db[top]!
          let some trace := unitCore db top c | return all
          for j in trace do used := used.set! j true
    return used
  -- (the ordered trace, for proofs, by `UnitIndex`)
  let index := if indexed then some (SatProof.UnitIndex.ofClauses db) else none
  for k in [0:learned.size + 1] do
    let top := db.size - k
    let c : SatProof.Clause := if k == 0 then #[] else db[top]!
    if k == 0 || used[top]! then
      let hint := index.bind fun index => index.core top c ordered
      let some trace := hint.orElse fun _ => unitCore db top c | return all
      for j in trace do used := used.set! j true
  return used

/-- The certificate's clauses for the base clauses used: those of their
justifications, and the clauses derived from them (`BaseClause.derived`),
which come first among the learned ones; with the index of each base clause
among them (in `clauses`, then in `derived`), if it has one, and the indices
of the clauses that each derived one follows from. -/
private structure CertClauses where
  clauses : Array (SatProof.Clause × SatProof.Just) := #[]
  derived : Array SatProof.Clause := #[]
  index : Array (Option Nat) := #[]
  derivedHints : Array (Array Nat) := #[]

private def certClauses (base : Array BaseClause) (used : Array Bool) :
    OptionT Uf.EE.PCM CertClauses := do
  let mut clauses : Array (SatProof.Clause × SatProof.Just) := #[]
  let mut derived : Array SatProof.Clause := #[]
  let mut derivedHints : Array (Array Nat) := #[]
  -- the index in `clauses`, or `k` for the derived clause `k`
  let mut index : Array (Option (Bool × Nat)) := Array.replicate base.size none
  for i in [0:base.size] do
    if !used[i]! then continue
    let some b := base[i]? | continue
    match b.derived with
    | some aux =>
      let mut hint := #[]
      for (d, j) in ← OptionT.lift aux do
        if let some j := j then
          hint := hint.push clauses.size
          clauses := clauses.push (d, j)
      index := index.set! i (some (false, derived.size))
      derived := derived.push b.clause
      -- (in the order of propagation: `aux` has first the clause that the others
      -- serve, and each step before those that explain its literals)
      derivedHints := derivedHints.push hint.reverse
    | none =>
      if let some j ← OptionT.lift b.just then
        index := index.set! i (some (true, clauses.size))
        clauses := clauses.push (b.clause, j)
  let n := clauses.size
  return { clauses, derived, derivedHints
           index := index.map (·.map fun (inClauses, k) => if inClauses then k else n + k) }

/-! ### Hints from the SAT solver

A refutation with the hints of MiniSat's conflict analysis
(`Minisat.Solver.analyze`): each learned clause with the clauses that it
follows from by unit propagation, and a unit clause for each literal assigned
at level 0 (LRAT-style), so that a hint names the units of the level-0
literals it needs rather than their derivations. A reference in a hint (a
*ref*): `4 * i` for the clause `i` of `base`, `4 * j + 1` for the learned
clause `j`, `4 * z + 2` for the unit of the level-0 literal `z`
(`Minisat.CertInfo.zeros`). Nothing here is trusted: the certificate's hints are
checked (`SatProof.checkHinted`). -/

/-- A step of a hinted refutation: a learned clause, or the unit of a level-0
literal. -/
private inductive Step where
  | learned (j : Nat)
  | zero (z : Nat)
  deriving Inhabited

private structure HintedTrim where
  /-- The base clauses used. -/
  usedBase : Array Bool
  /-- The steps used, in order, with their hints. -/
  steps : Array (Step × Array Nat)
  /-- The hint of the empty clause. -/
  final : Array Nat
  zeros : Array Minisat.Zero

/-- The ref of a clause id of MiniSat (`Minisat.noId`). -/
@[inline] private def refOfId (x : Nat) : Option Nat :=
  if x == Minisat.noId then none else if x % 2 == 0 then some (2 * x) else some (2 * x - 1)

/-- The value of a literal under `val` (by variable: 0 none, 1 true, 2 false):
0 none, 1 true, 2 false. -/
@[inline] private def litValue (val : ByteArray) (l : Lit) : UInt8 :=
  let b := val[l.var]!
  if b == 0 then 0 else if (b == 1) != l.sign then 1 else 2

@[inline] private def setTrue (val : ByteArray) (l : Lit) : ByteArray :=
  val.set! l.var (if l.sign then 2 else 1)

/-- Unit propagation from the negations of the literals of `c` through the
clauses `hint`, in passes, as `SatProof.rup` does on their terms: whether it
reaches a conflict. `val` comes back as it was. -/
private def rupLits (val : ByteArray) (c : Array Lit) (hint : Array (Array Lit)) : Bool × ByteArray :=
  Id.run do
  let mut val := val
  let mut set : Array Lit := #[]
  let mut ok := true
  for l in c do
    let v := litValue val l
    if v == 1 then ok := false; break
    if v == 0 then
      val := setTrue val l.neg
      set := set.push l
  let mut found := false
  if ok then
    let mut changed := true
    while changed && !found do
      changed := false
      for d in hint do
        let mut open_ := Lit.undef
        let mut count := 0
        for l in d do
          if litValue val l != 2 then
            count := count + 1
            open_ := l
            if count > 1 then break
        if count == 0 then
          found := true
          break
        if count == 1 && litValue val open_ == 0 then
          val := setTrue val open_
          set := set.push open_
          changed := true
  for l in set do val := val.set! l.var 0
  return (found, val)

/-- The hinted trimming: back from the empty clause through the hints, each
step checked on the SAT solver's literals; none if a hint is missing or does
not check. -/
private def hintedTrim (p : PropState) : Option HintedTrim := Id.run do
  let s := Minisat.Solver.noteZeros p.sat
  let J := p.learned.size
  if p.learnedHints.size != J || s.cert.finalConflict == Minisat.noId then return none
  -- the level-0 literals, their reasons explained since resolved
  let zs := s.cert.zeros.map fun z =>
    if !z.lazy then z else
      let r := s.vardata[z.lit.var]!.reason
      let reason := if r != Minisat.CRef.lazy && r != Minisat.CRef.undef then s.clauseId r
        else p.zeroExpl.getD z.lit.var Minisat.noId
      { z with reason, lazy := false }
  -- the level-0 literal of each variable, plus one (0 if none)
  let zeroOf : Array Nat := zs.zipIdx.foldl (init := Array.replicate s.vardata.size 0)
    fun a (z, k) => a.set! z.lit.var (k + 1)
  let unitRef (k : Nat) : Option Nat :=
    let z := zs[k]!
    if z.unit != Minisat.noId then refOfId z.unit
    else if z.reason != Minisat.noId then some (4 * k + 2) else none
  let litsOf (r : Nat) : Array Lit := match r % 4 with
    | 0 => (p.base[r / 4]?.map (·.1)).getD #[]
    | 1 => p.learned[r / 4]?.getD #[]
    | _ => #[(zs[r / 4]?.map (·.lit)).getD Lit.undef]
  -- the steps in order: before the learned clause `j`, the units derived of
  -- the level-0 literals noted after the learned clauses before it
  let mut seq : Array Step := #[]
  let mut zp := 0
  for j in [0:J] do
    while zp < zs.size && zs[zp]!.learned ≤ j do
      if zs[zp]!.unit == Minisat.noId then seq := seq.push (.zero zp)
      zp := zp + 1
    seq := seq.push (.learned j)
  while zp < zs.size do
    if zs[zp]!.unit == Minisat.noId then seq := seq.push (.zero zp)
    zp := zp + 1
  let mut usedB := Array.replicate p.base.size false
  let mut usedL := Array.replicate J false
  let mut usedZ := Array.replicate zs.size false
  -- (the units added to the current hint, by the step's number)
  let mut stamp : Array Nat := Array.replicate zs.size 0
  let mut val := ByteArray.mk (Array.replicate s.vardata.size 0)
  -- the empty clause: the units of the conflict's literals, then the conflict
  let some rF := refOfId s.cert.finalConflict | return none
  let mut final := #[]
  for l in litsOf rF do
    let k := zeroOf[l.var]!
    if k == 0 then return none
    if stamp[k - 1]! == 1 then continue
    stamp := stamp.set! (k - 1) 1
    let some u := unitRef (k - 1) | return none
    final := final.push u
  final := final.push rF
  let (ok, val') := rupLits val #[] (final.map litsOf)
  val := val'
  if !ok then return none
  let mark (r : Nat) (usedB usedL usedZ : Array Bool) : Array Bool × Array Bool × Array Bool :=
    match r % 4 with
    | 0 => (usedB.set! (r / 4) true, usedL, usedZ)
    | 1 => (usedB, usedL.set! (r / 4) true, usedZ)
    | _ => (usedB, usedL, usedZ.set! (r / 4) true)
  for r in final do (usedB, usedL, usedZ) := mark r usedB usedL usedZ
  let mut steps : Array (Step × Array Nat) := #[]
  for t in [0:seq.size] do
    let step := seq[seq.size - 1 - t]!
    let tag := t + 2
    let used := match step with
      | Step.learned j => usedL[j]!
      | Step.zero z => usedZ[z]!
    if !used then continue
    let mut c : Array Lit := #[]
    let mut refs : Array Nat := #[]
    -- (the level-0 literals it can use: those noted before the learned
    -- clause, or before the level-0 literal)
    let mut isZero := false
    let mut before := 0
    match step with
    | Step.learned j =>
      let some rs := p.learnedHints[j]!.mapM refOfId | return none
      c := p.learned[j]!
      refs := rs
      before := j
    | Step.zero z =>
      let some r := refOfId zs[z]!.reason | return none
      -- (its reason, before it)
      if r % 4 == 1 && r / 4 ≥ zs[z]!.learned then return none
      c := #[zs[z]!.lit]
      refs := #[r]
      isZero := true
      before := z
    -- the units of the level-0 literals of the clauses of the hint
    let mut hint := #[]
    for r in refs do
      for l in litsOf r do
        let k := zeroOf[l.var]!
        if k == 0 then continue
        if isZero then
          if k - 1 == before then continue
          if k - 1 > before then return none
        else if zs[k - 1]!.learned > before then continue
        if stamp[k - 1]! == tag then continue
        stamp := stamp.set! (k - 1) tag
        let some u := unitRef (k - 1) | return none
        hint := hint.push u
    hint := hint ++ refs
    let (ok, val') := rupLits val c (hint.map litsOf)
    val := val'
    if !ok then return none
    for r in hint do (usedB, usedL, usedZ) := mark r usedB usedL usedZ
    steps := steps.push (step, hint)
  return some { usedBase := usedB, steps := steps.reverse, final, zeros := zs }

/-- The certificate of a hinted trimming (`hintedTrim`). A clause it uses that
has no certificate is left out, with its references: the check then fails,
as another trimming would, since the refutation needs the clause. -/
private def hintedCert (p : PropState) (base : Array BaseClause) (learned : Array SatProof.Clause)
    (t : HintedTrim) : OptionT Uf.EE.PCM SatProof.Cert := do
  -- (the literals of the level-0 units first, before the justifications)
  let some units := t.steps.mapM (fun (step, _) => match step with
      | Step.zero z => Cnf.getNode? p.eng.cnf t.zeros[z]!.lit
      | Step.learned _ => some Node.mkTrue) | failure
  let cc ← certClauses base t.usedBase
  let n := cc.clauses.size
  -- the index of each step, by learned clause and by level-0 literal
  let mut ofL : Array (Option Nat) := Array.replicate learned.size none
  let mut ofZ : Array (Option Nat) := Array.replicate t.zeros.size none
  let mut ls := cc.derived
  let mut hs := cc.derivedHints
  for ((step, h), u) in t.steps.zip units do
    hs := hs.push (h.filterMap fun r => match r % 4 with
      | 0 => cc.index[r / 4]!
      | 1 => ofL[r / 4]!
      | _ => ofZ[r / 4]!)
    match step with
    | Step.learned j =>
      ofL := ofL.set! j (some (n + ls.size))
      ls := ls.push learned[j]!
    | Step.zero z =>
      ofZ := ofZ.set! z (some (n + ls.size))
      ls := ls.push #[u]
  let final := t.final.filterMap fun r => match r % 4 with
    | 0 => cc.index[r / 4]!
    | 1 => ofL[r / 4]!
    | _ => ofZ[r / 4]!
  return { clauses := cc.clauses, learned := ls, hints := hs.push final,
           bvTerms := p.eng.bvInputs.terms, bvAtoms := p.eng.bvAtoms }

/-- **The certificate of a refutation**: the clauses it uses, as literals of
terms, with their justifications; those with none (lemmas with no proof) are
left out, and the check fails if the refutation needs them. Unordered, it
uses the SAT solver's hints if they hold (`hintedTrim`). -/
def buildCert (p : PropState) (indexed ordered : Bool := true) : Option SatProof.Cert :=
  (go.run' p.eng.pcache).run
where
  go : OptionT Uf.EE.PCM SatProof.Cert := do
  let some base := baseClauses p | failure
  let some learned := p.learned.mapM fun c => c.mapM (Cnf.getNode? p.eng.cnf) | failure
  if indexed && !ordered then
    if let some t := hintedTrim p then
      if let some cert ← OptionT.lift (hintedCert p base learned t).run then return cert
  let used := usedClauses (base.map (·.clause)) learned indexed ordered
  let cc ← certClauses base used
  let learned := (learned.zipIdx.filter fun (_, i) => used[base.size + i]!).map (·.1)
  return { clauses := cc.clauses, learned := cc.derived ++ learned, bvTerms := p.eng.bvInputs.terms,
           bvAtoms := p.eng.bvAtoms }

/-- The clauses that `buildCert` leaves out for want of a certificate, with the
label of their source (the theory and inference of the lemma or conflict):
for the diagnosis of a certificate that does not check. -/
def unjustifiedClauses (p : PropState) : Array (SatProof.Clause × String) := go.run' p.eng.pcache
where
  go : Uf.EE.PCM (Array (SatProof.Clause × String)) := do
  let some base := baseClauses p | return #[]
  let learned : Array SatProof.Clause :=
    (p.learned.mapM fun (c : Array Lit) => c.mapM (Cnf.getNode? p.eng.cnf)).getD #[]
  let used := usedClauses (base.map (·.clause)) learned (indexed := false)
  let mut out := #[]
  for i in [0:base.size] do
    if !used[i]! then continue
    let some b := base[i]? | continue
    let label := match p.base[i]? with
      | some (_, .cnf (.src k)) => (p.eng.srcLabels.get? k).getD s!"source {k}"
      | _ => "a propagation's explanation"
    match b.derived with
    | some aux => for (d, j) in ← aux do if j.isNone then out := out.push (d, label)
    | none => if (← b.just).isNone then out := out.push (b.clause, label)
  return out

/-- Why a certificate of a refutation does not check, with its code:
`cert-unsat/bad-justification` (a clause's certificate does not check),
`cert-unsat/missing-proof` (the refutation follows once the clauses with no
certificate are added: their lemmas need proofs), else `cert-unsat/broken`. -/
def diagnoseCert (p : PropState) (inputs : Array Node) (cert : SatProof.Cert) : Unknown :=
  let why := cert.why inputs
  if why.startsWith "the justification" || why.startsWith "a clause has" then .badJustification why
  else
    let un := unjustifiedClauses p
    let db := cert.clauses.map (·.1) ++ un.map (·.1)
    if SatProof.checkLearned db cert.learned.toList then
      let labels := un.foldl (fun (acc : Array String) (_, l) => if acc.contains l then acc else acc.push l) #[]
      .missingProof labels.toList
    else .certBroken why

def bvModelOf (p : PropState) : Array (Node × MVal) :=
  bvModelOfAssignment p.eng p.sat.model

/-- **Solve formulas** with the SAT solver and the theory engine. A `sat`
answer comes with the engine's state, from which the caller builds a model
(and checks it); the SAT solver's Boolean variables are added to the
literals asserted, with their values. An `unsat` answer is not certified yet
(that needs the SAT solver's refutation, `docs/theory-engine-plan.md`,
Stage 6), and so is `unknown`. -/
def runSat (c : Config) (formulas : List Node) : Result :=
  let c := { c with satMode := true, defer := false }
  let (r, p) := ((propSolve formulas).run c).run {}
  let e := p.eng
  -- (a proof needs the memory)
  let engine := if c.wantProof then none else some e
  if let some why := e.satError then
    { answer := .unknown, events := e.events, engine, why := some why }
  else match r with
  | .sat =>
    -- the values of the SAT solver's own Boolean variables
    let bools := e.cnf.booleanVariables.filterMap fun v =>
      match e.cnf.nodeToLit.get? ⟨v⟩ with
      | some l =>
        match p.sat.model[l.var]? with
        | some .tt => some v
        | some .ff => some (Node.notNode v)
        | _ => none
      | none => none
    -- arithmetic is solved if its relaxation is satisfiable and it met nothing
    -- unsupported
    let arithOk := c.arithSolver && e.arith.unsupported.isNone && e.arith.qflraStatus == .sat
    let solved := e.used.isEmpty || (e.used.all fun T =>
        [.THEORY_BOOL, .THEORY_UF, .THEORY_DATATYPES, .THEORY_SETS, .THEORY_BV].contains T ||
        (T == .THEORY_ARRAYS && c.arraysSolver) ||
        (T == .THEORY_ARITH && arithOk) ||
        -- strings, unless their last full-effort check was incomplete
        (T == .THEORY_STRINGS && c.stringsSolver && !e.ee.strings.incomplete) ||
        -- quantifiers, unless the model is unsound
        (T == .THEORY_QUANTIFIERS && c.quantSolver)) && e.modelUnsoundAt.isNone
    let unsolved := e.used.toList.filter fun T =>
      !([.THEORY_BOOL, .THEORY_UF, .THEORY_DATATYPES, .THEORY_SETS, .THEORY_BV].contains T ||
        (T == .THEORY_ARRAYS && c.arraysSolver) ||
        (T == .THEORY_ARITH && arithOk) ||
        (T == .THEORY_STRINGS && c.stringsSolver && !e.ee.strings.incomplete) ||
        (T == .THEORY_QUANTIFIERS && c.quantSolver))
    let why : Option Unknown := if solved then none
      else if e.modelUnsoundAt.isSome then
        match e.modelUnsoundWhy with
        | some (T, id) => match IncompleteId.ofName? id with
          | some i => some (.intentional T i)
          | none => some (.notPorted s!"{T} set the model unsound ({id}), which cvc5 does not")
        | none => some (.internal "the model is unsound, and no theory said so")
      else if e.ee.strings.incomplete && unsolved.contains .THEORY_STRINGS then
        some (.notPorted "strings: the last full check met a part not ported (a looping word equation, an unfolding)")
      else some (.notPorted s!"not solved: {", ".intercalate (unsolved.map (·.name))}")
    let restsOnModel : Option Unknown := if e.ee.strings.negMemUnchecked then
        some (.notPorted "strings: negative memberships are not unfolded (STRINGS_RE_UNFOLD_NEG)")
      else if e.bvSeen.size != e.bvAtoms.size ||
          e.bvInputs.terms.any (fun t => t.getKind.theoryId == .THEORY_BV && !t.isConst) then
        some (.notPorted "bit-vectors: an atom or word operation was left abstract")
      else none
    { answer := if solved then .sat else .unknown, events := e.events, engine, ee := e.ee, why, restsOnModel,
      asserted := e.asserted ++ bools,
      arithModel := if !arithOk then #[] else arithModelOf c e,
      bvModel := bvModelOf p }
  | .unsat =>
    -- the certificate, post hoc
    let p := ((explainLevelZero.run c).run p).2
    let inputs := certInputs formulas
    -- Preserve the clause order of printed proofs.
    match buildCert p (ordered := c.wantProof) with
    | some cert =>
      if cert.check inputs then { answer := .unsat, events := e.events, engine, satCert := some (inputs, cert) }
      else match buildCert p (indexed := false) with
        | some retry =>
          if retry.check inputs then { answer := .unsat, events := e.events, engine, satCert := some (inputs, retry) }
          else { answer := .unknown, events := e.events, engine, why := some (diagnoseCert p inputs retry) }
        | none => { answer := .unknown, events := e.events, engine, why := some (diagnoseCert p inputs cert) }
    | none => { answer := .unknown, events := e.events, engine,
                why := some (.internal "a clause of the SAT solver's refutation has no literals of terms") }
  | .unknown => { answer := .unknown, events := e.events, engine, why := some (.internal "the SAT solver stopped") }
  | .resourceOut => { answer := .unknown, events := e.events, engine, why := some .resourceOut }

end Telos.Solver

namespace Telos.Solver

/-- **An `unsat` of the SAT solver is certified**: it comes with a certificate
of a refutation of the formulas that checks. -/
theorem runSat_unsat (c : Config) (fs : List Node) (h : (runSat c fs).answer = .unsat) :
    ∃ cert, (runSat c fs).satCert = some (certInputs fs, cert) ∧ cert.check (certInputs fs) = true := by
  revert h
  unfold runSat
  dsimp only
  repeat' split
  all_goals first
    | (intro h; simp_all)
    | (intro h; exact ⟨_, rfl, by assumption⟩)
    | (intro h; cases h)

/-- The ground counterexample solver uses the same preprocessing as a regular
query. Include the solved definitions so the resulting model supplies values
for the original query variables. -/
def mbqiAssertions (q : Node) : List Node :=
  [(Preprocess.preprocessCert [q] {}).1]

def mbqiSubsolve (q : Node) (resourceLimit : Option Nat := none) : Result :=
  let { arith, nonlinear, bv } := Quantifiers.Mbqi.groundLogic q
  let ira := if nonlinear then "NIRA" else "LIRA"
  let logic := if bv then (if arith then "QF_BV" ++ ira else "QF_BV") else "QF_" ++ ira
  let theories := if bv then (enabledTheories logic).toOption.getD [] else [.THEORY_BOOL, .THEORY_ARITH]
  let c : Config := { theories, events := false, pureArith := !bv, pureBv := bv && !arith,
                      arith := arithOptionsOf logic, decision := decisionModeOf logic, resourceLimit }
  runSat c (mbqiAssertions q)

def checkMbqiQuery (q : Quantifiers.Mbqi.Query) : Quantifiers.Mbqi.Answer :=
  let r := mbqiSubsolve q.formula
  match r.answer with
  | .unsat => .valid
  | .sat => Id.run do
    let M := buildModel r.ee (relevantTerms r.asserted) q.vars.toList [] [q.formula]
      r.arithModel r.asserted r.bvModel
    if !M.satisfies [q.formula] then return .unknown
    let some terms := q.vars.mapM (fun v => do
      let .var x T := v | none
      Quantifiers.Mbqi.scalarNode (← M.const x T)) | return .unknown
    return .instanceAt terms
  | .unknown => .unknown

/-- The rounds of the search for a counterexample to one universal. -/
def mbqiCheckLimit : Nat := 20000

/-- Check each original assertion, using a refutation of the counterexample
query for universals that ordinary evaluation does not settle. -/
def satisfiesMbqi (M : Model) (as : List Node) : Bool :=
  let input := Preprocess.inputNode as
  M.constsOk && M.tablesOk && input.andShapeOk && input.checkedBool &&
    input.conjuncts.all fun a => M.satisfies [a] ||
    ((Quantifiers.Mbqi.query M a).any fun q => (mbqiSubsolve q.formula (some mbqiCheckLimit)).answer == .unsat)

end Telos.Solver
