import Telos.Solver.Theory.TermRegistration
import Telos.Solver.Theory.Arith.Nl.LemmaProof

/-!
# The theories' checks

Each theory's `check`, as cvc5's engine runs it (`Theory::check`, `postCheck`),
dispatched by `theoryCheck`: the theory takes its queued facts, then runs its
checks for the effort. Also the bit-blaster's and the linear solver's deferred
work, and the SAT solver's backtracking as the theories see it.
-/

namespace Telos.Solver

/-- Add the circuit links for the facts received by theory BV. A link is a
definition of its atom and survives backtracking of the fact. -/
def flushBv : EngineM Unit := do
  let atoms ← modifyGet fun s => (s.bvPending, { s with bvPending := #[] })
  for atom in atoms do
    -- (the inputs and the circuit are taken out of the state while they grow,
    -- so that they are extended in place, not copied for each atom)
    let (inputs, circuit) ← modifyGet fun s =>
      ((s.bvInputs, s.bvCircuit), { s with bvInputs := {}, bvCircuit := {} })
    let n0 := inputs.terms.size
    let g0 := circuit.nodes.size
    let inputs := Bv.BitBlast.collectAtom inputs atom
    let (link, bvCircuit) := Bv.BitBlast.extend circuit inputs atom
    let link ← modifyGet fun s =>
      match link with
      | none =>
        -- (an atom not bit-blasted leaves the circuit and the inputs as they
        -- were; the inputs stay if gates were added for them)
        let bvInputs := if bvCircuit.nodes.size == g0 then inputs.truncate n0 else inputs
        (none, { s with bvInputs, bvCircuit })
      | some link =>
        (some (s.bvAtoms.size, link),
          { s with bvInputs := inputs, bvCircuit, bvAtoms := s.bvAtoms.push atom })
    if let some (i, link) := link then
      let src ← newSatSource (.bv i)
      -- A circuit input is already a bit of a registered word. It does not
      -- start a new BV registration when it gets its Boolean literal.
      let c ← read
      let .app _ #[_, output] := link | continue
      withCnf do
        let bitHost : Cnf.Host (StateT Cnf.State EngineM) :=
          { notifySatLiteral := fun _ => pure (), isInternalBoolVar := fun _ => true }
        let _ ← Cnf.toCNF bitHost output
        Cnf.convertAndAssert (cnfHost c) link false (src := src)
      modify fun s => { s with decisionQueue := s.decisionQueue.push link, lemmasAdded := true }

/-- `TheoryPreregistrar::notifyBacktrack`: the atoms preregistered above the
current level are preregistered again, at it, the latest first. -/
def satBacktrack : EngineM Unit := do
  let lvl ← level
  let n := (← get).satLiterals.size
  for i in [0:n] do
    let (atom, l) := (← get).satLiterals[n - 1 - i]!
    if l ≤ lvl then break
    modifyInPlace fun s => { s with satLiterals := s.satLiterals.set! (n - 1 - i) (atom, lvl) }
    tePreRegister atom

/-- The outputs of the linear solver from a literal it ensures on: the
literal gets its SAT literal (the CNF stream preregisters its atoms), a phase
is preferred (`OutputChannel::preferPhase`), and the rest as usual. -/
def flushArithDeferred : EngineM Unit := do
  let outs := (← get).arithDeferred
  if outs.isEmpty then return
  modifyInPlace fun s => { s with arithDeferred := #[] }
  let c ← read
  for o in outs do
    match o with
    | .ensureLiteral n => if c.satMode then withCnf (Cnf.ensureLiteral (cnfHost c) n)
    | .phase n pol =>
      emit (.phase (← level) n pol)
      if c.satMode then withCnf (Cnf.preferPhase n pol)
    | o => arithOutput o

/-- Run an operation of the equality engine, process its notes, and register
the atoms of the lemmas sent. -/
def withEEF (x : Uf.EE.EEM α) : EngineM α := do
  let a ← withEE x
  flushLemmas
  return a

/-- `InferenceManager::process` of the theory of datatypes, at the level of the
engine: each pending lemma is sent, and its atoms preregistered, before the next. -/
def dtProcess : EngineM Unit := do
  -- (nothing is pending in most calls)
  let s ← get
  -- (`teConflict` can be left from a call before: a call updates it)
  if !s.inConflict && !s.ee.teConflict && s.ee.dt.pendingLemmas.isEmpty && s.ee.dt.pendingFacts.isEmpty then
    return
  let mut i := 0
  while ← withEEF (Datatypes.sendPendingLemma i) do i := i + 1
  withEEF Datatypes.process

/-- `reset` of the counters of the theory of datatypes. -/
def dtReset : EngineM Unit := do
  let s ← get
  if s.ee.dt.sentFacts != 0 || s.ee.dt.sentLemmas != 0 then withEEF Datatypes.reset

/-- The theory of datatypes' `postCheck`, at the level of the engine: a lemma
of `checkSplit` is sent, and its atoms preregistered (which may process the
theory's pending facts), before the checks go on, as in cvc5. -/
def dtPostCheck (full : Bool) : EngineM Unit := do
  dtProcess
  let conflict : EngineM Bool := do return (← get).inConflict || (← get).ee.teConflict
  let dt : EngineM Datatypes.State := do return (← get).ee.dt
  -- (`Valuation::needCheck`: the output channel was used, or a lemma added, in
  -- this call of `check`)
  if !full || (← conflict) || (← dt).sentLemmas > 0 || (← get).outputUsed || (← get).lemmasAdded then
    return
  repeat
    withEEF (do Datatypes.reset; Datatypes.checkCycles)
    dtProcess
    if (← conflict) || (← dt).sentLemmas > 0 then return
    if (← dt).sentFacts == 0 then
      withEEF Datatypes.reset
      let classes ← withEEF Datatypes.classes
      for n in classes do
        if ← withEEF (Datatypes.splitStep n) then break
      if (← dt).sentLemmas > 0 then withEEF (Uf.EE.modifyDt fun d => { d with pendingFacts := #[] })
      else dtProcess
    let d ← dt
    if (← conflict) || d.sentLemmas > 0 || d.sentFacts == 0 then break

/-- The relevant terms of the theory of sets (`collectAssertedTerms`, with the
shared terms): the subterms of its facts, and its shared terms. -/
def setsRelevant : EngineM (Std.HashSet Key) := do
  let s ← get
  let rec go (acc : Std.HashSet Key) (t : Node) : Std.HashSet Key :=
    if acc.contains ⟨t⟩ then acc else
    let acc := acc.insert ⟨t⟩
    match t with
    | .app _ cs => cs.attach.foldl (fun acc ⟨c, _⟩ => go acc c) acc
    | _ => acc
  termination_by sizeOf t
  decreasing_by all_goals (simp_wf; have := Array.sizeOf_lt_of_mem ‹_›; omega)
  let acc := s.setsFacts.foldl (fun acc f => go acc (atomOf f).1) {}
  return s.setsShared.foldl (fun acc t => acc.insert ⟨t⟩) acc

/-- The theory of sets' `postCheck` at full effort, at the level of the engine:
each lemma is sent, and its atoms preregistered, as it is produced. -/
def setsPostCheck : EngineM Unit := do
  let relevant ← setsRelevant
  let ops : Sets.Ops EngineM := { run := fun x => withEEF x }
  Sets.postCheck ops relevant (do return (← get).outputUsed || (← get).lemmasAdded)

/-- The relevant terms of the theory of strings (`collectAssertedTerms`, with
the shared terms): the terms of its facts and shared terms, and their subterms
under the negations, equalities and terms of the theory (`collectTerms`). -/
def stringsRelevant : EngineM (Std.HashSet Key) := do
  let s ← get
  let rec go (acc : Std.HashSet Key) (t : Node) : Std.HashSet Key :=
    if acc.contains ⟨t⟩ then acc else
    let acc := acc.insert ⟨t⟩
    match t with
    | .app _ cs =>
      let k := t.getKind
      if k == .NOT || k == .EQUAL || Telos.theoryOf t == .THEORY_STRINGS then
        cs.attach.foldl (fun acc ⟨c, _⟩ => go acc c) acc
      else acc
    | _ => acc
  termination_by sizeOf t
  decreasing_by all_goals (simp_wf; have := Array.sizeOf_lt_of_mem ‹_›; omega)
  let acc := s.stringsFacts.foldl go {}
  return s.stringsShared.foldl go acc

/-- The theory of strings' `postCheck` (at every effort; the strategy at full
effort), at the level of the engine: each lemma is sent, and its atoms
preregistered, as it is produced. -/
def stringsPostCheck (full : Bool) : EngineM Unit := do
  let c ← read
  let relevant ← if full then stringsRelevant else pure {}
  let ops : Strings.Ops EngineM := {
    run := fun x => do let a ← withEE x; flushLemmas; pure a
    hasSatValue := hasSatValue
    phase := fun n pol => do
      emit (.phase (← level) n pol)
      if c.satMode then withCnf (Cnf.preferPhase n pol) }
  Strings.postCheck ops full relevant (do return (← get).outputUsed || (← get).lemmasAdded)

/-- The theory of strings' `postCheck` at last call. -/
def stringsLastCall : EngineM Unit := do
  let c ← read
  let relevant ← stringsRelevant
  let s ← get
  let model := modelThunk s
  let holds (n : Node) : Option Bool := match modelEval s.ee model.get.1 model.get.2 n true with
    | some (.bool b) => some b
    | _ => none
  let ops : Strings.Ops EngineM := {
    run := fun x => do let a ← withEE x; flushLemmas; pure a
    hasSatValue := hasSatValue
    phase := fun n pol => do
      emit (.phase (← level) n pol)
      if c.satMode then withCnf (Cnf.preferPhase n pol) }
  Strings.lastCall ops relevant holds

/-! ## The nonlinear extension -/

/-- The classes of the equality engine (`EqClassesIterator`), each with its
terms from the representative (`EqClassIterator`). -/
def eeClasses (ee : Uf.EE.EqualityEngine) : Array (Array Node) := Id.run do
  let mut out := #[]
  for i in [0:ee.nodes.size] do
    if Uf.EE.find ee i != i || ee.isInternal[i]! then continue
    let mut cls := #[]
    let mut j := i
    for _ in [0:ee.nodes.size] do
      if !ee.isInternal[j]! then cls := cls.push ee.nodes[j]!
      j := ee.nexts[j]!
      if j == i then break
    out := out.push cls
  return out

/-- The context of the nonlinear extension. -/
def nlCtx : EngineM Arith.Nl.Ctx := do
  let s ← get
  let c ← read
  let ee := s.ee
  let rep? := fun (t : Node) => (ee.nodeIds.get? ⟨t⟩).map fun i => ee.nodes[Uf.EE.find ee i]!
  return { order := { c.arith.order with fresh := ee.freshIds }, facts := s.arithFacts, shared := s.arithShared,
           rep?, areEqual := fun a b => a == b || (match rep? a, rep? b with
             | some x, some y => x == y
             | _, _ => false),
           classes := fun _ => eeClasses ee,
           quantified := c.theories.contains .THEORY_QUANTIFIERS,
           pureInt := c.arith.pureInt,
           lemmasSent := s.arith.lemmasSent }

/-- Run an operation of the nonlinear extension. -/
def withNl (x : Arith.Nl.NlM α) : EngineM α := do
  let ctx ← nlCtx
  let st ← modifyGet fun s => (s.nl, { s with nl := {} })
  let (a, st) := (x.run ctx).run { st with fresh := ctx.order.fresh, rng := (← get).arith.rng }
  -- The next call can have more nodes: only the rewrites are kept, not the
  -- numbers of the nodes made in this one.
  let st := { st with model := { st.model with rewrites := { map := st.model.rewrites.map.bounded } } }
  modifyInPlace fun s => { s with nl := { st with fresh := {} }, ee := { s.ee with freshIds := st.fresh },
                                  arith := { s.arith with rng := st.rng } }
  return a

/-- `TheoryInferenceManager::lemma` of a lemma of the nonlinear extension:
unless it was sent before (arithmetic's cache of rewritten lemmas), the event,
and the clauses, with the lemma's certificate (`Arith.Nl.LemmaProof.prove`); whether it
was sent. -/
def nlSend (l : Arith.Nl.Lemma) : EngineM Bool := do
  let c ← read
  -- (the lemma's nodes exist before it is rewritten, as in `satLemma`: the solver
  -- keeps this rewrite)
  let o ← withEE (Uf.EE.numbered l.lem)
  let r ← rewriteAt l.lem { c.arith.order with fresh := o.fresh } c.strictUserPatterns
  if (← get).arith.lemmasSent.contains ⟨r⟩ then return false
  modify fun s => { s with arith := { s.arith with lemmasSent := s.arith.lemmasSent.insert ⟨r⟩ } }
  emit (.lemma (← level) .THEORY_ARITH l.id l.lem)
  if c.satMode then
    -- the comparison literals among the lemma's subterms (those its proof
    -- looks up): the thunk keeps these, not the whole map, which grows, so
    -- that each lemma would keep a copy of it
    let cl := (← get).nl.compareLits
    let cl : Std.HashMap Key (Kind × Node × Node) := Id.run do
      let mut out := {}
      let mut seen : Std.HashSet Key := {}
      let mut todo := #[l.lem]
      while h : todo.size > 0 do
        let t := todo[todo.size - 1]
        todo := todo.pop
        if seen.contains ⟨t⟩ then continue
        seen := seen.insert ⟨t⟩
        if let some v := cl.get? ⟨t⟩ then out := out.insert ⟨t⟩ v
        todo := todo ++ t.getChildren
      return out
    let pf : Uf.EE.PCM (Option EqProof) := fun c => (Arith.Nl.LemmaProof.prove (fun n => cl.get? ⟨n⟩) l, c)
    modify fun s => { s with satLemmaQueue := s.satLemmaQueue.push (l.lem, false, none, pf),
                             outputUsed := true, lemmasAdded := true }
  else
    modify fun s => { s with lemmaSent := true, lemmaQueue := s.lemmaQueue.push l.lem, lemmasAdded := true }
  flushLemmas
  return true

/-- `doPendingLemmas` of the nonlinear extension's buffered lemmas. -/
def nlFlushPending : EngineM Unit := do
  let ls ← modifyGet fun s => (s.nl.pending, { s with nl := { s.nl with pending := #[] } })
  for l in ls do let _ ← nlSend l

/-- `Theory::collectAssertedTerms` of arithmetic (with its shared terms): the
terms of its facts, through the operators it owns (and `not`, `=`), not below
quantifiers. -/
def arithTermSet : EngineM (Std.HashSet Key) := do
  let s ← get
  let c ← read
  let mut set : Std.HashSet Key := {}
  for root in s.arithFacts ++ s.arithShared do
    let mut work := #[root]
    while !work.isEmpty do
      let cur := work.back!
      work := work.pop
      if set.contains ⟨cur⟩ then continue
      set := set.insert ⟨cur⟩
      let k := cur.getKind
      if (k == .NOT || k == .EQUAL || c.theoryOf cur == .THEORY_ARITH) && k != .FORALL && k != .EXISTS then
        work := work ++ cur.getChildren
  return set

/-- `TheoryArith::postCheck` at full effort, after the linear solver sent
nothing: the nonlinear extension (`NonlinearExtension::checkFullEffort`). Its
`ExtTheory` lemmas go out at once; its other lemmas wait for last call. -/
def nlFullCheck : EngineM Unit := do
  modify fun s => { s with nlModel := none }
  -- `ExtTheory::doInferences`: sent at once
  withNl Arith.Nl.extDoInferences
  let sentNow ← modifyGet fun s => (s.nl.sent, { s with nl := { s.nl with sent := #[] } })
  let mut sent := #[]
  for l in sentNow do
    if ← nlSend l then sent := sent.push l
  modify fun s => { s with nl := { s.nl with sent } }
  if !(← get).nl.hasNlTerms || (← get).inConflict then
    modify fun s => { s with nl := { s.nl with sent := #[] } }
    return
  let termSet ← arithTermSet
  let c ← read
  let shared := (← get).arithShared
  let vals := (Arith.modelValues (← get).arith shared).filter fun (n, _) =>
    termSet.contains ⟨n⟩ && (c.theoryOf n == .THEORY_ARITH || shared.contains n)
  let r ← withNl (Arith.Nl.checkFullEffort vals termSet)
  modify fun s => { s with nl := { s.nl with sent := #[] }, nlModel := r.map ({ values := · }) }
  if (← get).nl.incomplete then
    let l ← level
    emit (.modelUnsound l .THEORY_ARITH "ARITH_NL")
    modify fun s => { s with modelUnsoundAt := s.modelUnsoundAt.orElse fun _ => some l }

/-- `NonlinearExtension::presolve`: the initial sign lemmas, sent at once. -/
def nlPresolve : EngineM Unit := do
  if !(← read).nlSolver then return
  withNl Arith.Nl.presolve
  nlFlushPending

def ufConversionLemma (id : String) (lem : Node) (p : EqProof) : EngineM Unit := do
  emit (.lemma (← level) .THEORY_UF id lem)
  if (← read).satMode then
    modify fun s => { s with satLemmaQueue := s.satLemmaQueue.push (lem, false, none, pure (some p)),
                             outputUsed := true, lemmasAdded := true }
  else
    modify fun s => { s with lemmaSent := true, lemmaQueue := s.lemmaQueue.push lem, lemmasAdded := true }

/-- A lemma of UF's `distinct` extension (`TheoryInferenceManager::trustedLemma`):
sent once (`d_lemmasSent`, on the user context), with its certificate: a proof
`p` of `(lem, true)`, or the refutation that `kind` makes. Whether it was sent. -/
def distinctLemma (id : String) (lem : Node) (kind : Option Pending) (p : Option EqProof) : EngineM Bool := do
  if (← get).ee.distinct.lemmas.contains ⟨lem⟩ then return false
  withEE (Uf.EE.modifyDistinct fun d => { d with lemmas := d.lemmas.insert ⟨lem⟩ })
  emit (.lemma (← level) .THEORY_UF id lem)
  if (← read).satMode then
    modify fun s => { s with satLemmaQueue := s.satLemmaQueue.push (lem, false, kind, pure p),
                             outputUsed := true, lemmasAdded := true }
  else
    modify fun s => { s with lemmaSent := true, lemmaQueue := s.lemmaQueue.push lem, lemmasAdded := true }
  return true

/-- The first pass of `uf::ConversionsSolver::check` at last effort. -/
def ufRangeCheck : EngineM Unit := do
  let st ← get
  modify fun s => { s with ufRangeHead := st.ufConversions.size }
  for i in [st.ufRangeHead:st.ufConversions.size] do
    let some (.app (.kind .BITVECTOR_UBV_TO_INT) #[b]) := st.ufConversions[i]? | continue
    match hb : b.checkedWidth with
    | none => continue
    | some w =>
      if hw : w < 4294967296 then
        let lem := StaticProc.ubvRangeOf b w
        if h : lem.checkedBool then
          let p := EqProof.symm (EqProof.ofStatic (.ubvRange b w) Node.mkTrue lem
            ⟨rfl, rfl, hb, hw, h⟩)
          ufConversionLemma "UF_ARITH_BV_CONV_RANGE" lem p
  flushLemmas

/-- `Theory::check` of one theory: for UF, its facts are asserted to the
equality engine, until the engine is in conflict. -/
def theoryCheck (T : Theory) (e : Effort) : EngineM Unit := do
  emit (.check (← level) T e)
  -- UF's check is the first of a round of checks: no lemma was sent in it yet
  if T == .THEORY_UF && (← get).ee.dt.lemmasAdded then
    withEEF (Uf.EE.modifyDt fun d => { d with lemmasAdded := false })
  if T == .THEORY_DATATYPES && (← read).dtSolver then
    dtProcess
    dtReset
    repeat
      let s ← get
      if s.inConflict || s.dtHead ≥ s.dtFacts.size then break
      let fact := s.dtFacts[s.dtHead]!
      modifyInPlace fun s => { s with dtHead := s.dtHead + 1 }
      withEEF (Datatypes.assertFact fact)
      dtProcess
    dtPostCheck (e == .full)
  if T == .THEORY_STRINGS && (← read).stringsSolver then
    repeat
      let s ← get
      if s.inConflict || s.stringsHead ≥ s.stringsFacts.size then break
      let fact := s.stringsFacts[s.stringsHead]!
      modifyInPlace fun s => { s with stringsHead := s.stringsHead + 1 }
      withEEF (Strings.assertFact fact)
    if !(← get).inConflict then stringsPostCheck (e == .full)
  if T == .THEORY_ARRAYS && (← read).arraysSolver then
    repeat
      let s ← get
      if s.inConflict || s.arraysHead ≥ s.arraysFacts.size then break
      let fact := s.arraysFacts[s.arraysHead]!
      modifyInPlace fun s => { s with arraysHead := s.arraysHead + 1 }
      withEEF (Arrays.assertFact fact)
    if e == .full && !(← get).inConflict then
      let ops : Arrays.Ops EngineM := { run := fun x => withEEF x }
      Arrays.postCheck ops
  if T == .THEORY_SETS && (← read).setsSolver then
    repeat
      let s ← get
      if s.inConflict || s.setsHead ≥ s.setsFacts.size then break
      let fact := s.setsFacts[s.setsHead]!
      modifyInPlace fun s => { s with setsHead := s.setsHead + 1 }
      withEEF (Sets.assertFact fact)
    if e == .full && !(← get).inConflict then setsPostCheck
  if T == .THEORY_ARITH && (← read).arithSolver then
    -- `Theory::check`: `preCheck`, the facts (`preNotifyFact`), `postCheck`
    modifyInPlace fun s =>
      let newFacts := s.arithHead < s.arithFacts.size
      { s with arithNotified := false, arith := s.arith.preCheck newFacts }
    let sharing := (← read).sharing
    repeat
      let s ← get
      -- (a conflict of the linear solver ends the loop: `raiseConflict` notifies
      -- the theory's state, so that a check reports one conflict of a fact)
      if s.inConflict || s.arith.anyConflict || s.arithHead ≥ s.arithFacts.size then break
      -- (all the facts in one call, unless there is something to do after one)
      let facts := s.arithFacts.extract s.arithHead s.arithFacts.size
      let n ← withArith (Arith.assertFactsFrom facts 0 (eqStops := !sharing))
      modifyInPlace fun s => { s with arithHead := s.arithHead + n }
      -- a lemma (a disequality's split) goes to the CNF stream at once, which
      -- preregisters its atoms before the facts and the check go on
      flushLemmas
      -- an equality goes to the central equality engine as well
      -- (`EqualitySolver::preNotifyFact`). With theory combination it is there
      -- already (`assertFact`). A conflict there ends the loop, and `postCheck`
      -- still runs, as in cvc5
      if !sharing && n > 0 then
        let fact := facts[n - 1]!
        let (atom, pol) := atomOf fact
        if atom.getKind == .EQUAL then withEE (do let _ ← Uf.EE.assertEquality atom pol fact)
    -- (`TheoryArith::postCheck` at full effort: the buffered lemmas of the
    -- last full check are dropped)
    if e == .full then modify fun st => { st with nl := { st.nl with pending := #[], waiting := #[] } }
    let sentLin ← withArith (Arith.postCheck (e == .full))
    flushArithDeferred
    -- its lemmas go to the CNF stream before the next theory's check
    flushLemmas
    if (← get).arithRestart then
      -- As in cvc5, the fresh unit is installed with the branch lemmas.
      -- Its root assignment also affects MiniSat's heap and simplification.
      modify fun s => { s with cnf := s.cnf.demandRestart, arithRestart := false }
    if e == .full && (← read).nlSolver && !sentLin && !(← get).inConflict then nlFullCheck
  if T == .THEORY_QUANTIFIERS && (← read).quantSolver then
    repeat
      let s ← get
      if s.inConflict || s.quantHead ≥ s.quantFacts.size then break
      let fact := s.quantFacts[s.quantHead]!
      modifyInPlace fun s => { s with quantHead := s.quantHead + 1 }
      let (atom, pol) := atomOf fact
      quantRun (Quantifiers.assertQuantifier atom pol) flushLemmas (includeReps := false)
      flushLemmas
    -- (at the standard effort, no module of the quantifiers engine needs a
    -- check, and `Quantifiers.check` does nothing: not run, since `quantRun` builds
    -- the context from the whole equality engine)
    if !(← get).inConflict && e != .standard then
      let st ← get
      quantRun (Quantifiers.check e (st.outputUsed || st.lemmasAdded) #[]) flushLemmas
      flushLemmas
  if T == .THEORY_UF then
    repeat
      let s ← get
      if s.inConflict || s.ufHead ≥ s.ufFacts.size then break
      -- (all the facts in one call, unless there is something to do after one)
      let facts := s.ufFacts.extract s.ufHead s.ufFacts.size
      let n ← withEEF (Uf.assertFactsFrom facts 0)
      modifyInPlace fun s => { s with ufHead := s.ufHead + n }
      -- `notifyFact`: a `distinct` goes to the extension
      if (← get).inConflict then break
      let fact := facts[n - 1]!
      let (atom, pol) := atomOf fact
      if let .app (.kind .DISTINCT) _ := atom then withEEF (Uf.Distinct.assertDistinct atom pol fact)
    if e == .lastCall && !(← get).inConflict then ufRangeCheck
    -- `postCheck`: the extension's pending conflict (its last-call part is
    -- `distinctLastCall`, which needs the model)
    if !(← get).inConflict && (← get).ee.distinct.pending.isSome then withEEF Uf.Distinct.checkPending

/-! ## Theory combination (`CombinationCareGraph`) -/

end Telos.Solver
