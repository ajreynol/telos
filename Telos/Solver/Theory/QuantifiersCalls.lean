import Telos.Solver.Theory.Model
import Telos.Solver.Theory.TheoryPreprocessor
import Telos.Solver.Theory.Quantifiers.LemmaProof

/-!
# Calling the quantifiers engine

The engine's side of cvc5's `QuantifiersEngine` (`src/theory/quantifiers_engine.cpp`):
the view of the equality engine and the SAT assignment that the quantifiers
engine reads (`quantCtx`), running it and taking its lemmas (`quantRun`), and
the skolems a literal activates (`activateSkolems`).
-/

namespace Telos.Solver

/-- What the quantifiers engine sees of the rest: the equality engine (its
terms, representatives, (dis)equalities and classes, in its order), cvc5's
node order, the facts asserted to the theories, and the rewriter. -/
def quantCtx (assignment : Array Minisat.LBool := #[]) (includeReps : Bool := true) : EngineM Quantifiers.Ctx := do
  let s ← get
  let c ← read
  let ee := s.ee
  let rep (t : Node) : Node := match ee.nodeIds.get? ⟨t⟩ with
    | some i => ee.nodes[Uf.EE.find ee i]!
    | none => t
  let areEqual (a b : Node) : Bool := a == b || match ee.nodeIds.get? ⟨a⟩, ee.nodeIds.get? ⟨b⟩ with
    | some i, some j => Uf.EE.find ee i == Uf.EE.find ee j
    | _, _ => false
  let areDisequal (a b : Node) : Bool := ee.knownDisequal a b
  -- (computed now: a thunk would keep the equality engine `ee` shared, so that
  -- updating it after this copies its arrays)
  let reps : Thunk (Array Node) := Thunk.pure <| Id.run do
    if !includeReps then return #[]
    let mut reps : Array Node := #[]
    for i in [0:ee.nodes.size] do
      if !ee.isInternal[i]! && Uf.EE.find ee i == i then reps := reps.push ee.nodes[i]!
    return reps
  let ord := { c.order with fresh := ee.freshIds }
  let members (r : Node) : Array Node := Id.run do
    let some i := ee.nodeIds.get? ⟨r⟩ | return #[r]
    let mut out := #[]
    let mut j := i
    for _ in [0:ee.nodes.size] do
      if !ee.isInternal[j]! then out := out.push ee.nodes[j]!
      j := ee.nexts[j]!
      if j == i then break
    return out
  let bv := Thunk.mk fun _ => if assignment.isEmpty then #[] else bvModelOfAssignment s assignment
  let model := modelThunk s bv
  let value (t : Node) : Option MVal := modelEval ee model.get.1 model.get.2 t
  let finiteModel := if c.finiteModelFind && c.satMode then some <| Thunk.mk fun _ =>
    let vals := classValues ee #[] true
    let inputs := s.asserted.toList
    let model := buildFiniteModel ee vals (freeConsts inputs) [] inputs s.asserted
    let elements := (List.range ee.nodes.size).filterMap fun i =>
      if ee.isInternal[i]! || Uf.EE.find ee i != i then none else
        (vals.get? i).map fun v => (ee.nodes[i]!, v)
    (model, elements.toArray)
    else none
  let candidate := if c.satMode && (c.fmfBound || c.mbqi.isSome) then some <| Thunk.mk fun _ =>
    let inputs := s.asserted.toList
    buildModel ee (relevantTerms s.asserted) (freeConsts inputs) [] inputs
      (Arith.modelValues s.arith s.arithShared) s.asserted bv.get
    else none
  let mbqi := c.mbqi.bind fun solve => candidate.map fun candidate =>
    fun q => match Quantifiers.Mbqi.query candidate.get q with
      | some query => solve query
      | none => Quantifiers.Mbqi.Answer.unknown
  let cegqi := c.satMode && c.cegqi.getD (c.mbqi.isNone &&
    (c.theories.contains .THEORY_ARITH || c.theories.contains .THEORY_DATATYPES ||
     c.theories.contains .THEORY_BV))
  let instLastCallOnly := c.pureArith || (cegqi && c.pureBv)
  return { modelInt := fun t => match value t with
             | some (.int i) => some i
             | _ => none
           modelBool := fun t => match value t with
             | some (.bool b) => some b
             | _ => none
           finiteModel
           boundedModel := if c.fmfBound then candidate else none
           mbqi
           modelConst := fun t => do constOfValue (← t.typeHint) (← value t)
           factsOf := fun
             | .THEORY_ARITH => s.arithFacts
             | .THEORY_UF => s.ufFacts
             | .THEORY_DATATYPES => s.dtFacts
             | .THEORY_SETS => s.setsFacts
             | _ => #[]
           preprocess := fun fresh n =>
             if !needsPreprocess n then #[n] else
             let run : EngineM (Array Node) := do
               modify fun s => { s with ee := { s.ee with freshIds := fresh } }
               let (f, sk, _) ← lemmaPreprocess n
               let fs := #[f] ++ sk.map (·.1)
               -- (rewritten here, where the new nodes have their numbers)
               let order ← engineOrder
               return fs ++ (← fs.mapM (rewriteAt · order c.strictUserPatterns))
             ((run.run c).run s).1
           cegqi, pureBv := c.pureBv, instLastCallOnly
           cbqi := c.cbqi.getD (!instLastCallOnly)
           strictUserPatterns := c.strictUserPatterns
           enumInst := c.enumInst, enumInstSum := c.enumInstSum
           quantDsplit := if c.theories.contains .THEORY_DATATYPES then c.quantDsplit else .disabled
           hasTerm := fun t => ee.nodeIds.contains ⟨t⟩, rep, areEqual, areDisequal, members,
           order := c.order, orderNow := ord,
           lt := fun a b => match ord.id? a, ord.id? b with
             | some i, some j => i < j
             | _, _ => Uf.EE.ageLt ee.nodeIds a b c.declOrder c.order,
           reps,
           rewrite := fun t => Telos.rewrite t ord c.strictUserPatterns,
           rewriteCached := fun cache t =>
             let (r, cache) := rewriteCertCached cache t ord c.strictUserPatterns
             (r.1, cache) }

/-- Run an operation of the quantifiers engine, and act on its outputs: its
skolems, and its lemmas, as a theory's (`TheoryEngine::lemma`); a model that
is unsound (`setModelUnsound`), and a check asked for (`markUsed`). -/
def quantRun (x : Quantifiers.EM α) (flush : EngineM Unit := pure ()) (assignment : Array Minisat.LBool := #[])
    (includeReps : Bool := true) :
    EngineM α := do
  -- (the engine's part first: the context captures the state, which must not
  -- share it)
  let q ← modifyGet fun s => (s.quant, { s with quant := {} })
  let rwc ← takeRwCache
  let ctx ← quantCtx assignment includeReps
  let q := { q with fresh := (← get).ee.freshIds, st := { q.st with rwc },
                    em := { q.em with rng := (← get).arith.rng } }
  let ((a, q), out) := ((x.run q).run {}).run ctx
  putRwCache q.st.rwc
  let q := { q with st := { q.st with rwc := {} } }
  modifyInPlace fun s => { s with quant := { q with fresh := {} }, ee := { s.ee with freshIds := q.fresh },
                                  arith := { s.arith with rng := q.em.rng } }
  processNotes (out.skolems.map Uf.EE.Note.skolem)
  -- the triggers made (`-o trigger`), printed when made, before the lemmas
  -- pending (`doPending`)
  if (← read).triggerEvents then
    for (_, t) in out.triggers do
      match t with
      | .trigger q ns tag u => emit (.trigger q ns tag u)
      | .noTrigger q => emit (.noTrigger q)
  -- each lemma, then its atoms preregistered (`TheoryEngine::lemma`)
  for l in out.lemmas do
    emit (.lemma (← level) .THEORY_QUANTIFIERS l.id l.lem)
    if (← read).satMode then
      -- The proof's split starts with reordered binders. The equality sent
      -- to SAT starts with the registered quantifier.
      let splitOf := l.dsplit.bind fun _ => l.lem.getChildren[0]?
      modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (l.lem, false,
                                      some (.quant splitOf l.ceGuard), fun c => (Quantifiers.LemmaProof.prove l, c)),
                                      outputUsed := true, lemmasAdded := true }
    else
      modifyInPlace fun s => { s with lemmaSent := true, lemmaQueue := s.lemmaQueue.push l.lem, lemmasAdded := true }
    flush
  if out.modelUnsound then
    let l ← level
    emit (.modelUnsound l .THEORY_QUANTIFIERS "QUANTIFIERS")
    modifyInPlace fun s => { s with modelUnsoundAt := s.modelUnsoundAt.orElse fun _ => some l }
  if out.markUsed then modifyInPlace fun s => { s with outputUsed := true }
  return a

/-- `SkolemDefManager::notifyAsserted`: the definitions of the skolems of an
asserted literal that were not active, now active. -/
def activateSkolems (lit : Node) : EngineM (Array Node) := do
  let s ← get
  if s.skDefs.isEmpty || s.skActive.size == s.skDefs.size then return #[]
  let mut out := #[]
  let mut visit := #[lit]
  let mut seen : Std.HashSet Key := {}
  while !visit.isEmpty do
    let cur := visit.back!
    visit := visit.pop
    if seen.contains ⟨cur⟩ then continue
    seen := seen.insert ⟨cur⟩
    if let some d := s.skDefs.get? ⟨cur⟩ then
      if !(← get).skActiveSet.contains ⟨d⟩ && !out.contains d then out := out.push d
      continue
    match cur with
    | .app _ cs => visit := visit ++ cs
    | _ => pure ()
  modify fun s => { s with skActive := s.skActive ++ out, skActiveSet := out.foldl (·.insert ⟨·⟩) s.skActiveSet }
  return out

end Telos.Solver
