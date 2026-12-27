import Telos.Core.InPlace
import Telos.Solver.Theory.EngineState
import Telos.Solver.Theory.Model
import Telos.Solver.Theory.Datatypes.LemmaProof
import Telos.Solver.Theory.Sets.LemmaProof
import Telos.Solver.Theory.Arrays.LemmaProof
import Telos.Solver.Theory.Strings.LemmaProof

/-!
# What the theories send to the engine

The theories' output channel (`OutputChannel`, `TheoryInferenceManager`) as the
engine receives it: propagations (`TheoryEngine::propagate`), the equality
engine's notes (`processNotes`), the facts of shared terms
(`TheoryEngine::assertToTheory` for `THEORY_BUILTIN`), the linear arithmetic
solver's output (`arithOutput`), and the evaluation of terms in the
equality engine's model.

cvc5's `src/theory/output_channel.h` and `src/theory/theory_inference_manager.cpp`.
-/

namespace Telos.Solver

/-- `TheoryEngine::propagate` without sharing: the literal goes to the SAT
solver, unless it is already true there; a false one puts the engine in
conflict. -/
def propagate (T : Theory) (lit : Node) : EngineM Unit := do
  emit (.propagate (← level) T lit)
  modifyInPlace fun s => { s with outputUsed := true }
  if (← get).inConflict then return
  let (atom, pol) := atomOf lit
  let sharing := (← read).sharing
  if sharing then
    -- with sharing, only a SAT literal goes to the SAT solver, once
    if let .app (.kind .EQUAL) _ := atom then
      if !(← get).registered.contains ⟨atom⟩ then return
    if (← get).propagator.contains ⟨lit⟩ then return
  match (← get).assignment.get? ⟨atom⟩ with
  | some v =>
    if v == pol then
      if sharing then record none
      return
    modifyInPlace fun s => { s with inConflict := true }
  | none => pure ()
  if sharing || !(← get).propagator.contains ⟨lit⟩ then record (some (T, (← get).asserted.size))
  modifyInPlace fun s => { s with propagated := s.propagated.push lit }
where
  record (by_ : Option (Theory × Nat)) : EngineM Unit :=
    modifyInPlace fun s => { s with propagator := s.propagator.insert ⟨lit⟩ by_,
                                    sharedLog := s.sharedLog.push (.propagator ⟨lit⟩) }

/-- The theories `ts` and `T`. -/
def addTheory (ts : Array Theory) (T : Theory) : Array Theory :=
  if ts.contains T then ts else ts.push T

/-- The key of a literal in the record of the literals given to theories
(`markPropagation`, by `theoryExpPropagation`): the theories that explain by
the central equality engine share one record; arithmetic and arrays, which
explain their own (`Theory::expUsingCentralEqualityEngine`), have their own. -/
def markKey (T : Theory) (lit : Node) : MarkKey :=
  if T == .THEORY_ARITH then ⟨lit, .arith⟩
  else if T == .THEORY_ARRAYS then ⟨lit, .arrays⟩
  else ⟨lit, .central⟩

/-- The key that records that the theory of the type of the equality `lit`
received it, for a theory that explains by the central equality engine and does
not own the equality. (An equality has one such theory.) -/
def typeMarkKey (lit : Node) : MarkKey := ⟨lit, .ofType⟩

/-- Whether a literal was given to theories already, by its key. -/
def isMarked (k : MarkKey) : EngineM Bool := return (← get).markedBuiltin.contains k

/-- Record a literal as given (`markPropagation`), in this context, with the
time. -/
def markGiven (k : MarkKey) : EngineM Unit :=
  modifyInPlace fun s =>
    let now := s.asserted.size
    { s with markedBuiltin := s.markedBuiltin.insert k now, sharedLog := s.sharedLog.push (.markedBuiltin k) }

/-- An equality literal with its sides swapped. -/
def flipEq : Node → Node
  | .app (.kind .EQUAL) #[a, b] => Node.eqNode b a
  | .app (.kind .NOT) #[.app (.kind .EQUAL) #[a, b]] => Node.notNode (Node.eqNode b a)
  | n => n

/-- A context of the quantifiers engine that sees nothing (for the term
database's operations that do not look at the equality engine). -/
def Quantifiers.emptyCtx : Quantifiers.Ctx :=
  { hasTerm := fun _ => false, rep := id, areEqual := (· == ·), areDisequal := fun _ _ => false,
    lt := Node.lt, reps := Thunk.pure #[], rewrite := id, rewriteCached := fun c t => (t, c) }

/-- Run an operation of the quantifiers' term database that does not look at
the equality engine. -/
def quantTermDb (x : Quantifiers.M Unit) : EngineM Unit :=
  modify fun s =>
    let q := s.quant
    let s := { s with quant := {} }
    -- (its state taken out, so that `x` updates it in place)
    let st := q.st
    let q := { q with st := default }
    let (_, r) := (x.run Quantifiers.emptyCtx).run { st }
    { s with quant := { q with st := r.st } }

/-- A fact was pushed to a theory's facts (`facts`, which the term database
reads): its terms are relevant (`setHasTerm`) from now on, at the current
level. Equivalent to marking all the facts at each reset (`TermDb::reset`,
cvc5 with `--ee-mode=central`; `cvc5-termdb-central-relevance.md`): at each
reset, both give the terms of the facts present, and the terms marked by the
last-call recheck that are still in context. Here a term is not marked again
after each backtrack. -/
def markRelevant (lit : Node) : EngineM Unit := do
  if (← read).quantSolver then quantTermDb (Quantifiers.setHasTerm lit)

/-- Give a BV atom its circuit link at the next SAT synchronization. -/
def queueBvAtom (atom : Node) : EngineM Unit :=
  modifyInPlace fun s =>
    let key : Key := ⟨atom⟩
    if s.bvSeen.contains key then s
    else { s with bvSeen := s.bvSeen.insert key, bvPending := s.bvPending.push atom }

/-- `TheoryEngine::assertToTheory` of a shared equality, from the shared
solver to the theory `T`: normalized, and asserted unless it already was. -/
def assertShared (T : Theory) (lit : Node) : EngineM Unit := do
  if (← get).inConflict then return
  -- cvc5 asserts the (cvc5-oriented) literal, even if it rewrites to `true`;
  -- one that rewrites to `false` is a conflict (`CONFLICT_REWRITE_LIT`)
  if (← rewriteC lit) == Node.mkFalse then
    emit (.conflict (← level) T "CONFLICT_REWRITE_LIT" Node.mkFalse)
    let why := "a conflict of a shared literal that rewrites to false, which is not certified yet"
    modifyInPlace fun s => { s with inConflict := true, theoryConflict := true, cert := .error why }
    if (← read).satMode then
      let kind := match lit with
        | .app (.kind .EQUAL) #[a, b] => some (.constants a b)
        -- (the engine has the atom with one value, the rewriter the other)
        | .app (.kind .NOT) #[a] => some (.constants a Node.mkFalse)
        | a => some (.constants a Node.mkTrue)
      -- (explained by the shared solver, as cvc5 marks it propagated by it:
      -- its receiver may have propagated the literal too)
      let (exp, _) ← runEE (Uf.EE.explainLit lit)
      modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (Uf.EE.mkAnd exp, true, kind, pure none),
                                      outputUsed := true, lemmasAdded := true }
    return
  let norm := lit
  -- A shared word equality must constrain the bit-blaster even when its
  -- equality-engine assertion was already recorded by another theory.
  if T == .THEORY_BV && (← read).satMode then queueBvAtom (atomOf norm).1
  -- (cvc5's record is keyed by the literal itself: a flipped equality is another)
  let c ← read
  let mark (key : MarkKey) : EngineM Bool := do
    if ← isMarked key then return false
    markGiven key
    return true
  let key := markKey T norm
  let mut doAssert ← mark key
  -- The mark of a theory that uses the central equality engine only records
  -- whether that engine knows the literal. If the owner of the equality is not
  -- the theory of its type (`--theoryof-mode=term`), that theory gets it too.
  if key.record == .central then
    let atom := (atomOf norm).1
    let typeT := (atom.getChildren[0]?.bind (·.typeHint)).map fun ty =>
      Theory.ofTheoryId (Preprocess.typeTheoryOf c.usortArrays ty)
    if typeT == some T && c.theoryOf atom != T then doAssert ← mark (typeMarkKey norm)
  if !doAssert then return
  modifyInPlace fun s => { s with factsAsserted := true, used := addTheory s.used T }
  emit (.assert (← level) T norm)
  markRelevant norm
  if T == .THEORY_ARITH then
    modifyInPlace fun s => { s with sharedArith := s.sharedArith.insert ⟨norm⟩,
                                    sharedLog := s.sharedLog.push (.sharedArith ⟨norm⟩),
                                    arithFacts := s.arithFacts.push norm }
  if T == .THEORY_DATATYPES then modifyInPlace fun s => { s with dtFacts := s.dtFacts.push norm }
  if T == .THEORY_SETS then modifyInPlace fun s => { s with setsFacts := s.setsFacts.push norm }
  if T == .THEORY_ARRAYS then modifyInPlace fun s => { s with arraysFacts := s.arraysFacts.push norm }
  if T == .THEORY_STRINGS then modifyInPlace fun s => { s with stringsFacts := s.stringsFacts.push norm }

/-- Process the notes of the central equality engine
(`EqEngineManagerCentral`): its propagations and conflicts are
`THEORY_BUILTIN`'s. -/
def processNotes (notes : Array Uf.EE.Note) : EngineM Unit := do
  for n in notes do
    match n with
    | .newClass t =>
      if (← read).eeEvents then emit (.eeNewClass (← level) t)
      if (← read).finiteModelFind then
        if let some (.sort s) := t.typeHint then
          if !(← get).ufCardSorts.contains s then
            modifyInPlace fun st => { st with ufCardSorts := st.ufCardSorts.push s }
      -- (`TermRegistry::eqNotifyNewClass`)
      if (← read).quantSolver then quantTermDb (Quantifiers.addTerm t)
    | .merge a b =>
      -- (with the central equality engine, the quantifiers engine is notified of
      -- new classes only, not of merges: `EqEngineManagerCentral`)
      if (← read).eeEvents then emit (.eeMerge (← level) a b)
    | .disequal a b r => if (← read).eeEvents then emit (.eeDiseq (← level) a b r)
    | .propagate lit => propagate .THEORY_BUILTIN lit
    | .constantMerge a b =>
      -- `eqNotifyConstantTermMerge`: the conflict, explained now or by `run`
      if (← read).defer then
        modifyInPlace fun s => { s with pending := some (.constants a b) }
      else
        let (exp, _) ← runEE (Uf.EE.explainLit (Node.eqNode a b))
        emit (.conflict (← level) .THEORY_BUILTIN "EQ_CONSTANT_MERGE" (Uf.EE.mkAnd exp))
        if (← read).satMode then
          modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (Uf.EE.mkAnd exp, true, some (.constants a b), pure none),
                                          outputUsed := true, lemmasAdded := true }
      modifyInPlace fun s => { s with inConflict := true, theoryConflict := true }
    | .fact T id lit exp =>
      emit (.fact (← level) T id lit exp)
      -- the terms of a fact that a theory infers are relevant too
      -- (`Valuation::notifyInternalFact`)
      markRelevant (atomOf lit).1
    | .skolem k => emit (.skolem k)
    | .lemma T id lem =>
      emit (.lemma (← level) T id lem)
      if (← read).satMode then
        let ord := (← read).order
        let fresh := (← get).ee.freshIds
        let ee := (← get).ee
        -- (made when a refutation uses the lemma)
        let proof : Uf.EE.PCM (Option EqProof) ←
          if T == .THEORY_STRINGS then do
            -- the order in which the theory rewrote the lemma's parts; else
            -- from the inference's premises, as the engine explains them
            match ee.strings.lemmaPremises.get? ⟨lem⟩ with
            | some ps =>
              -- the proofs of the premises from the engine's explanation are
              -- made now (without Logos): a thunk would keep the engine as it is
              -- now, a copy of it once it changes, for each lemma (gigabytes
              -- on strings problems); the rest, when a refutation uses it
              let pp ← withPCache (Uf.EE.lemmaPremiseProofs ee lem ps)
              pure do
                -- (from the inference's own premises first: the explained ones
                -- are more, and do not say which of them it is about)
                if let .ok pp := pp then
                  if let .ok p ← Uf.EE.lemmaOfStringsFrom lem id pp then return some p
                (Strings.LemmaProof.prove id lem { ord with fresh } : RwS _)
            | none => pure do return ← (Strings.LemmaProof.prove id lem { ord with fresh } : RwS _)
          else if T == .THEORY_SETS then pure fun c => (Sets.LemmaProof.prove id lem ord, c)
          else if T == .THEORY_ARRAYS then pure fun c => (Arrays.LemmaProof.prove id lem, c)
          else pure fun c => (Datatypes.LemmaProof.prove id lem, c)
        modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (lem, false, none, proof),
                                        outputUsed := true, lemmasAdded := true }
      else
        modifyInPlace fun s => { s with lemmaSent := true, lemmaQueue := s.lemmaQueue.push lem,
                                        lemmasAdded := true }
    | .sharedEq tag lit =>
      -- `propagateSharedEquality`: asserted to the theory of the tag, then and
      -- there (a replay skips the trace's copy)
      if tag == Theory.THEORY_DATATYPES.tag then
        assertShared .THEORY_DATATYPES lit
      else if tag == Theory.THEORY_SETS.tag && (← read).theories.contains .THEORY_SETS then
        assertShared .THEORY_SETS lit
      else if tag == Theory.THEORY_ARITH.tag && (← read).arithSolver then
        assertShared .THEORY_ARITH lit
      else if tag == Theory.THEORY_STRINGS.tag && (← read).stringsSolver then
        assertShared .THEORY_STRINGS lit
      else if tag == Theory.THEORY_ARRAYS.tag && (← read).arraysSolver then
        assertShared .THEORY_ARRAYS lit
      else if tag == Theory.THEORY_BV.tag && (← read).theories.contains .THEORY_BV then
        assertShared .THEORY_BV lit
      else if tag == Theory.THEORY_BOOL.tag then
        -- (the Boolean theory shares the Boolean terms in term positions, such
        -- as the indices of arrays of `Bool`; it does nothing with them)
        assertShared .THEORY_BOOL lit
    | .conflict T id exp =>
      emit (.conflict (← level) T id exp)
      if (← read).satMode then
        let ee := (← get).ee
        let kind := if T == .THEORY_DATATYPES then ee.dt.conflict.map Pending.dt
          else if T == .THEORY_SETS then ee.sets.conflict.map fun (id, conf, _) => Pending.sets id conf
          else if T == .THEORY_STRINGS then ee.strings.conflict.map fun (id, _, ps) => Pending.strings id ps
          else if T == .THEORY_UF then ee.distinct.conflict.map fun cf => Pending.distinct cf.a cf.b cf.distinct
          else none
        -- sets' conflict, as the theory engine explains it (`getExplanation`)
        let exp := if T == .THEORY_SETS then
            (ee.sets.conflict.map fun (_, _, a) => Uf.EE.mkAnd a).getD exp
          else exp
        modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (exp, true, kind, pure none),
                                        outputUsed := true, lemmasAdded := true }
      let why := s!"a conflict of {T.name}, which is not certified yet"
      modifyInPlace fun s => { s with inConflict := true, theoryConflict := true, cert := .error why }
      if (← read).defer && T == .THEORY_DATATYPES then
        if let some cf := (← get).ee.dt.conflict then
          modifyInPlace fun s => { s with pending := some (.dt cf) }

/-- Run an operation of the equality engine and process its notes. -/
def withEE (x : Uf.EE.EEM α) : EngineM α := do
  let (a, notes) ← runEE x
  processNotes notes
  return a

/-- The value of a term in the model of the engine's state (cvc5's
`TheoryModel`, at last call): that of its class (a Boolean's, if constant) or
of the linear solver, else its operator's on its children's. -/
partial def modelEval (ee : Uf.EE.EqualityEngine) (vals : Std.HashMap Nat MVal) (arith : Std.HashMap Key Rat)
    (t : Node) (top : Bool := false) : Option MVal :=
  let own : Option MVal := if top then none else
    match t.typeHint with
    | some .boolean => (ee.nodeIds.get? ⟨t⟩).bind fun i => match ee.nodes[Uf.EE.find ee i]! with
      | .const (.boolean b) => some (.bool b)
      | _ => none
    | T =>
      let byClass := (ee.nodeIds.get? ⟨t⟩).bind fun i => vals.get? (Uf.EE.find ee i)
      byClass <|> (arith.get? ⟨t⟩).map fun q => if T == some .integer then .int q.floor else .rat q
  match own with
  | some v => some v
  | none => match t with
    | .const (.boolean b) => some (.bool b)
    | .const (.integer i) => some (.int i)
    | .const (.rational q) => some (.rat q)
    | .const (.bitVector w v) => MVal.ofBvLiteral w v
    | .const (.string w) => some (.str w)
    | .skolem .PURIFY #[u] => modelEval ee vals arith u
    | .app (.kind k) cs => do
      let vs ← cs.mapM (modelEval ee vals arith ·)
      Model.combine k cs vs.toList
    | .app (.indexed k is) cs => do
      let vs ← cs.mapM (modelEval ee vals arith ·)
      Model.combineIdx k is.toList cs vs.toList
    | _ => none

/-- Decode the input words of the bit-blasted circuit from the SAT assignment.
A bit outside the assignment defaults to zero. -/
def bvModelOfAssignment (e : State) (assignment : Array Minisat.LBool) : Array (Node × MVal) := Id.run do
  let mut values : Std.HashMap Nat Nat := {}
  for (d, i) in e.bvCircuit.aig.decls.zipIdx do
    let .atom v := d | continue
    let some bit := e.bvCircuit.nodes[i]? | continue
    let some lit := Cnf.getLiteral? e.cnf bit | continue
    let wanted : Minisat.LBool := if lit.sign then .ff else .tt
    if assignment[lit.var]? == some wanted then
      values := values.insert v.var (values.getD v.var 0 ||| (1 <<< v.idx.val))
  return e.bvInputs.terms.zipIdx.filterMap fun (t, i) => do
    let w ← Bv.BitBlast.width? t
    let v := values.getD i 0
    if h : v < 2 ^ w then some (t, .bv w v h) else none

/-- `TheoryBV::getValue`: the value of a bit-vector term in the assignment. That
of an input of the circuit is given by its bits, where one without a value is 0;
that of an operation by the values of its children. A term that the circuit does
not have has none (it is 0 in cvc5): the model gives it an unused value later. -/
partial def bvValue (e : State) (assignment : Array Minisat.LBool) (t : Node) :
    StateM (Std.HashMap Key (Option MVal)) (Option MVal) := do
  if let some v? := (← get).get? ⟨t⟩ then return v?
  let args (cs : Array Node) := return (← cs.toList.mapM (bvValue e assignment)).mapM id
  let v? ← do
    if e.bvInputs.ids.contains ⟨t⟩ then
      let w := (Bv.BitBlast.width? t).getD 0
      let bit (i : Nat) : Bool := match Cnf.getLiteral? e.cnf (Bv.BitBlast.bit t i) with
        | some l => assignment[l.var]? == some (if l.sign then .ff else .tt)
        | none => false
      pure (some (MVal.bvOfInt w ((List.range w).foldl (fun n i => if bit i then n ||| (1 <<< i) else n) 0 : Nat)))
    else if t.getKind.theoryId != .THEORY_BV then pure none
    else match t with
      | .const (.bitVector w v) => pure (MVal.ofBvLiteral w v)
      | .app (.kind k) cs => return (← args cs).bind (Model.combineBv k cs)
      | .app (.indexed k is) cs => return (← args cs).bind (Model.combineIdx k is.toList cs)
      | _ => pure none
  modify (·.insert ⟨t⟩ v?)
  return v?

/-- The values of the model of the engine's state, made once. -/
def modelThunk (s : State) (bv : Thunk (Array (Node × MVal)) := Thunk.pure #[]) :
    Thunk (Std.HashMap Nat MVal × Std.HashMap Key Rat) :=
  Thunk.mk fun _ =>
    let arith := Arith.modelValues s.arith s.arithShared
    (classValues s.ee arith (bv := bv.get), arith.foldl (fun m (t, q) => m.insert ⟨t⟩ q) {})

/-- The proof of an `ARITH_EQUIV_ATOM` lemma `(= lit atom)`, two equalities
with the same normal form (`rewriter::normalizeEquality`, certified by
`arith_poly_norm_rel`; cvc5's `mkArithPolyNormRel`): each side's rewrite to
it, by transitivity. -/
def equivAtomProof (o : NodeOrder) (lem : Node) : Option EqProof := do
  let .app (.kind .EQUAL) #[lit, atom] := lem | none
  let side (x : Node) : Option (Node × Option EqProof) :=
    match Telos.Arith.normalizeEquality x o with
    | some r => some (r.1, some (EqProof.ofRw r))
    | none => some (x, none)
  let (n₁, p₁) ← side lit
  let (n₂, p₂) ← side atom
  -- (an equality of integers and its copy between reals, `sameCast`)
  if n₁ != n₂ then
    let m ← LemmaProof.sameCast n₁ n₂
    let q := match p₁ with | some a => EqProof.trans a m | none => m
    let q := match p₂ with | some b => EqProof.trans q (.symm b) | none => q
    let p := EqProof.eqTrue q
    return ← if EqProof.check #[] p == some (lem, Node.mkTrue) then some p else none
  let q ← match p₁, p₂ with
    | some a, some b => some (EqProof.trans a (.symm b))
    | some a, none => some a
    | none, some b => some (.symm b)
    | none, none => none
  let p := EqProof.eqTrue q
  if EqProof.check #[] p == some (lem, Node.mkTrue) then some p else none

/-- What the engine does with an output of the linear solver, but for the
literals it ensures (`flushArithDeferred`). -/
def arithOutput (o : Arith.Output) : EngineM Unit := do
  match o with
  | .lemma id lem cert =>
    emit (.lemma (← level) .THEORY_ARITH id lem)
    if (← read).satMode then
      let ao := (← read).arith.order
      let fr := (← get).ee.freshIds
      let proof : Uf.EE.PCM (Option EqProof) :=
        fun c => (if id == "ARITH_EQUIV_ATOM" then equivAtomProof { ao with fresh := fr } lem else none, c)
      let kind := match cert with
        | some p => some (.arith p)
        | none => if id == "ARITH_EQUIV_ATOM" then none else some .arithClause
      modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (lem, false, kind, proof),
                                      outputUsed := true, lemmasAdded := true }
    else
      modifyInPlace fun s => { s with lemmaSent := true, lemmaQueue := s.lemmaQueue.push lem, lemmasAdded := true }
  | .conflict id exp cert =>
    -- `TheoryEngine::conflict`: each conflict is printed and is a clause
    emit (.conflict (← level) .THEORY_ARITH id exp)
    if (← read).satMode then
      modifyInPlace fun s => { s with satLemmaQueue := s.satLemmaQueue.push (exp, true, cert.map .arith, pure none),
                                      outputUsed := true, lemmasAdded := true }
    let why := s!"a conflict of THEORY_ARITH, which is not certified yet"
    modifyInPlace fun s => { s with inConflict := true, theoryConflict := true, arithNotified := true,
                                    cert := .error why }
  | .propagate lit => do
    -- (`TheoryInferenceManager::propagateLit`: nothing after a conflict that
    -- arithmetic knows of, such as one that its last propagation led to)
    if (← get).inConflict && (← get).arithNotified then return
    propagate .THEORY_ARITH lit
    -- an equality goes to the shared terms database too, now
    -- (`assertToTheory(literal, literal, THEORY_BUILTIN, theory)`)
    let c ← read
    let (atom, pol) := atomOf lit
    if c.sharing && atom.getKind == .EQUAL && !(← get).inConflict then
      let k : MarkKey := ⟨lit, .central⟩
      if !(← isMarked k) then
        markGiven k
        modifyInPlace fun s =>
          { s with givenByArith := s.givenByArith.insert ⟨lit⟩ s.asserted.size,
                   sharedLog := s.sharedLog.push (.givenByArith ⟨lit⟩) }
        withEE (do let _ ← Uf.EE.assertEquality atom pol lit)
    modifyInPlace fun s => { s with arithNotified := s.inConflict }
  | .scopePop => emit (.pop (← level))
  | .demandRestart => do
    let c ← read
    let k ← level
    if c.satMode && k > 1 then
      if c.traceEvents then dbgTrace s!"(restart {k} THEORY_ARITH ARITH_DEMAND_RESTART)" fun _ => pure ()
      modifyInPlace fun s => { s with arithRestart := true, outputUsed := true, lemmasAdded := true }
  | .phase .. | .ensureLiteral _ => pure ()  -- (`flushArithDeferred`)

/-- The state of the linear solver with the numbers `fresh` of the nodes built
and the rewrite cache `rwc`, for a call. -/
@[noinline] def Arith.State.lend (st : Arith.State) (fresh : FreshIds) (rwc : RwCache) : Arith.State :=
  { st with opts := { st.opts with order := { st.opts.order with fresh } }, rwc }

/-- After a call: the numbers of the nodes built, the rewrite cache, the outputs,
and the state without them. -/
@[noinline] def Arith.State.takeBack (st : Arith.State) :
    FreshIds × RwCache × Array Arith.Output × Arith.State :=
  let f := st.opts.order.fresh
  let rwc := st.rwc
  let outs := st.outputs
  (f, rwc, outs, { st with opts := { st.opts with order := { st.opts.order with fresh := {} } }, rwc := {},
                           outputs := #[] })

/-- Run an operation of the linear solver, and act on its outputs in order:
its lemmas (`TheoryInferenceManager::trustedLemma`) go to the CNF stream, as
the other theories' do. From a literal it
ensures (`Valuation::ensureLiteral`, which needs the CNF stream) on, they are
left to `flushArithDeferred`, which the caller (`theoryCheck`) runs next. -/
def withArith (x : Arith.ArithM α) : EngineM α := do
  let st ← modifyGet fun s => (s.arith, { s with arith := {} })
  -- the nodes built during solving are numbered by the equality engine
  -- (`freshIds` is moved, not shared: taken out of the engine for the call,
  -- and the arithmetic state does not keep it after, so that both update it in
  -- place)
  let f ← modifyGet fun s => (s.ee.freshIds, { s with ee := { s.ee with freshIds := {} } })
  let rwc ← takeRwCache
  let (a, st) := x.run (st.lend f rwc)
  let unsupported := st.unsupported
  let (f, rwc, outs, st) := st.takeBack
  putRwCache rwc
  modifyInPlace fun s => { s with ee := { s.ee with freshIds := f }, arith := st }
  for o in outs do
    let deferring := !(← get).arithDeferred.isEmpty || match o with
      | .ensureLiteral _ => true
      | _ => false
    if deferring then modifyInPlace fun s => { s with arithDeferred := s.arithDeferred.push o }
    else arithOutput o
  if let some why := unsupported then
    modifyInPlace fun s => { s with satError := s.satError <|> some (.unsupported s!"arithmetic: {why}") }
  return a

end Telos.Solver
