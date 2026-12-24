import Telos.Core.InPlace
import Telos.Solver.Theory.CombinationEngine

/-!
# The theory engine, on conjunctions of literals

A port of cvc5's `TheoryEngine` (`src/theory/theory_engine.cpp`) for inputs with
no SAT structure: the preprocessed assertions are literals, which are asserted
one at a time, as cvc5's SAT solver does with unit clauses. A small stand-in
for the SAT solver keeps the values of the literals and the literals the
theories propagate.

What cvc5 does on such inputs, observed with `-o theory-events`
(`docs/theory-engine-plan.md`, "Stage 1"):

1. it preregisters `true` and `false` at level 0, then each atom at level 1, in
   assertion order (`TheoryEngine::preRegister`), each subterm with the
   theories that own it (`PreRegisterVisitor`);
2. if two literals contradict each other, the SAT solver answers `unsat`
   before asserting anything;
3. otherwise it asserts each literal, in order, to the theory of its atom;
4. it runs the theory engine's `check` at standard effort: each enabled theory's
   `check`, in cvc5's order, until no new facts are asserted. The theories'
   propagations go to the SAT solver. A propagated literal that is false
   is a conflict, explained by the theory (`explain`); one not yet assigned is
   assigned and asserted, and the checks run again;
5. then at full effort, likewise.

The only theory solver is UF (`Telos/Solver/Theory/Uf/TheoryUf.lean`) with the central
equality engine (`Telos/Solver/Theory/Uf/EqualityEngine.lean`), and only in logics where
it is the only theory, so that theory combination (sharing) is not needed.
Elsewhere the theories' checks do nothing, and the answer is `unknown` as soon
as a theory gets a literal.

The answers are not certified yet (milestone 3 of the plan): the events are
for comparison with cvc5.

The engine is a chain of modules, each importing the one before it, split
along cvc5's classes (`docs/cvc5-map.md`): `Config` (the logic's theories and
options), `EngineState` (`State`, `EngineM`), `OutputChannel`,
`SharedTermsDatabase`, `AssertFact`, `TheoryPreprocessor`, `QuantifiersCalls`,
`Backtrack`, `EngineExplain`, `TermRegistration` (preregistration and lemmas),
`TheoryChecks`, `CombinationEngine`, and this module: the check loop
(`TheoryEngine::check`), solving and replay.
-/

namespace Telos.Solver

/-- The arithmetic solver's values (`collectModelValues`) of the terms of its
facts and of its shared terms (a variable of an atom that is not asserted to it
may belong to another theory's facts only), with the nonlinear extension's
repaired values, the monomials dropped. -/
def arithModelOf (c : Config) (e : State) : Array (Node × Rat) :=
  let termSet := ((arithTermSet.run c).run e).1
  let lin := (Arith.modelValues e.arith e.arithShared).filter fun (n, _) => termSet.contains ⟨n⟩
  match e.nlModel with
  | none => lin
  | some { values := nl, .. } =>
    let lin := (lin.filter fun (n, _) => !Arith.Nl.isNlMult n).map fun (n, q) =>
      ((nl.find? (·.1 == n)).map (·)).getD (n, q)
    -- (a value the extension made up, for a term with none, stands only if the
    -- term is one of the set, and its
    -- class has no other)
    let rep? := fun (n : Node) => (e.ee.nodeIds.get? ⟨n⟩).map (Uf.EE.find e.ee)
    let reps : Std.HashSet Nat := lin.foldl (fun s (n, _) => match rep? n with
      | some r => s.insert r
      | none => s) {}
    lin ++ nl.filter fun (n, _) => termSet.contains ⟨n⟩ && !lin.any (·.1 == n) && !((rep? n).map reps.contains).getD false

/-- The second pass of `uf::ConversionsSolver::check`. A symbolic equality
engine representative differs from the concrete model value. Only conversions
with a constant representative need the candidate model to compare values. -/
def ufReductionCheck (assignment : Array Minisat.LBool) : EngineM Unit := do
  let s ← get
  let c ← read
  let pending := s.ufConversions.filter fun t => !s.ufReduced.contains ⟨t⟩
  let values := if pending.any (fun t => (eeRep s.ee t).isConst) then
      classValues s.ee (arithModelOf c s) c.finiteModelFind (bvModelOfAssignment s assignment)
    else {}
  for t in pending do
    if (← get).inConflict then break
    let rep := eeRep s.ee t
    if rep.isConst then
      let argValue := t.getChildren[0]?.bind fun a =>
        (s.ee.nodeIds.get? ⟨a⟩).bind fun i => values.get? (Uf.EE.find s.ee i)
      let agrees := match t, rep, argValue with
        | .app (.kind .BITVECTOR_UBV_TO_INT) _, .const (.integer p), some (.bv _ a _) => p == (a : Int)
        | .app (.indexed .INT_TO_BITVECTOR _) _, .const (.bitVector w p), some (.int a) =>
          p == a % (2 ^ w.toNat)
        | _, _, _ => false
      if agrees then continue
    let some r := UfRewriter.expandConversion t | continue
    modify fun s => { s with ufReduced := s.ufReduced.insert ⟨t⟩ }
    ufConversionLemma "UF_ARITH_BV_CONV_REDUCTION" (Node.eqNode t r.1) (EqProof.eqTrue (EqProof.ofRw r))
  flushLemmas

/-- A model value as a hash key: equal by Logos's comparison (`MVal.veq`); the
hash distinguishes only scalars, so that values equal by `veq` hash alike. -/
structure ValKey where
  v : MVal

instance : BEq ValKey := ⟨fun a b => a.v.veq b.v⟩
instance : Hashable ValKey := ⟨fun k => match k.v with
  | .bool b => hash b
  | .int i => hash i
  | .rat q => mixHash (hash q.num) (hash q.den)
  | .bv w x _ => mixHash (hash w) (hash x)
  | .str w => hash w
  | .uval s i => mixHash (hash s) (hash i)
  | _ => 0⟩

/-- `DistinctExtension::check` at `EFFORT_LAST_CALL`: each negated `distinct`
not yet reduced whose members are in distinct classes is reduced
(`UF_NOT_DISTINCT_ELIM`), and none is looked at again in this context; if no
lemma was sent, each pair of members of an asserted `distinct` with one value
in the model gives a lemma (`UF_DISTINCT_DEQ_MODEL`). -/
def distinctLastCall (assignment : Array Minisat.LBool) : EngineM Unit := do
  let d := (← get).ee.distinct
  let mut added := false
  for i in [d.negIndex:d.neg.size] do
    let some (.app (.kind .NOT) #[atom@(.app (.kind .DISTINCT) cs)]) := d.neg[i]? | continue
    if Uf.Distinct.membersEqual (← get).ee cs then continue
    let lem := Node.mkNode .IMPLIES #[blastDistinct cs, atom]
    if ← distinctLemma "UF_NOT_DISTINCT_ELIM" lem none (Uf.EE.notDistinctElimProof lem) then
      added := true
  let n := d.neg.size
  withEE (Uf.EE.modifyDistinct fun d => { d with negIndex := n })
  if !added && !d.pos.isEmpty then
    let s ← get
    let c ← read
    let arith := arithModelOf c s
    let vals := classValues s.ee arith c.finiteModelFind (bvModelOfAssignment s assignment)
    let arithVals : Std.HashMap Key Rat := arith.foldl (fun m (t, q) => m.insert ⟨t⟩ q) {}
    for D in d.pos do
      let .app (.kind .DISTINCT) cs := D | continue
      let mut seen : Std.HashMap ValKey Node := {}
      for x in cs do
        -- (a member with no value gets one of its own in the model)
        let some v := modelEval s.ee vals arithVals x | continue
        match seen.get? ⟨v⟩ with
        | some y =>
          let lem := Node.notNode (Node.mkNode .AND #[Node.eqNode y x, D])
          let _ ← distinctLemma "UF_DISTINCT_DEQ_MODEL" lem (some (.distinctModel y x D)) none
        | none => seen := seen.insert ⟨v⟩ x
  flushLemmas

/-- `TheoryEngine::check`: rounds of checks of every enabled theory, while new
facts are asserted and there is no conflict. At full effort the first round
always runs. -/
def check (e : Effort) (assignment : Array Minisat.LBool := #[]) : EngineM Unit := do
  modify fun s => { s with outputUsed := false, lemmasAdded := false }
  if e == .full then modify fun s => { s with factsAsserted := true }
  repeat
    let s ← get
    if !s.factsAsserted || s.inConflict || s.lemmasAdded then break
    if !(← spendResource) then return
    modify fun s => { s with factsAsserted := false }
    for T in (← read).theories do
      if T.hasCheck then
        theoryCheck T e
        if (← get).inConflict then break
    -- `TheoryEngine::propagate`: arithmetic's (the others propagate as they go)
    if !(← get).inConflict && (← read).arithSolver then withArith Arith.propagate
    -- at full effort, theory combination, if every fact was processed and no
    -- lemma was sent
    let st ← get
    if e == .full && (← read).sharing && !st.factsAsserted && !(st.outputUsed || st.lemmasAdded) &&
        !st.inConflict then
      combineTheories
  -- last call, if the full check left nothing to do: arithmetic's
  -- `needsCheckLastEffort` sends the nonlinear extension's buffered lemmas,
  -- then the quantifiers engine (`QuantifiersEngine::check`)
  let st ← get
  if e == .full && !st.inConflict && !(st.outputUsed || st.lemmasAdded) then ufCardCheck
  let st ← get
  -- UF's `needsCheckLastEffort`: the conversions, or the `distinct` extension
  let ufConv := st.ufReduced.size < st.ufConversions.size
  let ufDistinct := st.ee.distinct.needsLastCall
  -- the model is built for the first theory that needs it at last call
  -- (`ModelManager::buildModel`, once per round), and fails while the
  -- nonlinear extension has buffered lemmas (`TheoryArith::collectModelInfo`):
  -- then the theories that need it are not checked
  let mut modelFailed := false
  if e == .full && !st.inConflict && !(st.outputUsed || st.lemmasAdded) && (ufConv || ufDistinct) then
    if !st.nl.pending.isEmpty then
      modelFailed := true
    else
      theoryCheck .THEORY_UF .lastCall
      let st ← get
      if ufConv && !st.inConflict && !(st.outputUsed || st.lemmasAdded) &&
          st.ufReduced.size < st.ufConversions.size then
        ufReductionCheck assignment
      if ufDistinct && !(← get).inConflict then distinctLastCall assignment
  let st ← get
  let lastCall := e == .full && !st.inConflict && !(st.outputUsed || st.lemmasAdded)
  -- arithmetic's `needsCheckLastEffort` sends the buffered lemmas
  if lastCall && (← read).nlSolver then nlFlushPending
  if lastCall && !modelFailed && (← read).stringsSolver && (← get).ee.strings.hasExtf &&
      !(← get).inConflict then
    emit (.check (← level) .THEORY_STRINGS .lastCall)
    stringsLastCall
  -- (also after a lemma of the theories' last call, such as the buffered ones)
  let st ← get
  if lastCall && (← read).quantSolver && !st.inConflict then
    let ee := st.ee
    let mut all : Array Node := #[]
    for i in [0:ee.nodes.size] do
      if !ee.isInternal[i]! then all := all.push ee.nodes[i]!
    let all' := all
    let needCheck := st.outputUsed || st.lemmasAdded
    quantRun (Quantifiers.check .lastCall needCheck all' modelFailed) flushLemmas assignment
    flushLemmas

/-- The explanation of a propagated literal (`TheoryEngine::getExplanation`,
with the central equality engine), as its assumptions: the equality engine
explains it, and then, in turn, each assumption that the SAT solver did not
assert (the explanation of an internal fact), until all are; conjunctions are
split, and `true` dropped. -/
def explain (lit : Node) : EngineM (Array Node) := do
  explainAll #[lit] false

/-- What the SAT solver does with the propagated literals. -/
inductive SatResult where
  | conflict
  | newFacts
  | quiet

/-- The SAT solver takes the propagated literals: a false one is a conflict,
which it asks the theory to explain; unassigned ones are assigned and
asserted. -/
def satPropagate : EngineM SatResult := do
  let lits ← modifyGet fun s => (s.propagated, { s with propagated := #[] })
  let mut progress := false
  for lit in lits do
    let (atom, pol) := atomOf lit
    match (← get).assignment.get? ⟨atom⟩ with
    | some v =>
      if v != pol then
        -- the explanation, and the event, are left to `run`
        modifyInPlace fun s => { s with pending := some (.prop lit) }
        return .conflict
    | none =>
      assign lit
      progress := true
  return if progress then .newFacts else .quiet

/-- Solve the conjunction of the literals `lits`, as cvc5's SAT solver does
with unit clauses. -/
def solve (lits : List Node) : EngineM Answer := do
  emit (.prereg 0 Node.mkTrue)
  emit (.prereg 0 Node.mkFalse)
  modify fun s => { s with registered := (s.registered.insert ⟨Node.mkTrue⟩).insert ⟨Node.mkFalse⟩ }
  let ctx ← eeCtx
  let c ← read
  modify fun s => { s with ee := { Uf.EE.init ctx with dt := { enabled := c.dtSolver }, sets := { enabled := c.setsSolver }, strings := { enabled := c.stringsSolver }, arrays := { enabled := c.arraysSolver, eagerIndex := c.arraysEagerIndex, optLinear := c.arraysOptLinear } } }
  if lits.contains Node.mkFalse then
    modify fun s => { s with cert := .ok (#[Node.mkFalse], .symm (.assume 0)) }
    return .unsat
  pushLevel
  for l in lits do preRegister (atomOf l).1
  -- the unit clauses: two that contradict each other are a conflict
  let mut units : Std.HashMap Key Bool := {}
  for l in lits do
    let (atom, pol) := atomOf l
    match units.get? ⟨atom⟩ with
    | some v =>
      if v != pol then
        -- the atom, asserted with both polarities
        let p : EqProof := match atom with
          | .app (.kind .EQUAL) #[_, _] => .trans (.symm (.eqTrue (.assume 0))) (.assume 1)
          | _ => .trans (.symm (.assume 0)) (.assume 1)
        modify fun s => { s with cert := .ok (#[atom, Node.notNode atom], p) }
        return .unsat
    | none => units := units.insert ⟨atom⟩ pol
  let mut seen : Std.HashSet Key := {}
  for l in lits do
    let (atom, _) := atomOf l
    if !seen.contains ⟨atom⟩ then
      seen := seen.insert ⟨atom⟩
      assign l
  let mut effort := Effort.standard
  repeat
    check effort
    if (← get).resourceOut then return .unknown
    if (← get).theoryConflict then return .unsat
    match ← satPropagate with
    | .conflict => return .unsat
    | .newFacts => effort := .standard
    | .quiet => if effort == .full then break else effort := .full
  let s ← get
  -- a lemma needs the SAT solver, which `solve` does not have
  if s.lemmaSent then return .unknown
  if s.used.isEmpty || ((← read).ufSolver &&
      s.used.all ([.THEORY_UF, .THEORY_DATATYPES].contains ·)) then
    return .sat
  return .unknown

/-! ## Replay -/

/-- An input event of a cvc5 trace (`-o theory-events`): what the SAT solver
and the theory engine ask of the theories. -/
inductive Input where
  | prereg (level : Nat) (atom : Node)
  | assert (level : Nat) (T : Theory) (lit : Node)
  | check (level : Nat) (T : Theory) (e : Effort)
  | pop (level : Nat)
  /-- The SAT solver asks for the explanation of a propagated literal. -/
  | explain (level : Nat) (lit : Node)

/-- In a replay, the end of a call of `TheoryEngine::check`: the SAT solver
takes the literals propagated, and asserts those it had not assigned, unless
it is in conflict. With sharing this has effects even for those the theories
have already (shared equalities), whose assertion prints nothing. -/
def endCheckCall (flush : Bool) : EngineM Unit := do
  if !(← get).inCheckCall then return
  modify fun s => { s with inCheckCall := false }
  let lits ← modifyGet fun s => (s.propagated, { s with propagated := #[] })
  if !flush || (← get).inConflict then return
  modify fun s => { s with pendingProps := s.pendingProps ++ lits }

/-- The SAT solver asserts the first `upto` pending propagated literals (or
all): those the trace does not show (the theories have them already) are
asserted before the next one it shows. -/
def assertPending (upto : Option Nat := none) : EngineM Unit := do
  let ps ← modifyGet fun s => (s.pendingProps, { s with pendingProps := #[] })
  let n := upto.getD ps.size
  for lit in ps.extract 0 n do
    if !(← get).assignment.contains ⟨(atomOf lit).1⟩ then assign lit
  modify fun s => { s with pendingProps := ps.extract n ps.size ++ s.pendingProps }

/-- Replay one input. -/
def replayInput : Input → EngineM Unit
  | .prereg k atom => do
    if k == 0 then
      -- `true` and `false`, at the solver's initialization
      emit (.prereg 0 atom)
    else
      raiseTo k
      -- telos may have registered it already, as the atom of a lemma
      if !(← get).registered.contains ⟨atom⟩ then
        emit (.prereg k atom)
        modify fun s => { s with registered := s.registered.insert ⟨atom⟩, registerLog := s.registerLog.push ⟨atom⟩ }
        addRoot atom
        preRegisterAtom atom
  | .assert k T lit => do
    endCheckCall true
    -- the SAT solver asserts its propagated literals in order, each followed by
    -- its Boolean propagation (the trace's other asserts)
    if let some i := (← get).pendingProps.findIdx? (· == lit) then assertPending (some (i + 1))
    raiseTo k
    -- a literal of the SAT solver, or a shared equality from the shared solver,
    -- to the theory that asked for it
    let marked := (← get).markedBuiltin
    if marked.contains ⟨lit⟩ || marked.contains ⟨flipEq lit⟩ then
      -- telos gave it to the theory already (a shared equality); the SAT
      -- solver may still assign it
      if (← get).registered.contains ⟨(atomOf lit).1⟩ && T == (← read).theoryOf (atomOf lit).1 then
        let (atom, pol) := atomOf lit
        if !(← get).assignment.contains ⟨atom⟩ then
          modify fun s => { s with assignment := s.assignment.insert ⟨atom⟩ pol,
                                   assignTrail := s.assignTrail.push ⟨atom⟩,
                                   asserted := s.asserted.push lit }
    else if (← get).registered.contains ⟨(atomOf lit).1⟩ && T == (← read).theoryOf (atomOf lit).1 then
      assign lit
    else assertFact lit false (some T)
  | .check k T e => do
    raiseTo k
    let ths := (← read).theories.filter (·.hasCheck)
    if some T == ths.head? then
      -- a new round of checks; it continues the call if facts were asserted in
      -- the last round, with no conflict and no lemma (`TheoryEngine::check`)
      let s ← get
      let continues := s.inCheckCall && s.lastWasLast && s.factsAsserted && !s.inConflict &&
        !s.ee.dt.lemmasAdded
      if !continues then
        endCheckCall true
        assertPending
      modify fun s => { s with inCheckCall := true, factsAsserted := false }
    theoryCheck T e
    -- UF's `distinct` extension at last call (in `check`, after the
    -- conversions); the replay has no SAT assignment, so no bit-vector values
    if T == .THEORY_UF && e == .lastCall && (← get).ee.distinct.needsLastCall &&
        !(← get).inConflict then
      distinctLastCall #[]
    modify fun s => { s with lastWasLast := some T == ths.getLast? }
  | .pop k => do
    endCheckCall false
    modify fun s => { s with pendingProps := #[] }
    popTo k
    emit (.pop k)
  | .explain k lit => do
    endCheckCall false
    raiseTo k
    -- the verified explanation, with the roots the asserted literals
    match Uf.EE.explainLitV (← exCtx) lit with
    | some exp => emit (.explain k lit (Uf.EE.mkAnd exp))
    | none =>
      modify fun s => { s with unverifiedExplains := s.unverifiedExplains + 1 }
      emit (.explain k lit (Uf.EE.mkAnd (← explain lit)))

/-- **Replay** a cvc5 trace: give the theories the inputs that cvc5's SAT
solver and theory engine gave its theories, in order, and record telos's
events. The SAT solver's decisions and backtracking come from the trace, so
the theories are compared with cvc5's on inputs with SAT structure, without a
SAT solver. -/
def replay (c : Config) (inputs : List Input) : Array Event × Nat :=
  let c := { c with replaying := true }
  let act : EngineM Unit := do
    let ctx ← eeCtx
    modify fun s => { s with ee := { Uf.EE.init ctx with dt := { enabled := c.dtSolver }, sets := { enabled := c.setsSolver }, strings := { enabled := c.stringsSolver }, arrays := { enabled := c.arraysSolver, eagerIndex := c.arraysEagerIndex, optLinear := c.arraysOptLinear } } }
    for i in inputs do replayInput i
  let st := ((act.run c).run {}).2
  (st.events, st.unverifiedExplains)

/-- The result of the engine. -/
structure Result where
  answer : Answer
  events : Array Event
  /-- Resources spent by the engine-only pass, for a later SAT retry. -/
  resourcesUsed : Nat := 0
  /-- Why the answer is `unknown` (`Telos/Solver/Theory/Unknown.lean`). -/
  why : Option Unknown := none
  /-- Why a `sat` answer rests on the model check alone (a part of cvc5 a
  theory does not port): a model that does not satisfy the input is then that
  gap, not a failure of the certificate. -/
  restsOnModel : Option Unknown := none
  /-- The certificate of an `unsat` answer. -/
  cert : Option (Array Node × EqProof) := none
  /-- The `unsat` was certified by a certificate, not by the verified
  explanation. -/
  byCertificate : Bool := false
  /-- For a `sat` answer: the equality engine and the literals asserted, from
  which the model is built (`buildModel`). -/
  ee : Uf.EE.EqualityEngine := default
  asserted : Array Node := #[]
  /-- The model of a certified `sat` answer. -/
  model : Option Model := none
  /-- For a `sat` answer: the arithmetic solver's values of its variables
  (`collectModelValues`). -/
  arithModel : Array (Node × Rat) := #[]
  /-- Values of the words whose bits were assigned by SAT. -/
  bvModel : Array (Node × MVal) := #[]
  /-- The certificate of an `unsat` answer of the SAT solver: the input
  formulas and the refutation (`Telos/Solver/Prop/SatProof.lean`). -/
  satCert : Option (Array Node × SatProof.Cert) := none

/-- The certificate `(A, p)` refutes the literals `lits`: `p` proves
`(true, false)` from the closed assumptions `A`, all of which are among
`lits`. -/
def certifies (lits : List Node) (A : Array Node) (p : EqProof) : Bool :=
  A.all (fun l => lits.any (fun x => decide (x = l))) && EqProof.checkConflict A p

/-- **Certify a conflict** with the verified explanations
(`Telos/Solver/Theory/Uf/Explain.lean`): its explanation, if the reasons are among the
literals `lits` (which are the roots, for the typing of applications) and
closed, and, for a propagation, the negation of the literal is among them too.
(`verification/TelosProofs/Solver/Solve.lean`: then no well-formed model
satisfies `lits`.) -/
def certifyV (lits : List Node) (ee : Uf.EE.EqualityEngine) : Pending → Option (Array Node)
  | .prop lit =>
    let roots := lits.toArray
    let C : Uf.EE.ExCtx := { ee, roots, paths := Uf.EE.subtermPaths roots }
    match Uf.EE.explainLitV C lit with
    | some exp =>
      if exp.all (fun l => lits.any (fun x => decide (x = l))) &&
          lits.any (fun x => decide (x = negate lit)) && EqProof.closedAssumptions exp then some exp
      else none
    | none => none
  | .constants a b =>
    let roots := lits.toArray
    let C : Uf.EE.ExCtx := { ee, roots, paths := Uf.EE.subtermPaths roots }
    match ee.nodeIds.get? ⟨a⟩, ee.nodeIds.get? ⟨b⟩ with
    | some i, some j =>
      if C.node i == a && C.node j == b &&
          ((a == Node.mkTrue && b == Node.mkFalse) || (a == Node.mkFalse && b == Node.mkTrue)) then
        match Uf.EE.runFull C i j with
        | some exp =>
          if exp.all (fun l => lits.any (fun x => decide (x = l))) && EqProof.closedAssumptions exp then
            some exp
          else none
        | none => none
      else none
    | _, _ => none
  | .dt _ | .arith _ | .sets .. | .strings .. => none
  | .quant .. => none
  | .distinct .. | .distinctModel .. => none

/-- The explanation of a pending conflict by the equality engine's own
explanation (`Uf.EE.explainLit`, not verified), and the certificate of the
conflict (`EqProof`), for when the verified explanation does not apply, and for
the CPC proof. -/
def explainPending (s : State) (p : Pending) : Array Node × Except String (Array Node × EqProof) :=
  let (exp, r) := explainPendingC s p
  -- (a cache of its own: the state is shared here)
  (exp, r.run' {})
where explainPendingC (s : State) : Pending → Array Node × Uf.EE.PCM (Except String (Array Node × EqProof))
  | .prop lit =>
    let exp := ((Uf.EE.explainLit lit).run { congruenceKinds := Uf.congruenceKind, value := fun _ => none }
      |>.run s.ee).1
    (exp, Uf.EE.conflictOfPropagation s.ee s.asserted exp lit (negate lit))
  | .constants a b =>
    let exp := ((Uf.EE.explainLit (Node.eqNode a b)).run { congruenceKinds := Uf.congruenceKind, value := fun _ => none }
      |>.run s.ee).1
    (exp, Uf.EE.conflictOfConstants s.ee s.asserted exp a b)
  | .dt cf => (#[], Uf.EE.conflictOfDt s.ee s.asserted cf)
  | .arith _ => (#[], pure (.error "a conflict of linear arithmetic, outside the SAT solver"))
  | .sets id conf => (#[], Uf.EE.conflictOfSets s.ee s.asserted id conf)
  | .strings id ps => (#[], Uf.EE.conflictOfStrings s.ee s.asserted id ps)
  | .quant .. => (#[], pure (.error "a lemma of the quantifiers engine is not a conflict"))
  | .distinct a b d => (#[], Uf.EE.conflictOfDistinct s.ee s.asserted a b d)
  | .distinctModel .. => (#[], pure (.error "a lemma of the distinct extension is not a conflict"))

/-- The event of a pending conflict, with its explanation. -/
def Pending.event (k : Nat) (exp : Array Node) : Pending → Event
  | .prop lit => .explain k lit (Uf.EE.mkAnd exp)
  | .constants _ _ => .conflict k .THEORY_BUILTIN "EQ_CONSTANT_MERGE" (Uf.EE.mkAnd exp)
  | .dt cf => .conflict k .THEORY_DATATYPES cf.id (Uf.EE.mkAnd exp)
  | .arith _ => .conflict k .THEORY_ARITH "" (Uf.EE.mkAnd exp)
  | .sets id _ => .conflict k .THEORY_SETS id (Uf.EE.mkAnd exp)
  | .strings id _ => .conflict k .THEORY_STRINGS id (Uf.EE.mkAnd exp)
  | .quant .. => .conflict k .THEORY_QUANTIFIERS "" (Uf.EE.mkAnd exp)
  | .distinct .. => .conflict k .THEORY_UF "UF_DISTINCT_DEQ" (Uf.EE.mkAnd exp)
  | .distinctModel .. => .conflict k .THEORY_UF "UF_DISTINCT_DEQ_MODEL" (Uf.EE.mkAnd exp)

/-- Why the engine alone answered `unknown`, if it did. -/
def incompleteOf (a : Answer) (s : State) : Option Unknown :=
  if a != .unknown then none
  else if s.resourceOut then some .resourceOut
  else if s.lemmaSent then some .needsSat
  else some (.notPorted s!"the engine alone does not solve {", ".intercalate (s.used.toList.map (·.name))}")

/-- Run `solve` on `lits`. An `unsat` answer stands only if it is certified:
by the verified explanation of its conflict (`certifyV`), or else by a
certificate that refutes `lits` (`certifies`); it is `unknown` otherwise. The
explanation of the conflict, the last event, is computed here. -/
def run (c : Config) (lits : List Node) : Result :=
  let c := { c with defer := true }
  let (a, s) := ((solve lits).run c).run {}
  if a != .unsat then { answer := a, events := s.events, ee := s.ee, asserted := s.asserted,
                         resourcesUsed := s.resourcesUsed, why := incompleteOf a s } else
  match s.pending with
  | some p =>
    match certifyV lits s.ee p with
    | some exp =>
      let events := s.events.push (p.event s.level exp)
      let cert := if c.wantProof then
        match (explainPending s p).2 with
        | .ok (A, q) => if certifies lits A q then some (A, q) else none
        | .error _ => none
        else none
      { answer := .unsat, events, cert }
    | none =>
      let (exp, cert) := explainPending s p
      -- a conflict of a theory has its event already
      let events := match p with
        | .dt _ => s.events
        | _ => s.events.push (p.event s.level exp)
      match cert with
      | .error e => { answer := .unknown, events, why := some (.missingProof [e]) }
      | .ok (A, q) =>
        if certifies lits A q then { answer := .unsat, events, cert := some (A, q), byCertificate := true }
        else { answer := .unknown, events, why := some (.certBroken "the certificate does not check") }
  | none =>
    match s.cert with
    | .error e => { answer := .unknown, events := s.events, why := some (.missingProof [e]) }
    | .ok (A, q) =>
      if certifies lits A q then { answer := .unsat, events := s.events, cert := some (A, q) }
      else { answer := .unknown, events := s.events, why := some (.certBroken "the certificate does not check") }

/-- **An `unsat` answer is certified**: by the verified explanation of a
conflict, or by a certificate that refutes the literals.
(`verification/TelosProofs/Solver/Solve.lean` turns this into: no well-formed
model satisfies the literals.) -/
theorem run_unsat (c : Config) (lits : List Node) (h : (run c lits).answer = .unsat) :
    (∃ ee p exp, certifyV lits ee p = some exp) ∨ ∃ A q, certifies lits A q = true := by
  unfold run at h
  dsimp only at h
  split at h
  split at h
  · simp_all
  · split at h
    · rename_i p _
      split at h
      · rename_i exp hexp
        exact .inl ⟨_, p, exp, hexp⟩
      · split at h
        · simp at h
        · rename_i A q _
          split at h
          · exact .inr ⟨A, q, by assumption⟩
          · simp at h
    · split at h
      · simp at h
      · rename_i A q _
        split at h
        · exact .inr ⟨A, q, by assumption⟩
        · simp at h

end Telos.Solver
