import Telos.Solver.Theory.TheoryChecks

/-!
# Theory combination

cvc5's `CombinationCareGraph` (`src/theory/combination_care_graph.cpp`) with each
theory's `computeCareGraph`: the pairs of shared terms whose equality matters to
a theory (care pairs), and the splits on them (`combineTheories`). Also UF's
cardinality check (`ufCardCheck`).
-/

namespace Telos.Solver

/-- The equality engine's representative of a term. -/
def eeRep (ee : Uf.EE.EqualityEngine) (t : Node) : Node :=
  match ee.nodeIds.get? ⟨t⟩ with
  | some i => ee.nodes[Uf.EE.find ee i]!
  | none => t

/-- `getTriggerTermRepresentative`: the trigger term of the tag in the class
of `t`, if it is a trigger term of it (`isTriggerTerm`). -/
def eeTriggerRep? (ee : Uf.EE.EqualityEngine) (t : Node) (tag : Nat) : Option Node := do
  let i ← ee.nodeIds.get? ⟨t⟩
  let ts ← (ee.termTriggers[Uf.EE.find ee i]?).join
  if (Uf.EE.TSet.tags (some ts) >>> tag) % 2 == 1 then some ee.nodes[Uf.EE.TSet.get ts tag]! else none

def eeAreEqual (a b : Node) : EngineM Bool := return (← get).ee.sameClass a b
def eeAreDisequal (a b : Node) : EngineM Bool := return (← get).ee.knownDisequal a b

/-- Install a guarded pigeonhole clause when a candidate has too many
representatives. The proof is the instance of the guard at those terms. -/
def ufCardCheck : EngineM Unit := do
  let st ← get
  if st.ufCardBounds.isEmpty then return
  let reps := Uf.Cardinality.representatives st.ee st.ufCardBounds
  let c ← read
  for b in st.ufCardBounds do
    let ts := reps.getD b.sort #[]
    if ts.size ≤ b.size then continue
    let eqs := Uf.Cardinality.equalities ts
    let lemma := Node.mkNode .IMPLIES #[b.guard, Uf.Cardinality.disjunction eqs]
    if (← get).lemmaIds.contains ⟨lemma⟩ then continue
    emit (.lemma (← level) .THEORY_UF "UF_CARD_CLIQUE" lemma)
    let src ← newSatSource (.lemma (pure ((Quantifiers.LemmaProof.prove {
      id := "UF_CARD_CLIQUE", lem := lemma, inst := some (b.guard, ts, lemma) }).map (lemma, ·))))
    modify fun s => { s with srcLabels := s.srcLabels.insert src "THEORY_UF UF_CARD_CLIQUE",
                             decisionQueue := s.decisionQueue.push lemma,
                             outputUsed := true, lemmasAdded := true }
    withCnf (Cnf.convertAndAssert (cnfHost c) lemma false (src := src))
    -- Prefer merging representatives when the bound can still hold.
    for eq in eqs do
      let .app (.kind .EQUAL) #[a, d] := eq | continue
      if ← eeAreDisequal a d then continue
      withCnf (Cnf.preferPhase eq true)
      break
    break

/-- `TheoryEngine::getEqualityStatus` (`SharedSolverDistributed`): by the
shared terms database (the central equality engine), for two shared terms;
otherwise by the theory of their type (arithmetic's model, or UF's equality
engine, which takes the others as disequal in the model; bit-vectors' by the
values in the assignment; `unknown` for the types whose theories do not
implement it). -/
def equalityStatus (a b : Node) : EngineM Arith.EqStatus := do
  let s ← get
  if s.notified.contains ⟨a⟩ && s.notified.contains ⟨b⟩ then
    if ← eeAreEqual a b then return .trueAndPropagated
    if ← eeAreDisequal a b then return .falseAndPropagated
  if (a.typeHint == some .real || a.typeHint == some .integer) && (← read).arithSolver then
    -- `TheoryArith::getEqualityStatus`: in the model the nonlinear extension
    -- repaired, if it decides the equality, else in the linear solver's
    if let some m := s.nlModel then
      if a != b then
        if let (some x, some y) := (Arith.valueIn m.byTerm a, Arith.valueIn m.byTerm b) then
          return if x == y then .trueInModel else .falseInModel
    return ← withArith (Arith.equalityStatus a b)
  match a.typeHint with
  | some (.bitVector _) =>
    -- `TheoryBV::getEqualityStatus`: distinct classes of the equality engine
    -- can have the same value. The table of values is taken out of the state
    -- while it grows, so that it is extended in place.
    let some (assignment, values) := s.bvValues | return .unknown
    modify fun s => { s with bvValues := none }
    let s ← get
    let (v?, values) := (do
      return (← bvValue s assignment a, ← bvValue s assignment b) : StateM _ _).run values
    modify fun s => { s with bvValues := some (assignment, values) }
    let (some x, some y) := v? | return .unknown
    return if x.veq y then .trueInModel else .falseInModel
  | some (.set _) | some .string | some (.sequence _) | some .boolean => return .unknown
  | _ => pure ()
  if ← eeAreEqual a b then return .isTrue
  if ← eeAreDisequal a b then return .isFalse
  return .falseInModel

/-- `areCareDisequal` of the theory `T`: disequal in the equality engine, or,
for two trigger terms of `T`, disequal by `getEqualityStatus` (UF's override
checks the disequality only for terms of the engine, which ours always are). -/
def areCareDisequal (T : Theory) (x y : Node) : EngineM Bool := do
  let ee := (← get).ee
  if ee.nodeIds.contains ⟨x⟩ && ee.nodeIds.contains ⟨y⟩ && (← eeAreDisequal x y) then return true
  match eeTriggerRep? ee x T.tag, eeTriggerRep? ee y T.tag with
  | some xs, some ys =>
    match ← equalityStatus xs ys with
    | .isFalse | .falseAndPropagated | .falseInModel => return true
    | _ => return false
  | _, _ => return false

/-- `CarePairArgumentCallback::considerPath`. -/
def considerPath (T : Theory) (a b : Node) : EngineM Bool := do
  if a == b then return true
  if a.isConst && b.isConst then return false
  return !(← areCareDisequal T a b)

/-- The care pairs of the theory `T` from its function terms, grouped by `key`
(`nodeTriePathPairProcess` on a trie per key): of the terms with a trigger
argument, one per vector of argument representatives (`TNodeTrie::addTerm`),
the pairs whose arguments may be equal (`considerPath`) give pairs of their
trigger arguments that are not equal (`processCarePairArgs`,
`addCarePairArgs`). The care graph is a set, so the order in which the pairs
are found does not matter. -/
def carePairsOf {κ : Type} [BEq κ] [Inhabited κ] (T : Theory) (terms : Array Node) (key : Node → Option κ)
    (whenEqual : Node → Bool := fun _ => false) : EngineM (Array (Node × Node)) := do
  let tag := T.tag
  let ee := (← get).ee
  let mut groups : Array (κ × Array (Array Node × Node)) := #[]
  for app in terms do
    let (some k, .app _ cs) := (key app, app) | continue
    -- (`isCareArg` of sets: an element that is a set, and the set of a
    -- `set.choose`, shared or not)
    let setArg := T == .THEORY_SETS && (match cs[0]?.bind Node.typeHint with | some (.set _) => true | _ => false)
    if !setArg && !(cs.any fun c => (eeTriggerRep? ee c tag).isSome) then continue
    let reps := cs.map (eeRep ee)
    match groups.findIdx? (·.1 == k) with
    | some i =>
      if !(groups[i]!.2.any (·.1 == reps)) then
        groups := groups.modify i fun (k, es) => (k, es.push (reps, app))
    | none => groups := groups.push (k, #[(reps, app)])
  let mut out := #[]
  for (_, es) in groups do
    for i in [0:es.size] do
      for j in [i+1:es.size] do
        let (r1, fa) := es[i]!
        let (r2, fb) := es[j]!
        let mut ok := true
        for k in [0:r1.size] do
          if !(← considerPath T r1[k]! r2[k]!) then ok := false; break
        if !ok then continue
        -- `processCarePairArgs`
        -- (equal terms give none, but memberships in sets)
        if !whenEqual fa && (← eeAreEqual fa fb) then continue
        let ee := (← get).ee
        let (.app _ xs, .app _ ys) := (fa, fb) | continue
        for k in [0:xs.size] do
          let (x, y) := (xs[k]!, ys[k]!)
          if let (some xr, some yr) := (eeTriggerRep? ee x tag, eeTriggerRep? ee y tag) then
            if !(← eeAreEqual x y) then out := out.push (xr, yr)
          -- (`SETS_CG_SPLIT`: elements that are sets, and the sets of
          -- `set.choose`s, shared or not)
          else if T == .THEORY_SETS && k == 0 && (match x.typeHint with | some (.set _) => true | _ => false) then
            if !(← eeAreEqual x y) then out := out.push (x, y)
  return out

/-- `TheoryUF::computeCareGraph`: its applications (registered), by function. -/
def ufCarePairs : EngineM (Array (Node × Node)) := do
  carePairsOf .THEORY_UF (← get).ufFunctionTerms fun
    | .app op@(.node .APPLY_UF _) _ => some (op, none)
    | .app op@(.kind .BITVECTOR_UBV_TO_INT) #[b] => some (op, b.typeHint)
    | .app op@(.indexed .INT_TO_BITVECTOR _) _ => some (op, none)
    | _ => none

/-- `TheoryDatatypes::computeCareGraph`: its function terms (`d_functionTerms`,
the constructor applications with arguments and the selector applications, in
the order of their classes' creation: the order of the engine's nodes), by
operator and type (of the term for a constructor, of the argument for a
selector). -/
def dtCarePairs : EngineM (Array (Node × Node)) := do
  let ee := (← get).ee
  let mut terms := #[]
  for h : i in [0:ee.nodes.size] do
    if ee.isInternal[i]! then continue
    match ee.nodes[i] with
    | t@(.app (.node .APPLY_CONSTRUCTOR _) cs) => if cs.size > 0 then terms := terms.push t
    | t@(.app (.node .APPLY_SELECTOR _) _) => terms := terms.push t
    | t@(.app (.kind .TUPLE) _) | t@(.app (.indexed .TUPLE_SELECT _) _) => terms := terms.push t
    | _ => pure ()
  carePairsOf .THEORY_DATATYPES terms fun
    | t@(.app (.node .APPLY_CONSTRUCTOR f) _) => some (Op.node .APPLY_CONSTRUCTOR f, t.typeHint)
    | .app (.node .APPLY_SELECTOR f) #[x] => some (Op.node .APPLY_SELECTOR f, x.typeHint)
    | t@(.app op@(.kind .TUPLE) _) => some (op, t.typeHint)
    | .app op@(.indexed .TUPLE_SELECT _) #[x] => some (op, x.typeHint)
    | _ => none

/-- cvc5's node order, for the care pairs (`Uf.EE.ageLt`, with the order of the
declarations). -/
def idLt (c : Config) (ids : Std.HashMap Key Nat) (a b : Node) : Bool := Uf.EE.ageLt ids a b c.declOrder

/-- `TheorySetsPrivate::computeCareGraph`: the memberships and singletons of
the last full-effort check (`d_op_list`), by operator and element type. -/
def setsCarePairs : EngineM (Array (Node × Node)) := do
  carePairsOf .THEORY_SETS (← get).ee.sets.check.careTerms (fun
    | .app (.kind .SET_MEMBER) #[_, s] => some (Kind.SET_MEMBER, s.typeHint)
    | t@(.app (.kind .SET_SINGLETON) _) => some (Kind.SET_SINGLETON, t.typeHint)
    | t@(.app (.kind .SET_CHOOSE) _) => some (Kind.SET_CHOOSE, t.typeHint)
    | _ => none) fun t => t.getKind == .SET_MEMBER

/-- `TheoryArith::getCandidateModelValue`, for the care graph of arrays: the
value of an arithmetic term in the model the nonlinear extension repaired, or
in the linear solver's assignment (with this `δ`); none for the other terms. -/
def candidateValue (δ : Thunk Rat) (t : Node) : EngineM (Option Node) := do
  let isInt := t.typeHint == some .integer
  if !(isInt || t.typeHint == some .real) || !(← read).arithSolver then return none
  let mk (q : Rat) : Node := if isInt then .const (.integer q.floor) else .const (.rational q)
  if let some m := (← get).nlModel then
    if let some q := Arith.valueIn m.byTerm t then return some (mk q)
  return (← withArith (Arith.candidateValue δ t)).map mk

/-- `TheoryArrays::checkPair`: the pair of the indices of two reads, unless
the reads or their indices are known equal or disequal, their arrays cannot
become equal, or the indices are disequal in the model. -/
def arraysCheckPair (r1 r2 : Node) : EngineM (Array (Node × Node)) := do
  let ee := (← get).ee
  let tag := Theory.THEORY_ARRAYS.tag
  let (.app _ #[a1, x], .app _ #[a2, y]) := (r1, r2) | return #[]
  if ee.nodeIds.contains ⟨x⟩ && ee.nodeIds.contains ⟨y⟩ && ((← eeAreEqual x y) || (← eeAreDisequal x y)) then
    return #[]
  if ← eeAreEqual r1 r2 then return #[]
  if a1 != a2 then
    if a1.typeHint != a2.typeHint || (← eeAreDisequal a1 a2) then return #[]
    if ee.arrays.mayRep a1 != ee.arrays.mayRep a2 then return #[]
  let some ys := eeTriggerRep? ee y tag | return #[]
  let some xs := eeTriggerRep? ee x tag | return #[]
  match ← equalityStatus xs ys with
  | .isFalse | .falseInModel => return #[]
  | _ => return #[(xs, ys)]

/-- `TheoryArrays::computeCareGraph`: the first pair of shared arrays whose
equality is unknown; else, with other shared terms, the pairs of reads whose
indices may be equal: those with the same value in the model (`d_constReads`,
by the value of a shared index, a scratch copy), or, for an index without a
value, all. -/
def arraysCarePairs : EngineM (Array (Node × Node)) := do
  let a := (← get).ee.arrays
  let sh := a.sharedArrays
  for i in [0:sh.size] do
    for j in [i+1:sh.size] do
      let (x, y) := (sh[i]!, sh[j]!)
      if x.typeHint != y.typeHint then continue
      -- (arrays' `getEqualityStatus`, the default: by the equality engine)
      if (← eeAreEqual x y) || (← eeAreDisequal x y) then continue
      return #[(x, y)]
  if !a.sharedTerms then return #[]
  let tag := Theory.THEORY_ARRAYS.tag
  let mut out := #[]
  let mut constReads := a.constReads
  -- (the pass does not change the assignment)
  let arith := (← get).arith
  let shared := (← get).arithShared
  let δ := Thunk.mk fun _ => Arith.deltaValueForTotalOrder arith shared
  for r1 in a.reads do
    let .app _ #[_, x] := r1 | continue
    let some xs := eeTriggerRep? (← get).ee x tag | continue
    let xv ← if xs.isConst then pure (some xs) else candidateValue δ xs
    match xv with
    | some v =>
      match constReads.get? ⟨v⟩ with
      | none => constReads := constReads.insert ⟨v⟩ #[r1]
      | some l =>
        for r2 in l do out := out ++ (← arraysCheckPair r1 r2)
        constReads := constReads.insert ⟨v⟩ (l.push r1)
    | none =>
      for r2 in a.reads do out := out ++ (← arraysCheckPair r1 r2)
      for r2 in a.constReadsList do out := out ++ (← arraysCheckPair r1 r2)
  return out

/-- `TheoryStrings::computeCareGraph`: its function terms, by operator. -/
def stringsCarePairs : EngineM (Array (Node × Node)) := do
  -- (by operator, and owner type, `getOwnerStringType`)
  carePairsOf .THEORY_STRINGS (← get).ee.strings.functionTerms fun t =>
    let owner := if t.getKind == .SEQ_UNIT then t.typeHint else (t.getChildren[0]?.bind Node.typeHint)
    some (t.getOperator?, owner, t.getChildren.size)

/-- `TheoryEngine::ensureLemmaAtoms` of the equality `eq0` of a split for the
theory `T`: the equality (with its sides in node order) is asserted to `T` now
if its rewrite is a constant, or if its rewrite is a SAT literal with a value;
otherwise, if the theory would not get it (its rewrite is another atom, or it
belongs to another theory), it is requested on its rewrite. -/
def ensureLemmaAtoms (eq0 : Node) (T : Theory) : EngineM Unit := do
  let c ← read
  let .app (.kind .EQUAL) #[l, r] := eq0 | return
  let ids := (← get).ee.nodeIds
  let eq := if idLt c ids r l then Node.eqNode r l else eq0
  let norm ← engineRewrite eq0
  if norm == Node.mkTrue then return ← assertFact eq (fromSat := false) (to := some T)
  if norm == Node.mkFalse then return ← assertFact (Node.notNode eq) (fromSat := false) (to := some T)
  let .app (.kind .EQUAL) #[nl, nr] := norm | return
  let eq := if nl == eq.getChildren[1]! && nr == eq.getChildren[0]! then norm else eq
  match (← get).assignment.get? ⟨norm⟩ with
  | some v =>
    if (← get).registered.contains ⟨norm⟩ then
      return ← assertFact (if v then eq else Node.notNode eq) (fromSat := false) (to := some T)
  | none => pure ()
  if norm != eq || c.theoryOf eq != T then
    modify fun s => { s with atomRequests := s.atomRequests.push (norm, eq, T) }

/-- `CombinationCareGraph::combineTheories`: the care pairs of the parametric
theories (UF and datatypes: arithmetic is not parametric, its model only
prunes their pairs), a set ordered by theory and node
ids, each a split of the equality
(`COMBINATION_SPLIT`, by the builtin theory, whose lemmas are cached), whose
literal gets the preferred phase `true`. `assignment` is the SAT solver's. -/
def combineTheories (assignment : Array Minisat.LBool) : EngineM Unit := do
  let c ← read
  modify fun s => { s with bvValues := if assignment.isEmpty then none else some (assignment, {}) }
  let mut pairs : Array (Nat × Node × Node) := #[]
  for (a, b) in ← ufCarePairs do pairs := pairs.push (Theory.all.idxOf .THEORY_UF, a, b)
  if c.dtSolver then
    for (a, b) in ← dtCarePairs do pairs := pairs.push (Theory.all.idxOf .THEORY_DATATYPES, a, b)
  if c.arraysSolver then
    for (a, b) in ← arraysCarePairs do pairs := pairs.push (Theory.all.idxOf .THEORY_ARRAYS, a, b)
  if c.setsSolver then
    for (a, b) in ← setsCarePairs do pairs := pairs.push (Theory.all.idxOf .THEORY_SETS, a, b)
  if c.stringsSolver then
    for (a, b) in ← stringsCarePairs do pairs := pairs.push (Theory.all.idxOf .THEORY_STRINGS, a, b)
  modify fun s => { s with bvValues := none }
  let ids := (← get).ee.nodeIds
  -- `CarePair`: the smaller node first; the set's order
  let normal := pairs.map fun (t, a, b) => if idLt c ids b a then (t, b, a) else (t, a, b)
  let lt := fun (x y : Nat × Node × Node) =>
    x.1 < y.1 || (x.1 == y.1 && (idLt c ids x.2.1 y.2.1 ||
      (x.2.1 == y.2.1 && idLt c ids x.2.2 y.2.2)))
  let sorted := normal.toList.mergeSort (fun x y => !lt y x)
  let mut seen : Array (Nat × Node × Node) := #[]
  for p in sorted do
    if seen.contains p then continue
    seen := seen.push p
    let (ti, a, b) := p
    let eq := Node.eqNode a b
    let lem := Node.mkNode .OR #[eq, Node.notNode eq]
    let r ← engineRewrite lem
    if (← get).builtinLemmas.contains ⟨r⟩ then continue
    -- `SharedSolver::sendLemma`: the atoms of the split for the care pair's
    -- theory (`ensureLemmaAtoms`), then the lemma
    ensureLemmaAtoms eq (Theory.all[ti]?.getD .THEORY_UF)
    modify fun s => { s with builtinLemmas := s.builtinLemmas.insert ⟨r⟩, outputUsed := true, lemmasAdded := true }
    emit (.lemma (← level) .THEORY_BUILTIN "COMBINATION_SPLIT" lem)
    if c.satMode then
      -- (excluded middle: `split`)
      satLemma lem false none (pure (LemmaProof.split eq))
      -- `ensureLiteral`, and `PropEngine::preferPhase` (no event)
      let e ← engineRewrite eq
      let e := if c.cvc5Order then orientEqs ids e c.declOrder else e
      withCnf (Cnf.ensureLiteral (cnfHost c) e)
      withCnf (Cnf.preferPhase e true)

end Telos.Solver
