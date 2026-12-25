import Telos.Solver.Theory.EngineExplain

/-!
# Registering terms, and lemmas

The engine's side of cvc5's CNF stream (`TheoryProxy`, `src/prop/theory_proxy.cpp`),
and preregistration (`TheoryEngine::preRegister`, `PreRegisterVisitor` and
`SharedTermsVisitor`, `src/theory/term_registration_visitor.cpp`), which is
mutually recursive with sending lemmas (`TheoryEngine::lemma`, `satLemma`): a
lemma's atoms are registered, and registering an atom can send lemmas.
-/

namespace Telos.Solver

/-- Run an operation of the CNF stream, on the stream of the state. -/
def withCnf (x : StateT Cnf.State EngineM α) : EngineM α := do
  let c ← modifyGet fun s => (s.cnf, { s with cnf := {} })
  let (a, c) ← x.run c
  modify fun s => { s with cnf := c }
  return a

/-- `Valuation::hasSatValue`: the atom is assigned, or, before the search, a
unit clause of it waits for the SAT solver (which assigns it when it is added,
as a lemma's conjunct is, before the lemma's atoms are preregistered); during
the search, MiniSat queues the clauses of a lemma (`addClause_` when
`minisat_busy`), so its units have no value yet. -/
def hasSatValue (atom : Node) : EngineM Bool := do
  let s ← get
  if s.assignment.contains ⟨atom⟩ then return true
  if s.satBusy then return false
  let some l := s.cnf.nodeToLit.get? ⟨atom⟩ | return false
  return s.cnf.unitVars.contains l.var

/-- Run an operation of the engine from the CNF stream: the stream goes back
in the state meanwhile, as the operation may use it (a lemma's atoms). -/
def atEngine (x : EngineM α) : StateT Cnf.State EngineM α := do
  let c ← modifyGetThe Cnf.State fun c => (c, {})
  (modify fun s => { s with cnf := c } : EngineM Unit)
  let a ← (x : EngineM α)
  let c ← (modifyGet fun s => (s.cnf, { s with cnf := {} }) : EngineM Cnf.State)
  set c
  return a

/-- The equalities of a formula oriented as cvc5's node ids would (see
`flushLemmas`). -/
partial def orientEqs (ids : Std.HashMap Key Nat) (n : Node) (decl : Std.HashMap String Nat := {}) : Node :=
  match n with
  | .app (.kind .EQUAL) #[l, r] =>
    if l.typeHint == some .boolean then .app (.kind .EQUAL) #[orientEqs ids l decl, orientEqs ids r decl]
    -- (an arithmetic equality is oriented by its normal form, a set, string or
    -- array equality by node order, by the rewriter)
    else if l.typeHint == some .integer || l.typeHint == some .real then n
    else if (match l.typeHint with | some (.set _) | some .string | some (.array ..) => true | _ => false) then n
    else if Uf.EE.ageLt ids r l decl then Node.eqNode r l else n
  | .app (.kind k) cs =>
    if Cnf.isConnective n || k == .NOT then .app (.kind k) (cs.map (orientEqs ids · decl)) else n
  | _ => n

/-- A new source of clauses, by index. -/
def newSatSource (src : SatSource) : EngineM Nat :=
  modifyGet fun s => (s.satSources.size, { s with satSources := s.satSources.push src })

/-- The engine as the CNF stream's host. -/
def cnfHostWith (notify : Node → EngineM Unit) (c : Config) : Cnf.Host (StateT Cnf.State EngineM) where
  notifySatLiteral atom := atEngine (notify atom)
  isInternalBoolVar n :=
    c.theoryOf n == .THEORY_BOOL && match n with
      | .var .. | .skolem .. => true
      | _ => false

/-! ### Preregistration and lemmas (mutually recursive: a theory may send a lemma while it preregisters a term, whose atoms are preregistered then) -/

/-- A proof of `(true, false)` from assumptions with a literal and its negation. -/
def complementary (A : Array Node) : Option EqProof := do
  let i ← A.findIdx? fun
    | .app (.kind .NOT) #[a] => A.contains a
    | _ => false
  let .app (.kind .NOT) #[a] := A[i]! | none
  let j ← A.findIdx? (· == a)
  let p : EqProof := if a.getKind == .EQUAL then .eqTrue (.assume j) else .assume j
  some (.trans (.symm p) (.assume i))

mutual
partial def theoryPreRegister (T : Theory) (t : Node) : EngineM Unit := do
  if T == .THEORY_ARITH && (← read).arithSolver then
    withArith (Arith.preRegisterTerm t)
    -- `NonlinearExtension::preRegisterTerm`
    if (← read).nlSolver then modify fun s => { s with nl := s.nl.preRegisterTerm t }
  if T == .THEORY_UF then
    withEE (Uf.preRegisterTerm t)
    -- (`d_functionsTerms`)
    if let .app (.node .APPLY_UF _) _ := t then
      modify fun s => { s with ufFunctionTerms := s.ufFunctionTerms.push t }
    if Uf.conversionKind t.getKind then
      modify fun s => { s with ufFunctionTerms := s.ufFunctionTerms.push t }
      modify fun s => if s.ufConversionSeen.contains ⟨t⟩ then s else
        { s with ufConversions := s.ufConversions.push t, ufConversionSeen := s.ufConversionSeen.insert ⟨t⟩ }
  if T == .THEORY_BV then
    withEE (if t.getKind == .EQUAL then Uf.addTriggerPredicate t else Uf.EE.addTerm t)
  if T == .THEORY_DATATYPES && (← read).dtSolver then withEE (Datatypes.preRegisterTerm t)
  if T == .THEORY_SETS && (← read).setsSolver then withEE (Sets.preRegisterTerm t)
  if T == .THEORY_ARRAYS && (← read).arraysSolver then
    withEE (Arrays.preRegisterTerm t)
    arraysDecisions
  if T == .THEORY_QUANTIFIERS && (← read).quantSolver && t.getKind == .FORALL then
    quantRun (Quantifiers.preRegister t) (includeReps := false)
  if T == .THEORY_STRINGS && (← read).stringsSolver then
    -- each lemma's atoms are preregistered as it is sent
    let c ← read
    let ops : Strings.Ops EngineM := {
      run := fun x => do let a ← withEE x; flushLemmas; pure a
      hasSatValue := hasSatValue
      phase := fun n pol => do
        emit (.phase (← level) n pol)
        if c.satMode then withCnf (Cnf.preferPhase n pol) }
    Strings.preRegisterTerm ops t
  -- (a lemma of the preregistration, such as `ARITH_EQUIV_ATOM`, gets its clauses
  -- now, before those of the formula whose atom is preregistered)
  if !(← get).satLemmaQueue.isEmpty then flushLemmas

/-- `PreRegisterVisitor::visit`: preregister `cur` with its theory, its
parent's, and its type's when they differ or the type is finite. -/
partial def visitPrereg (cur parent : Node) : EngineM Unit := do
  let c ← read
  let mut visited := (← get).preregVisited.getD ⟨cur⟩ 0
  let ct := c.theoryOf cur
  let mut ths : Array Theory := #[ct]
  if cur != parent then
    let pt := c.theoryOf parent
    ths := ths.push pt
    match cur.typeHint with
    | some T =>
      let tt := c.typeTheory T
      if ct != pt || (tt != ct && isFiniteType T) then ths := ths.push tt
    | none => pure ()
  for T in ths do
    if !hasTheory visited T then
      visited := visited ||| theoryBit T
      setVisited cur visited
      theoryPreRegister T cur
  setVisited cur visited

/-- `NodeVisitor<PreRegisterVisitor>::run`: a post-order traversal, the children
pushed in order and so visited last first. -/
partial def preRegisterVisit (atom : Node) : EngineM Unit := do
  -- (node, parent, children added)
  let mut stack : Array (Node × Node × Bool) := #[(atom, atom, false)]
  while h : stack.size > 0 do
    let (cur, parent, added) := stack[stack.size - 1]
    if ← alreadyVisited cur parent then
      stack := stack.pop
    else if added then
      visitPrereg cur parent
      stack := stack.pop
    else
      stack := stack.set! (stack.size - 1) (cur, parent, true)
      for c in children cur do
        if !(← alreadyVisited c cur) then stack := stack.push (c, cur, false)

/-- `NodeVisitor<SharedTermsVisitor>::run`: preregistration with sharing, by a
traversal of the atom of its own (`d_visited`), with the context-dependent
record of the theories each term was preregistered with (`d_preregistered`);
a term visited by a theory other than its own is a shared term of the atom. -/
partial def sharedVisit (atom : Node) : EngineM Unit := do
  let c ← read
  let mut visited : Std.HashMap Key Nat := {}
  let isVisited (visited : Std.HashMap Key Nat) (cur parent : Node) : Bool :=
    let closure := match parent with
      | .app (.kind k) _ => (k == .FORALL || k == .EXISTS) && cur != parent
      | _ => false
    closure || match visited.get? ⟨cur⟩ with
      | none => false
      | some v => isAlreadyVisited c v cur parent
  let mut stack : Array (Node × Node × Bool) := #[(atom, atom, false)]
  while h : stack.size > 0 do
    let (cur, parent, added) := stack[stack.size - 1]
    if isVisited visited cur parent then
      stack := stack.pop
    else if added then
      -- `visit`
      let mut vis := visited.getD ⟨cur⟩ 0
      let prereg := (← get).preregVisited.getD ⟨cur⟩ 0
      let ct := c.theoryOf cur
      let mut ths : Array Theory := #[ct]
      if cur != parent then
        let pt := c.theoryOf parent
        ths := ths.push pt
        match sharedType cur with
        | some T =>
          let tt := c.typeTheory T
          if ct != pt || (tt != ct && isFiniteType T) then ths := ths.push tt
        | none => pure ()
      for T in ths do
        if !hasTheory vis T then
          vis := vis ||| theoryBit T
          if !hasTheory prereg T then theoryPreRegister T cur
      visited := visited.insert ⟨cur⟩ vis
      setVisited cur (prereg ||| vis)
      if (vis ^^^ (vis &&& theoryBit ct)) != 0 then addSharedTerm atom cur vis
      stack := stack.pop
    else
      stack := stack.set! (stack.size - 1) (cur, parent, true)
      for ch in children cur do
        if !isVisited visited ch cur then stack := stack.push (ch, cur, false)

/-- `SharedSolver::preRegister`: with sharing, the visitor of shared terms, and
an equality is propagated by the shared terms database too (a trigger of the
central equality engine), unless it has a SAT value. -/
partial def preRegisterAtom (atom : Node) : EngineM Unit := do
  if !(← read).sharing then return ← preRegisterVisit atom
  sharedVisit atom
  if let .app (.kind .EQUAL) _ := atom then
    if !(← hasSatValue atom) then
      withEE (Uf.EE.addTriggerPredicate atom)

/-- `TheoryEngine::preRegister`, for an atom met by the CNF stream. -/
partial def preRegister (atom : Node) : EngineM Unit := do
  if (← get).registered.contains ⟨atom⟩ then return
  modify fun s => { s with registered := s.registered.insert ⟨atom⟩, registerLog := s.registerLog.push ⟨atom⟩ }
  if !isTheoryAtom (← read) atom then return
  emit (.prereg (← level) atom)
  preRegisterQueued atom

/-- `TheoryEngine::preRegister` of an atom that got a SAT literal, or again
after a backtrack (`TheoryPreregistrar`). -/
partial def tePreRegister (atom : Node) : EngineM Unit := do
  emit (.prereg (← level) atom)
  if atom.isConst then return
  if !(← get).registered.contains ⟨atom⟩ then
    modify fun s => { s with registered := s.registered.insert ⟨atom⟩ }
  preRegisterQueued atom

/-- The queue of `TheoryEngine::preRegister`. -/
partial def preRegisterQueued (atom : Node) : EngineM Unit := do
  modify fun s => { s with preregQueue := s.preregQueue.push atom }
  if (← get).inPrereg then return
  modify fun s => { s with inPrereg := true }
  repeat
    let q ← modifyGet fun s => (s.preregQueue, { s with preregQueue := #[] })
    if q.isEmpty then break
    -- the first first; those queued meanwhile after the rest
    let first := q[0]!
    modify fun s => { s with preregQueue := q.extract 1 q.size ++ s.preregQueue }
    preRegisterAtom first
  modify fun s => { s with inPrereg := false }

/-- `TheoryPreregistrar::notifySatLiteral` (eager): the atom is preregistered,
and remembered with the level. -/
partial def notifySatLiteral (atom : Node) : EngineM Unit := do
  -- the CNF stream creates the atom's negation with its literal (`newLiteral`)
  let o := (← read).order
  -- (taken out of the state, so that it is updated in place)
  let f ← modifyGet fun s => (s.ee.freshIds, { s with ee := { s.ee with freshIds := {} } })
  modify fun s => { s with ee := { s.ee with freshIds := o.numberFresh f (Node.notNode atom) } }
  -- (`TheoryPreregistrar::notifySatLiteral`: preregistered, then cached; the
  -- literals of a lemma its preregistration sends come first)
  tePreRegister atom
  modify fun s => { s with satLiterals := s.satLiterals.push (atom, s.level) }

/-- Give a lemma (rewritten, as cvc5's `TheoryPreprocessor` does), or the
negation of a conflict's explanation, to the CNF stream. -/
partial def satLemma (lem : Node) (isConflict : Bool) (kind : Option Pending) (proof : Uf.EE.PCM (Option EqProof) := pure none) :
    EngineM Unit := do
  let c ← read
  if isConflict then
    let conf := match lem with
      | .app (.kind .AND) cs => cs
      | l => #[l]
    -- (the literals of a conflict of a theory that explains by the central
    -- equality engine are those of the equality engine)
    let ofEE := match kind with
      | some (.constants ..) | some (.dt ..) | some (.sets ..) | some (.strings ..) | some (.distinct ..) => true
      | _ => false
    let (exp, steps) ← explainAllSteps conf true true (ofEE := ofEE)
    -- its certificate, from the literals of the clause only, and the literals
    -- the linear solver explained
    let ee := (← get).ee
    let ints := (steps.filter (·.arith)).map (·.lit)
    let lits := exp ++ ints
    let refute (ee : Uf.EE.EqualityEngine) (lits : Array Node) : Uf.EE.PCM (Except String (Array Node × EqProof)) := match kind with
      | some (.constants a b) => Uf.EE.conflictOfConstants ee lits a b
      | some (.dt cf) => Uf.EE.conflictOfDt ee lits cf
      | some (.sets id conf) => Uf.EE.conflictOfSets ee lits id conf
      | some (.strings id ps) => Uf.EE.conflictOfStrings ee lits id ps
      | some (.distinct a b d) => Uf.EE.conflictOfDistinct ee lits a b d
      | _ => pure (.error "not a conflict of the equality engine")
    let cert := (← withPCache (refute ee lits)).toOption
    let src ← match kind with
      | some (.arith p) =>
        if let some q := complementary exp then newSatSource (.theory (some (exp, q)))
        else if steps.isEmpty then newSatSource (.arith fun _ => some (exp, p))
        else
          -- the certificate refutes the conflict's literals, which the steps
          -- give from those of the clause
          let A := conf.filter (· != Node.mkTrue)
          let main := match complementary A with
            | some q => SatProof.Just.theory A q
            | none => .arith A p
          newSatSource (.derived (#[(A.map negate, some main)] ++ (← stepClauses exp steps)))
      | _ =>
        let full ← if cert.isSome then pure none else derivedClauses conf true refute (ofEE := ofEE)
        if let some (exp', cs) := full then
          newSatSource (if exp' == exp then .derived cs else .theory none)
        else if ints.isEmpty then newSatSource (.theory cert)
        else
          let main := match cert with
            | some (A, q) => (A.map negate, some (.theory A q))
            | none => (lits.map negate, none)
          newSatSource (.derived (#[main] ++ (← stepClauses exp (steps.filter (·.arith)))))
    let lbl := ((← get).lemmaIds.get? ⟨lem⟩).getD "a theory conflict"
    modifyInPlace fun s => { s with srcLabels := s.srcLabels.insert src lbl }
    withCnf (Cnf.convertAndAssert (cnfHostWith notifySatLiteral c) (Uf.EE.mkAnd exp) false (negated := true) src)
    -- (`PropEngine::assertLemmasInternal` notifies the decision engine)
    modifyInPlace fun s => { s with decisionQueue := s.decisionQueue.push (Node.notNode (Uf.EE.mkAnd exp)) }
  else
    -- (before its nodes are numbered, so that the numbers are found by the copies
    -- that the engine has)
    let lem ← internC lem
    let lem₀ := lem
    let ceGuard := match kind with | some (.quant _ g) => g | _ => none
    -- The guard gets a SAT literal before the counterexample body is sent.
    if let some g := ceGuard then withCnf (Cnf.ensureLiteral (cnfHostWith notifySatLiteral c) g)
    -- the lemma's nodes are created before its rewrite (cvc5's node ids)
    let order ← withEE (Uf.EE.numbered lem)
    -- cvc5 already has the registered quantifier in its rewrite cache.
    -- Rewriting it with the current node order can create another SAT atom.
    let isSplit := match kind with | some (.quant (some _) _) => true | _ => false
    let isQuant := match kind with | some (.quant ..) => true | _ => false
    if let some (.quant (some q) _) := kind then
      MonadRwCache.modifyGetRw fun k => let ⟨map, memo⟩ := k; ((), ⟨map, memo.insert ⟨q⟩ (Rw.id q)⟩)
    let r ← rewriteCertAt lem order c.strictUserPatterns
    -- (the rewrite in the solver's node order, which the default order, that of
    -- `LemmaProof.forFormula`, may not give)
    let ordered := if isQuant || r.1 == lem then none else some (r.1, EqProof.ofRw r)
    let (lem, splitRewrite) := (r.1, if !isSplit || r.1 == lem then none else some (EqProof.ofRw r))
    let ids := (← get).ee.nodeIds
    let lem := if c.cvc5Order && !isQuant then
      orientEqs ids lem c.declOrder else lem
    -- `TheoryPreprocessor::preprocessLemma`, when the lemma has term formulas
    -- (not for arithmetic's, which have none)
    let isArith := match kind with | some (.arith _) | some .arithClause => true | _ => false
    -- (the instances of quantifiers may have arithmetic operators to eliminate)
    let (lemF, skLems, tppProof) ← if !isArith && (hasTermFormula lem ||
        (isQuant && hasArithOperator lem) || (c.eagerArithBvConv && hasBvConversion lem)) then
      lemmaPreprocess lem
      else pure (lem, #[], none)
    let lemF ← internC lemF
    let skLems ← skLems.mapM fun (F, q) => return (← internC F, q)
    -- the formula's proof, from the lemma's
    let litsOf (l : Node) : Array Node := match l with
      | .app (.kind .OR) cs => cs
      | l => #[l]
    let src ← match kind with
      | some .arithClause =>
        let lits := litsOf lem
        newSatSource (.arith fun _ => (Arith.clauseCert lits).map (lits.map negate, ·))
      | some (.arith p) =>
        -- the clause's literals, whose negations the certificate refutes
        let lits := litsOf lem
        let negated := lits.map negate
        if let some q := complementary negated then newSatSource (.theory (some (negated, q)))
        else if p.check negated then newSatSource (.arith fun _ => some (negated, p))
        else
          -- Try the literals as the theory stated them, and only then in the
          -- theory's rewrite order.
          let original := litsOf lem₀
          let arithOrder := { c.arith.order with fresh := (← get).ee.freshIds }
          let lits₀ ← if p.check (original.map negate) then pure original else do
            let rewritten := litsOf (← rewriteAt lem₀ arithOrder)
            pure (if p.check (rewritten.map negate) then rewritten else lits)
          if lits₀.all lits.contains then newSatSource (.arith fun _ => some (negated, p))
          else
            -- each relates to one of the clause by its rewrite
            let rel := (lits₀.filter (!lits.contains ·)).map fun l₀ =>
              lits.findSome? fun l => rewriteClause l l₀
            let main := (lits₀, some (SatProof.Just.arith (lits₀.map negate) p))
            newSatSource (.derived (#[main] ++ (rel.filterMap id).map fun (d, j) => (d, some j)))
      | some (.distinctModel a b d) =>
        -- the clause of `(not (and E d))`, refuting `E` and `d`
        newSatSource (.theory (Uf.EE.distinctModelCert lemF a b d order))
      | _ =>
        -- through the preprocessing, if any: `(= lem lemF)` by its certified rewrite
        -- (a proof is checked when it is made, but for a quantifier lemma's)
        newSatSource (.lemma do
          return (← proof).bind (fun p => match splitRewrite with
            | some r => some (.trans (.symm r) p)
            | none => LemmaProof.forFormula lem₀ lem p (checked := !isQuant) <|>
                ordered.bind fun (l, r) => LemmaProof.forFormula l lem (.trans (.symm r) p)) |>.bind fun q =>
            if lemF == lem then some (lem, q)
            else tppProof.map fun p => (lemF, .trans (.symm p) q))
    let lbl := ((← get).lemmaIds.get? ⟨lem₀⟩).getD "a theory lemma"
    modifyInPlace fun s => { s with srcLabels := s.srcLabels.insert src lbl }
    withCnf (Cnf.convertAndAssert (cnfHostWith notifySatLiteral c) lemF false (src := src))
    modifyInPlace fun s => { s with decisionQueue := s.decisionQueue.push lemF }
    -- the skolems' lemmas (`assertLemmasInternal`): skolem definitions of the
    -- decision engine, which waits until they are relevant
    for (F, q) in skLems do
      let ssrc ← newSatSource (.lemma (pure (q.map (F, ·))))
      modifyInPlace fun s => { s with srcLabels := s.srcLabels.insert ssrc s!"{lbl} (a skolem's lemma)" }
      withCnf (Cnf.convertAndAssert (cnfHostWith notifySatLiteral c) F false (src := ssrc))
      match skolemOfDefinition F with
      | some k => if c.decision != .internal then modifyInPlace fun s => { s with skDefs := s.skDefs.insert ⟨k⟩ F }
      | none => modifyInPlace fun s => { s with decisionQueue := s.decisionQueue.push F }
    if let some g := ceGuard then
      emit (.phase (← level) g true)
      withCnf (Cnf.preferPhase g true)

/-- `PropEngine::ensureLiteral`: the literal preprocessed
(`getPreprocessedTerm`: term formula removal and the theories' preprocessing,
`lemmaPreprocess`), the lemmas of its skolems asserted
(`THEORY_PP_SKOLEM_LEM`, as `satLemma` asserts a lemma's), and the preprocessed
literal given a SAT literal; it is returned. Without the preprocessing, an
`ite` of the literal would be a term of arithmetic with no definition (and
any value in the model). -/
partial def ensureLiteralPP (n : Node) : EngineM Node := do
  let c ← read
  let (f, skLems, _) ← lemmaPreprocess n
  let f ← internC f
  let skLems ← skLems.mapM fun (F, q) => return (← internC F, q)
  for (F, q) in skLems do
    let ssrc ← newSatSource (.lemma (pure (q.map (F, ·))))
    modify fun s => { s with srcLabels := s.srcLabels.insert ssrc "a skolem's lemma of a literal" }
    withCnf (Cnf.convertAndAssert (cnfHostWith notifySatLiteral c) F false (src := ssrc))
    match skolemOfDefinition F with
    | some k => if c.decision != .internal then modify fun s => { s with skDefs := s.skDefs.insert ⟨k⟩ F }
    | none => modify fun s => { s with decisionQueue := s.decisionQueue.push F }
  withCnf (Cnf.ensureLiteral (cnfHostWith notifySatLiteral c) f)
  return f

/-- The decisions the theory of arrays requested (eager index splitting):
each equality gets a SAT literal, preprocessed (`Valuation::ensureLiteral`),
with the preferred phase `true` (`preferPhase`), and joins the theory's
queue of decision requests. -/
partial def arraysDecisions : EngineM Unit := do
  let c ← read
  let q ← modifyGet fun s =>
    (s.ee.arrays.pendingDecisions, { s with ee := { s.ee with arrays := { s.ee.arrays with pendingDecisions := #[] } } })
  for eq in q do
    -- (rewritten, with cvc5's orientation, as `ensureLiteral` preprocesses it)
    let e ← engineRewrite eq
    let ids := (← get).ee.nodeIds
    let e := if c.cvc5Order then orientEqs ids e c.declOrder else e
    if c.satMode then
      let lit ← ensureLiteralPP e
      emit (.phase (← level) lit true)
      withCnf (Cnf.preferPhase lit true)
      modify fun s => { s with ee := { s.ee with arrays := { s.ee.arrays with decisions := s.ee.arrays.decisions.push lit } } }
    else emit (.phase (← level) e true)

/-- `TheoryEngine::lemma`, after the event: the lemma, preprocessed (rewritten),
goes to the CNF stream, which preregisters its new atoms. -/
partial def flushLemmas : EngineM Unit := do
  arraysDecisions
  if (← read).satMode then
    repeat
      let q ← modifyGet fun s => (s.satLemmaQueue, { s with satLemmaQueue := #[] })
      if q.isEmpty then break
      for (lem, isConflict, kind, proof) in q do satLemma lem isConflict kind proof
    return
  repeat
    let q ← modifyGet fun s => (s.lemmaQueue, { s with lemmaQueue := #[] })
    if q.isEmpty then break
    for lem in q do
      -- cvc5's rewriter orients an equality by node ids, putting the newer
      -- term on the right: approximated by the order in which the equality
      -- engine met the terms (a term it does not have is the newest)
      for atom in formulaAtoms lem #[] do
        if !(← read).cvc5Order then
          preRegister atom
          continue
        let ids := (← get).ee.nodeIds
        let decl := (← read).declOrder
        let ord := (← read).order
        let atom ← match atom with
          | .app (.kind .EQUAL) #[l, r] =>
            if l.typeHint == some .integer || l.typeHint == some .real then rewriteAt atom ord
            else pure (if Uf.EE.ageLt ids r l decl then Node.eqNode r l else atom)
          | _ => rewriteAt atom ord
        preRegister atom

end

/-- The engine as the CNF stream's host. -/
def cnfHost (c : Config) : Cnf.Host (StateT Cnf.State EngineM) := cnfHostWith notifySatLiteral c

end Telos.Solver
