import Telos.Rewriter.Rewrite
import Telos.Solver.Theory.Quantifiers.Ematching.InstantiationEngine
import Telos.Solver.Theory.Quantifiers.Cegqi.InstStrategyCegqi
import Telos.Solver.Theory.Quantifiers.InstStrategyEnum
import Telos.Solver.Theory.Quantifiers.QuantSplit
import Telos.Solver.Theory.Event

/-!
# The quantifiers engine

A port of cvc5's `QuantifiersEngine` (`src/theory/quantifiers_engine.cpp`) and
`TheoryQuantifiers`, with the modules of conflict-based instantiation and
E-matching (`Telos/Solver/Theory/Quantifiers/Ematching/InstantiationEngine.lean`) (`docs/theory-engine-plan.md`, Stage 10):
- a quantified formula is registered when preregistered or asserted
  (`registerQuantifierInternal`: the information of conflict-based
  instantiation, `QInfo`);
- an asserted negated one is skolemized (`QUANTIFIERS_SKOLEMIZE`,
  `(=> (not q) (not body[k]))` for the skolems `(@quantifiers_skolemize q i)`);
- an asserted one is recorded (`FirstOrderModel::assertQuantifier`);
- `check` at standard, full and last-call effort: the round's reset (the term
  database, the classes by type), then the modules, at each of their efforts
  (`QEFFORT_CONFLICT`, ...), and at last call, the completeness check: no
  module is complete for a quantified formula, so the model is unsound
  (`QUANTIFIERS`), unless the term database's relevant terms grow
  (`shouldRecheck`, `term-db-mode=relevant-all-delay`), in which case another
  check is asked for.

Instantiation is `Telos/Solver/Theory/Quantifiers/Instantiate.lean`.
-/

namespace Telos.Solver.Quantifiers

/-! ## Bounded quantified formulas

The formulas the reductions of strings make (`isBoundedForall`) and, with
`--fmf-bound`, user quantifiers bounded by integer ranges, scalar set
membership, or Boolean types: cvc5's `BoundedIntegers`, `checkOwnership`,
and its model engine (`FullModelChecker`) with them:
at last call, an instance that the model does not make true, the first in the
order of the values. Each non-constant range (the difference of the bounds) has
a decision strategy that makes it small first (`IntRangeDecisionHeuristic`:
`(< r 0)`, `(<= r 0)`, `(<= r 1)`, …, decided true in turn,
`Prop.getNextDecisionRequest`); the ranges with bound variables (cvc5's
proxies, with `QUANTIFIERS_BINT_MIN_NG`) are not ported. -/

/-- The bounds of the variable `v` by the disjunct `d` of a body, whose
negation is assumed: a lower (`true`) or an upper bound. -/
def boundOfDisjunct (v d : Node) : Array (Bool × Node) :=
  let (atom, pol) := match d with
    | .app (.kind .NOT) #[a] => (a, true)
    | a => (a, false)
  match atom with
  | .app (.kind .GEQ) #[a, b] =>
    if a.typeHint != some .integer then #[] else
    -- `p ≥ 0` (`pol`), or `p ≤ -1`
    let p := Telos.Arith.polyOf (Node.mkNode .SUB #[a, b])
    let c := (p.find? (·.1 == [v])).map (·.2)
    let rest := p.filter (·.1 != [v])
    if rest.any (·.1.contains v) then #[] else
    match c with
    | some c =>
      if c == 1 then
        let r := Telos.Arith.Poly.scale rest (-1)
        if pol then #[(true, r.toNode false)]
        else #[(false, (Telos.Arith.Poly.add r (Telos.Arith.Poly.const (-1))).toNode false)]
      else if c == -1 then
        if pol then #[(false, (Telos.Arith.Poly.scale rest 1).toNode false)]
        else #[(true, (Telos.Arith.Poly.add rest (Telos.Arith.Poly.const 1)).toNode false)]
      else #[]
    | none => #[]
  | _ => #[]

/-- The variables of `q` in the order they are found bounded, each with its
bounds; none if one is not. -/
def boundsOf (q : Node) : Option (Array (Node × BoundDomain)) := Id.run do
  let vs := quantVars q
  if vs.isEmpty || !vs.all (fun v => v.typeHint.any Mbqi.scalarType) then return none
  let internal := q.isBoundedForall
  let ds := match quantBody q with
    | .app (.kind .OR) cs => cs
    | b => #[b]
  let mut out : Array (Node × BoundDomain) := #[]
  for _ in vs do
    for v in vs do
      if out.any (·.1 == v) then continue
      let ok (t : Node) : Bool := t.vars.all fun x => !vs.contains x || out.any (·.1 == x)
      if !internal then
        let sets := ds.filterMap fun
          | .app (.kind .NOT) #[.app (.kind .SET_MEMBER) #[x, s]] =>
            if v == x && ok s then some s else none
          | _ => none
        if let some s := sets.back? then
          out := out.push (v, .setMembers s)
          continue
        if v.typeHint == some .boolean then
          out := out.push (v, .boolean)
          continue
      if v.typeHint != some .integer then continue
      let bs := ds.flatMap (boundOfDisjunct v)
      -- (a later literal's bound replaces an earlier one's)
      let lo := (bs.filter fun (l, t) => l && ok t).back?
      let hi := (bs.filter fun (l, t) => !l && ok t).back?
      match lo, hi with
      | some (_, l), some (_, h) => out := out.push (v, .intRange l h)
      | _, _ => pure ()
  return if out.size == vs.size then some out else none

/-- `BoundedIntegers::checkOwnership`, for its decision strategies: the
non-constant ranges `(- u l)` of the variables of a bounded formula, rewritten,
each registered once (`d_rms`). -/
def bintRegister (q : Node) : EM Unit := do
  let c ← ectx
  if !q.isBoundedForall && c.boundedModel.isNone then return
  if c.userPatternsOwn q then return
  let some bs := boundsOf q | return
  modify fun e => { e with bintBounds := e.bintBounds.insert ⟨q⟩ bs }
  for (_, domain) in bs do
    let .intRange l u := domain | continue
    let r ← erw (Node.mkNode .SUB #[u, l])
    if r.isConst || hasBoundVar r then continue
    if (← get).bintRanges.contains r then continue
    modify fun e => { e with bintRanges := e.bintRanges.push r }

/-- `registerQuantifierInternal`: the conflict-based instantiation's
information of `q`. -/
def registerQuantifier (q : Node) : EM Unit := do
  if (← get).st.registered.contains ⟨q⟩ then return
  modify fun e => { e with st := { e.st with registered := e.st.registered.insert ⟨q⟩ } }
  let c ← ectx
  if c.cbqi && !c.userPatternsOwn q then
    let ((qi, fops), _) ← runM {} (mkQInfo q)
    modify fun e => { e with
      qinfo := e.qinfo.insert ⟨q⟩ qi,
      funcRelDom := fops.foldl (fun m f =>
        let qs := (m.get? ⟨f⟩).getD #[]
        if qs.contains q then m else m.insert ⟨f⟩ (qs.push q)) e.funcRelDom }
  dsplitRegister q
  bintRegister q
  -- (E-matching's registration: the triggers of the user patterns)
  ematchRegister q

/-- `preRegisterQuantifier`: the literals to be decided true first, once the
lemmas are sent. -/
def preRegister (q : Node) : EM (Array Node) := do
  if (← get).st.preregistered.contains ⟨q⟩ then return #[]
  modify fun e => { e with st := { e.st with preregistered := e.st.preregistered.insert ⟨q⟩ } }
  if ← reduceQuantifier q then return #[]
  registerQuantifier q
  cegqiPreRegister q

/-- The skolems of `q` (`getSkolemConstants`). -/
def skolemsOf (q : Node) : Array Node :=
  (quantVars q).mapIdx fun i _ => QuantLemma.skolemAt q i

/-- `assertQuantifier`: a negated formula is skolemized once (user context); an
asserted one registered and recorded. -/
def assertQuantifier (q : Node) (pol : Bool) : EM Unit := do
  if ← reduceQuantifier q then return
  if !pol then
    if (← get).st.skolemized.contains ⟨q⟩ then return
    modify fun e => { e with st := { e.st with skolemized := e.st.skolemized.insert ⟨q⟩ } }
    let ks := skolemsOf q
    modifyThe Out fun o => { o with skolems := o.skolems ++ ks }
    let body := substitute (quantVars q) ks (quantBody q)
    let lem := Node.mkNode .IMPLIES #[Node.notNode q, Node.notNode body]
    let _ ← emitLemma { id := "QUANTIFIERS_SKOLEMIZE", lem, skolemize := some q }
    return
  registerQuantifier q
  -- (logged first, as in `addTerm`: `e.st` used again after `log` would share
  -- the trail and the formulas asserted, which the updates would then copy)
  modify fun e =>
    let st := e.st
    let e := { e with st := default }
    let st := st.log .asserted
    { e with st := { st with asserted := st.asserted.push q } }

/-! ## Conflict-based instantiation -/

/-- `checkQuantifiedFormula`: the instances found, at the effort, added; whether
one was (for the conflict effort, it stops the round). -/
def checkQuantifiedFormula (rd : Round) (q : Node) (eqcs : Std.HashMap (Option TypeNode) (Array Node))
    (conflictEffort : Bool) : EM (Nat × Round × Array Node) := do
  let some qi := (← get).qinfo.get? ⟨q⟩ | return (0, rd, #[])
  if !qi.valid then return (0, rd, #[])
  let nv := qi.numVars
  let d0 : QDyn := { match_ := Array.replicate nv none, matchTerm := Array.replicate nv none,
                     instMatch := Array.replicate qi.nvars none,
                     mg := Array.replicate qi.mgs.size {} }
  let env : QEnv := { qi, eqcs, conflictEffort }
  -- `QuantInfo::reset_round`
  let resetRound : QM Bool := do
    if !(← mgResetRound qi.root) then return false
    for (_, g) in qi.varMg do
      if !(← mgResetRound g) then return false
    mgReset qi.root false
    return true
  let ((ok, qs), rd) ← runM rd ((resetRound.run env).run { d := d0 })
  if !ok then return (0, rd, qs.irrFunc)
  let mut qs := qs
  let mut rd := rd
  let mut added := 0
  repeat
    let ((next, qs'), rd') ← runM rd (((getNextMatch qi.root).run env).run qs)
    qs := qs'
    rd := rd'
    if !next then break
    let ((spur, qs'), rd') ← runM rd ((isMatchSpurious.run env).run qs)
    qs := qs'
    rd := rd'
    if spur then continue
    let (((complete, assigned), qs'), rd') ← runM rd (((completeMatch #[]).run env).run qs)
    qs := qs'
    rd := rd'
    if !complete then continue
    let ((terms, qs'), rd') ← runM rd ((getMatch.run env).run qs)
    qs := qs'
    rd := rd'
    let ((tcs, qs'), rd') ← runM rd (((isTConstraintSpurious terms).run env).run qs)
    qs := qs'
    rd := rd'
    if !tcs then
      let id := if conflictEffort then "QUANTIFIERS_INST_CBQI_CONFLICT" else "QUANTIFIERS_INST_CBQI_PROP"
      let (ok, rd') ← addInstantiation rd q terms id
      rd := rd'
      if !ok then return (added, rd, qs.irrFunc)
      added := added + 1
      if conflictEffort then
        markRelevant q
        modify fun e => { e with st := { (e.st.log .conflictInst) with conflictInst := true } }
        return (added, rd, qs.irrFunc)
      else markRelevant q
    let ((_, qs'), rd') ← runM rd (((revertMatch assigned).run env).run qs)
    qs := qs'
    rd := rd'
  return (added, rd, qs.irrFunc)

/-- `QuantConflictFind::check` at the conflict effort of the modules: the
asserted formulas, at the conflict effort, then at that of propagations. -/
def qcfCheck (rd : Round) : EM Round := do
  if (← get).st.conflictInst then return rd
  let c ← (read : ReaderT Ctx Id Ctx)
  -- `reset_round`: the classes, by type, of the relevant terms
  let (hasTerms, rd) ← runM rd (c.reps.get.mapM hasTermCurrent)
  let mut eqcs : Std.HashMap (Option TypeNode) (Array Node) := {}
  for (r, h) in c.reps.get.zip hasTerms do
    if h then eqcs := eqcs.alter r.typeHint fun l => some ((l.getD #[]).push r)
  let mut rd := rd
  let quants ← orderedAsserted
  for conflictEffort in [true, false] do
    let mut irrQuant : Std.HashSet Key := {}
    let mut added := 0
    for q in quants do
      if irrQuant.contains ⟨q⟩ then continue
      let (a, rd', irr) ← checkQuantifiedFormula rd q eqcs conflictEffort
      rd := rd'
      added := added + a
      for f in irr do
        for q' in ((← get).funcRelDom.get? ⟨f⟩).getD #[] do irrQuant := irrQuant.insert ⟨q'⟩
      if (← get).st.conflictInst || rd.inConflict then break
    if added > 0 || rd.inConflict then break
  return rd

/-- The most values of a variable that are enumerated. -/
def rangeLimit : Int := 100000

/-- `FullModelChecker::exhaustiveInstantiate` of a bounded formula: the number
of instances added (at most one), and whether all were considered. -/
partial def exhaustiveInstantiate (rd : Round) (q : Node) (bs : Array (Node × BoundDomain)) :
    EM (Nat × Bool × Round) := do
  let c ← ectx
  let vs := quantVars q
  let candidate := if q.isBoundedForall then none else c.boundedModel
  let valueInt (t : Node) : Option Int := match candidate with
    | some M => match M.get.eval t with
      | some (.int i) => some i
      | _ => none
    | none => c.modelInt t
  let valueBool (t : Node) : Option Bool := match candidate with
    | some M => match M.get.eval t with
      | some (.bool b) => some b
      | _ => none
    | none => c.modelBool t
  let rec go (rd : Round) (i : Nat) (asg : Array (Node × Node)) : EM (Nat × Bool × Round) := do
    let subst (t : Node) : Node := substitute (asg.map (·.1)) (asg.map (·.2)) t
    if h : i < bs.size then
      let (v, domain) := bs[i]
      let some (size, termAt) := (do
        match domain with
        | .boolean =>
          some (2, fun j => some (Node.mkBool (j != 0)))
        | .intRange l u =>
          let lower := subst l
          let lv ← valueInt lower
          let uv ← valueInt (subst u)
          if uv - lv > rangeLimit then none else
            -- Use the model to count the values. Symbolic instances continue
            -- to apply when the model's lower bound changes.
            some ((uv - lv + 1).toNat, fun j => some <|
              if candidate.isNone then .const (.integer (lv + (j : Int)))
              else if j == 0 then c.rewrite lower
              else c.rewrite (Node.mkNode .ADD #[lower, .const (.integer j)]))
        | .setMembers s =>
          let set := subst s
          let M ← candidate
          let value ← M.get.eval set
          let T ← v.typeHint
          if !value.isSet || !Model.matchesSort value (.set T) then none else
            let elems := (Model.dedupVals value.elems).toArray
            if elems.size == 1 && elems[0]!.isPrim then
              some (1, fun _ => some (c.rewrite (Node.mkNode .SET_CHOOSE #[set])))
            else
              let members := (c.factsOf .THEORY_SETS).filterMap fun
                | .app (.kind .SET_MEMBER) #[x, a] => if c.areEqual a set then some x else none
                | _ => none
              let terms := members.filterMap fun x => (M.get.eval x).map (x, ·)
              some (elems.size, fun j => do
                let e ← elems[j]?
                ((terms.find? (fun (_, w) => e.veq w)).map (·.1)).orElse (fun _ => Mbqi.scalarNode e))
        : Option (Nat × (Nat → Option Node))) | return (0, false, rd)
      let mut rd := rd
      let mut complete := true
      for j in [0:size] do
        let some t := termAt j | return (0, false, rd)
        let (n, ok, rd') ← go rd (i + 1) (asg.push (v, t))
        rd := rd'
        complete := complete && ok
        if n > 0 then return (n, complete, rd)
      return (0, complete, rd)
    else
      let terms := vs.map fun v => ((asg.find? (·.1 == v)).map (·.2)).getD v
      if valueBool (substitute vs terms (quantBody q)) == some true then return (0, true, rd)
      let (ok, rd) ← addInstantiation rd q terms "QUANTIFIERS_INST_FMF_FMC_EXH"
      return (if ok then 1 else 0, ok || candidate.isNone, rd)
  go rd 0 #[]

private def finiteCounterexamples (M : Model) (reps : Array (Node × MVal))
    (body : Node) (vars : List Node) (env : Model.Env) (terms : Array Node)
    (tryInst : Array Node → StateT Round EM Bool) : StateT Round EM Bool := do
  match vars with
  | [] =>
    if M.evalFinite env Model.fuel body == some (.bool false) then tryInst terms else pure false
  | .boundVar x T :: tail =>
    let values : Array (Node × MVal) := match T with
      | .boolean => #[(Node.mkFalse, .bool false), (Node.mkTrue, .bool true)]
      | .sort s =>
        let vals := reps.filter fun (_, v) => match v with | .uval i _ => i == s | _ => false
        if vals.isEmpty then #[(.var s!"@ground_term.{T.toSmtLib}" T, .uval s 0)] else vals
      | _ => #[]
    for (term, v) in values do
      if ← finiteCounterexamples M reps body tail ((x, T, v) :: env)
          (terms.push term) tryInst then return true
    return false
  | _ :: _ => return false

/-- `ModelEngine::check`: check candidate finite domains and bounded integer
ranges, adding a quantifier instance when its body is false in the model. -/
def modelEngineCheck (rd : Round) : EM (Bool × Round) := do
  let mut rd := rd
  let mut complete := true
  let en ← get
  let c ← ectx
  for q in ← allOrderedAsserted do
    if en.inactiveQuants.contains ⟨q⟩ then continue
    if c.userPatternsOwn q then
      complete := false
      continue
    if let some check := c.mbqi then
      match check q with
      | .valid => continue
      | .instanceAt terms =>
        let (added, rd') ← addInstantiation rd q terms "QUANTIFIERS_INST_MBQI"
        rd := rd'
        complete := false
        if added then break
      | .unknown => pure ()
    if let some fmf := c.finiteModel then
      let (model, reps) := fmf.get
      match model.evalFinite [] Model.fuel q with
      | some (.bool true) => continue
      | some (.bool false) =>
        let (added, rd') ← (finiteCounterexamples model reps (quantBody q) (quantVars q).toList [] #[]
          fun terms => do
            let (added, rd') ← liftM (addInstantiation (← getThe Round) q terms "QUANTIFIERS_INST_FMF_EXH")
            set rd'
            return added).run rd
        rd := rd'
        complete := false
        if added then break
        continue
      | _ => pure ()
    -- (complete for those it owns, if each got an instance)
    if en.doCbqi.get? ⟨q⟩ == some true then
      if en.cegIncomplete then complete := false
      continue
    if en.dsplit.added.contains ⟨q⟩ then continue
    let some bs := en.bintBounds.get? ⟨q⟩ | do
      complete := false
      continue
    let (_, ok, rd') ← exhaustiveInstantiate rd q bs
    rd := rd'
    if !ok then complete := false
  return (complete, rd)

/-! ## The check -/

/-- `QuantifiersEngine::check`, at the effort `e`; `needCheck` is the theory
engine's (`Valuation::needCheck`), `allTerms` the terms of the equality
engine (for `shouldRecheck`). With `modelFailed`, no model can be built, and the
modules stop where one of them needs it (`needsModel`). -/
def check (e : Effort) (needCheck : Bool) (allTerms : Array Node) (modelFailed : Bool := false) : EM Unit := do
  let en ← get
  let st := en.st
  let mut unsound := false
  let anyAsserted := !st.asserted.isEmpty
  -- the modules that need a check: conflict-based instantiation, at full effort
  let c ← ectx
  let qcfNeeds := anyAsserted && !st.conflictInst && e == .full && c.cbqi
  -- E-matching (`getInstWhenNeedsCheck`, `inst-when=full-last-call`, with
  -- `d_instWhenPhase` 3)
  let emNeeds := c.finiteModel.isNone && anyAsserted &&
    ((e == .full && st.ierCounter % 3 != 0 && !c.instLastCallOnly) || e == .lastCall)
  let splitNeeds := e != .standard && !en.dsplit.candidates.isEmpty
  let needs := anyAsserted && (e == .lastCall || qcfNeeds || emNeeds || splitNeeds)
  if needs then
    -- the utilities' reset (the term database, at full effort and last call)
    let (_, rd) ← runM {} (if e != .standard then resetTermDb else pure ())
    let mut rd := rd
    -- the modules' `reset_round` (at the standard effort, those that need a
    -- check)
    if e != .standard || emNeeds then rd ← ematchResetRound rd
    if e != .standard then cegqiReset
    -- the modules' efforts: conflict, standard, model, last call
    let lemmasBefore := (← getThe Out).lemmas.size
    let needsModel ← if modelFailed then
        (if c.cegqi && (← st.asserted.anyM doCbqi) then pure 1 else pure 2)
      else pure 4
    for qe in [0, 1, 2, 3] do
      if qe == needsModel then break
      if qe == 0 && qcfNeeds then rd ← qcfCheck rd
      if qe == 0 && splitNeeds && !rd.inConflict then dsplitCheck
      if qe == 1 && emNeeds && !rd.inConflict then rd ← ematchCheck rd (e == .lastCall)
      if qe == 1 && e == .lastCall && c.cegqi && !rd.inConflict then rd ← cegqiCheck rd
      if qe == 3 && e == .lastCall && c.enumInst && !rd.inConflict then rd ← enumCheck rd needCheck
      let mut complete := false
      if qe == 2 && e == .lastCall then
        let (ok, rd') ← modelEngineCheck rd
        rd := rd'
        complete := ok
      for l in rd.pending do let _ ← emitLemma l
      rd := { rd with pending := #[] }
      if (← getThe Out).lemmas.size > lemmasBefore || rd.inConflict then break
      if qe == 0 then
        -- `incrementInstRoundCounters`
        if e == .full then
          let st := (← get).st
          if st.ierCounterLastLc != st.ierCounterLc || st.ierCounter % 3 != 0 then
            modify fun en => { en with st := { en.st with ierCounter := en.st.ierCounter + 1,
                                                          ierCounterLastLc := en.st.ierCounterLc } }
        else if e == .lastCall then
          modify fun en => { en with st := { en.st with ierCounterLc := en.st.ierCounterLc + 1 } }
      else if qe == 2 && e == .lastCall then
        -- no module is complete for an asserted formula, but for the bounded;
        -- if one is not, the modules of the last call effort run
        unsound := !complete
        if complete then break
  else
    if e == .full then
      let st := (← get).st
      if st.ierCounterLastLc != st.ierCounterLc || st.ierCounter % 3 != 0 then
        modify fun en => { en with st := { en.st with ierCounter := en.st.ierCounter + 1,
                                                      ierCounterLastLc := en.st.ierCounterLc } }
    else if e == .lastCall then
      modify fun en => { en with st := { en.st with ierCounterLc := en.st.ierCounterLc + 1 } }
  if e == .lastCall && !needCheck && (← getThe Out).lemmas.isEmpty then
    if unsound then
      -- `shouldRecheck`: the terms of the engine not relevant yet become so
      let (hs, _) ← runM {} (allTerms.mapM hasTermCurrent)
      let recheck := hs.any (!·)
      if recheck then
        let _ ← runM {} (setHasTerms allTerms)
        modifyThe Out fun o => { o with markUsed := true }
      else modifyThe Out fun o => { o with modelUnsound := true }

end Telos.Solver.Quantifiers
