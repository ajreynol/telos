import Telos.Solver.Theory.Arith.Nl.Ext.FlattenMonomialCheck

/-!
# The nonlinear extension

A port of cvc5's `NonlinearExtension` (`src/theory/arith/nl/`) in the
configuration of safe mode: `nl-ext=full` with its default techniques, no
coverings (`nl-cov` is off in safe mode), no ICP, no transcendental functions,
`iand` or `pow2` (excluded by safe mode), no splitting on zero
(`nl-ext-split-zero` is an expert option, off).

The linear solver treats each monomial (a product of variables, cvc5's
`NONLINEAR_MULT`) as a variable of its own. At full effort, when the linear
solver has a model, the extension (`checkFullEffort`) checks that model
against the monomials: it computes the abstract value of each term (its own
value in the linear model) and the concrete one (from the values of its
factors), and for the assertions that are false concretely runs its strategy
(`Strategy::initializeStrategy`), whose steps add lemmas:
- `NL_INIT`: the monomials and their variables (`ExtState::init`), the
  monomial database;
- `NL_MONOMIAL_SIGN`: the sign of a monomial from the signs of its factors
  (`MonomialCheck::checkSign`, `ARITH_NL_SIGN`);
- `NL_MONOMIAL_MAGNITUDE0/1/2`: comparisons of the magnitudes of monomials
  with `1`, with variables and with each other (`checkMagnitude`,
  `ARITH_NL_COMPARISON`);
- `NL_FLATTEN_MON`: monomials equal modulo the equality engine
  (`FlattenMonomialCheck`, `ARITH_NL_FLATTEN_MON`);
- `NL_MONOMIAL_INFER_BOUNDS`: bounds multiplied by the sign of a factor
  (`MonomialBoundsCheck::checkBounds`, `ARITH_NL_INFER_BOUNDS_NT`), and, in
  pure integer logics, tangent planes interleaved;
- then, as a last resort, the waiting lemmas, factoring (`FactoringCheck`,
  `ARITH_NL_FACTOR`), and tangent planes (`TangentPlaneCheck`,
  `ARITH_NL_TANGENT_PLANE`).
The strategy stops at the first `BREAK` after a step that added lemmas. If it
adds none, the model check (`NlModel::checkModel`) tries to repair the model;
if that fails, the answer is incomplete (`unknown`).

Before the strategy, `nl-ext-rewrites` simplifies the monomials whose
factors are constants in the equality engine (`ExtTheory::doInferences`,
`EXTT_SIMPLIFY`); at presolve, `nl-ext-initial-sign-lemmas` sends the lemmas
that a monomial is zero when a factor is (`checkInitialRefine`).

The lemmas of the strategy are buffered (`addPendingLemma`), and cvc5 sends
them at last call (`TheoryArith::needsCheckLastEffort`); those of
`ExtTheory` are sent at once.

**State.** cvc5's `ExtTheory` keeps its terms in the SAT context, and the
lemmas it sent, the terms inactive for good, and the monomials whose initial
lemmas were sent, in the user context; the rest is rebuilt at each check or
kept for good (the monomial and constraint databases, the tangent planes'
points, the factoring skolems).

**Node order.** cvc5 iterates over `std::map<Node, _>` and sorts nodes by
id; telos approximates the ids (`NodeOrder`).

**Random.** The flattening check shuffles with cvc5's generator; telos keeps
a generator of its own for it, seeded as cvc5's (cvc5 shares one with the
other users of `Random::getRandom`).

Untrusted: the lemmas are certified when they are sent
(`Telos/Solver/Theory/Arith/Nl/LemmaProof.lean`), and a `sat` answer by the model check.
The extension is a chain of modules, each importing the one before it, as
cvc5's classes: `Ext/ExtState` (the state and the lemmas), `ExtTheory`,
`Ext/MonomialCheck`, `Ext/MonomialBoundsCheck`, `Ext/TangentPlaneCheck`,
`Ext/FactoringCheck`, `Ext/FlattenMonomialCheck`, then this module: the
strategy (`src/theory/arith/nl/strategy.cpp`) and the check.
-/

namespace Telos.Solver.Arith.Nl

/-! ## The strategy -/

/-- The steps of the strategy, in safe mode. -/
inductive Step where
  | init | sign | mag0 | flatten | mag1 | mag2 | inferBounds | tangentInterleaved
  | flushWaiting | factoring | tangentWaiting | brk
  deriving BEq, Inhabited

/-- `Strategy::initializeStrategy`, for `nl-ext=full` and the defaults. -/
def strategy (pureInt : Bool) : Array Step :=
  #[.init, .brk, .brk, .brk, .sign, .brk, .mag0, .brk, .flatten, .brk, .mag1, .brk, .mag2, .brk,
    .inferBounds] ++ (if pureInt then #[.tangentInterleaved] else #[]) ++
  #[.brk, .brk, .brk, .brk, .flushWaiting, .brk, .factoring, .brk] ++
  (if pureInt then #[] else #[.tangentWaiting]) ++ #[.brk]

/-- `runStrategy`. -/
def runStrategy (assertions falseAsserts xts : Array Node) : NlM Unit := do
  for step in strategy (← read).pureInt do
    match step with
    | .brk => if ← hasPending then return
    | .flushWaiting =>
      modify fun s => { s with pending := s.pending ++ s.waiting, waiting := #[] }
    | .factoring => checkFactoring assertions falseAsserts
    | .init => nlInit xts
    | .flatten => checkFlatten (← get).msVars
    | .inferBounds => checkBounds assertions falseAsserts
    | .mag0 => checkMagnitude .one
    | .mag1 => checkMagnitude .variable
    | .mag2 => checkMagnitude .monomial
    | .sign => checkSign
    | .tangentInterleaved => checkTangentPlanes false
    | .tangentWaiting => checkTangentPlanes true

/-! ## Assertions and the check -/

/-- `BoundInference`: the best lower and upper bounds of the terms of bound
literals, with their literals. -/
structure Bounds where
  lower : Option (Rat × Bool × Node × Node) := none   -- value, strict, bound, origin
  upper : Option (Rat × Bool × Node × Node) := none
  deriving Inhabited

/-- `BoundInference::add` (with `onlyVariables = false`): the literal as a
bound of its term, if it is one. -/
def boundOf (lit : Node) : NlM (Option (Node × Kind × Rat)) := do
  let o := (← read).order
  let tmp ← rw lit
  match tmp with
  | .app (.kind .NOT) #[.app (.kind .EQUAL) _] => return none
  | .const _ => return none
  | _ => pure ()
  let tmp := match tmp with
    | .app (.kind .EQUAL) _ => ((Telos.Arith.normalizeEquality tmp o).map (·.1)).getD tmp
    | t => t
  -- `Comparison::decompose(true)`: `left - right`, its constant moved to the
  -- right, divided by its leading coefficient
  let some cmp := Comparison.parse? tmp | return none
  let rel : Kind := match cmp.kind with
    | .geq => .GEQ | .gt => .GT | .leq => .LEQ | .lt => .LT | .eq => .EQUAL | .distinct => .DISTINCT
  if rel == .DISTINCT then return none
  let p := (Poly.parse cmp.left).sub (Poly.parse cmp.right) o
  let right : Rat := -(((p.terms.find? Poly.isConstantMono).map (·.1)).getD 0)
  let p := p.noConstant
  let lc := p.headCoeff
  if lc == 0 then return none
  let rel := if lc < 0 then reverseKind rel else rel
  let p : Poly := ⟨p.terms.map fun (q, m) => (q / lc, m)⟩
  let lhs := p.node
  let bound := right / lc
  if p.isIntegral then
    match rel with
    | .LEQ => return some (lhs, .LEQ, (bound.floor : Rat))
    | .LT => return some (lhs, .LEQ, ((bound - 1).ceil : Rat))
    | .GT => return some (lhs, .GEQ, ((bound + 1).floor : Rat))
    | .GEQ => return some (lhs, .GEQ, (bound.ceil : Rat))
    | k => return some (lhs, k, (bound.floor : Rat))
  return some (lhs, rel, bound)

/-- `getAssertions`: the facts, with the bound literals replaced by the best
bounds of their terms (`nlRlvAssertBounds`, in quantifier-free logics). -/
def getAssertions : NlM (Array Node) := do
  let ctx ← read
  let mut bounds : Array (Node × Bounds) := #[]
  -- (the position of each term in `bounds`, and the members of `init`: hashed,
  -- not searched for, as there are as many as facts)
  let mut boundIdx : Std.HashMap Key Nat := {}
  let mut init : Array Node := #[]
  let mut initSet : Std.HashSet Key := {}
  let o := ctx.order
  for lit in ctx.facts do
    if !ctx.quantified then
      if let some (lhs, rel, v) ← boundOf lit then
        let i := boundIdx.get? ⟨lhs⟩
        let mut b := (i.map fun i => bounds[i]!.2).getD {}
        let mkB := fun (k : Kind) (val : Rat) => do
          return ← rw (Node.mkNode k #[lhs, mkConstOf lhs val])
        let updLower := fun (b : Bounds) (strict : Bool) => do
          match b.lower with
          | some (lv, _, _, _) =>
            if lv < v then
              let bn ← mkB (if strict then .GT else .GEQ) v
              pure { b with lower := some (v, strict, bn, lit) }
            else if strict && lv == v then
              let bn ← mkB .GT v
              pure { b with lower := some (v, true, bn, lit) }
            else pure b
          | none =>
            let bn ← mkB (if strict then .GT else .GEQ) v
            pure { b with lower := some (v, strict, bn, lit) }
        let updUpper := fun (b : Bounds) (strict : Bool) => do
          match b.upper with
          | some (uv, _, _, _) =>
            if uv > v then
              let bn ← mkB (if strict then .LT else .LEQ) v
              pure { b with upper := some (v, strict, bn, lit) }
            else if strict && uv == v then
              let bn ← mkB .LT v
              pure { b with upper := some (v, true, bn, lit) }
            else pure b
          | none =>
            let bn ← mkB (if strict then .LT else .LEQ) v
            pure { b with upper := some (v, strict, bn, lit) }
        b ← match rel with
          | .LEQ => updUpper b false
          | .LT => updUpper b true
          | .GEQ => updLower b false
          | .GT => updLower b true
          | _ => do let b' ← updLower b false; updUpper b' false
        -- an equality when both bounds meet
        b ← match b.lower, b.upper with
          | some (lv, false, _, lo), some (uv, false, _, uo) =>
            if lv == uv then
              let eq := if lo == uo then lo else Node.eqNode lhs (mkConstOf lhs lv)
              let eq ← liftModel (NlModel.rwAt eq o)
              pure { lower := some (lv, false, eq, lo), upper := some (uv, false, eq, uo) }
            else pure b
          | _, _ => pure b
        match i with
        | some i => bounds := bounds.set! i (lhs, b)
        | none =>
          boundIdx := boundIdx.insert ⟨lhs⟩ bounds.size
          bounds := bounds.push (lhs, b)
        continue
    if !initSet.contains ⟨lit⟩ then
      init := init.push lit
      initSet := initSet.insert ⟨lit⟩
  for (_, b) in bounds do
    if let some (_, _, bn, _) := b.lower then
      if !initSet.contains ⟨bn⟩ then
        init := init.push bn
        initSet := initSet.insert ⟨bn⟩
    if let some (_, _, bn, _) := b.upper then
      if !initSet.contains ⟨bn⟩ then
        init := init.push bn
        initSet := initSet.insert ⟨bn⟩
  -- in the order of the facts (each once), then the others, in their order
  let mut out : Array Node := #[]
  let mut moved : Std.HashSet Key := {}
  for lit in ctx.facts do
    if initSet.contains ⟨lit⟩ && !moved.contains ⟨lit⟩ then
      out := out.push lit
      moved := moved.insert ⟨lit⟩
  return out ++ init.filter fun l => !moved.contains ⟨l⟩

/-- `modelBasedRefinement`: `true` for `sat` (no lemma, the model is
right), `false` for lemmas or an incomplete model. -/
def modelBasedRefinement (termSet : Std.HashSet Key) : NlM Bool := do
  modify fun s => { s with checkCounter := s.checkCounter + 1 }
  let assertions ← getAssertions
  let mut falseAsserts := #[]
  for lit in assertions do
    if (← concValue lit) != Node.mkTrue then falseAsserts := falseAsserts.push lit
  let xts := (← get).terms.filter fun t => termSet.contains ⟨t⟩
  modify fun s => { s with model := s.model.resetCheck }
  let mut complete := true
  if !falseAsserts.isEmpty then
    complete := false
    runStrategy assertions falseAsserts xts
    if (← hasPending) || !(← get).sent.isEmpty then
      modify fun s => { s with waiting := #[] }
      return false
  if !complete then
    if ← liftModel (NlModel.checkModel assertions) then complete := true
    if (← hasPending) || !(← get).sent.isEmpty then
      modify fun s => { s with waiting := #[] }
      return false
  if !complete then
    if !(← get).waiting.isEmpty then
      modify fun s => { s with pending := s.pending ++ s.waiting, waiting := #[] }
      return false
    modify fun s => { s with incomplete := true }
    return false
  modify fun s => { s with waiting := #[] }
  return true

/-- `NonlinearExtension::checkFullEffort`, after `ExtTheory`'s inferences:
the model `vals` (the linear model on the relevant terms `termSet`)
repaired, or lemmas (pending), or an incomplete model. -/
def checkFullEffort (vals : Array (Node × Rat)) (termSet : Std.HashSet Key) :
    NlM (Option (Array (Node × Rat))) := do
  modify fun s => { s with incomplete := false }
  if !(← get).hasNlTerms then return none
  let ctx ← read
  let o := ctx.order
  let valNodes := vals.map fun (n, q) => (n, mkConstOf n q)
  modify fun s => { s with model := { NlModel.reset o valNodes with rewrites := s.model.rewrites } }
  let mut pre : Array (Node × Node) := #[]
  for st in ctx.shared do pre := pre.push (st, ← absValue st)
  let sat ← modelBasedRefinement termSet
  if !sat then return none
  let vals' ← liftModel (NlModel.repair vals)
  let repaired := NlModel.reset o (vals'.map fun (n, q) => (n, mkConstOf n q))
  modify fun s => { s with model := { repaired with rewrites := s.model.rewrites } }
  -- shared terms that the repair made equal must be split on
  let mut post : Array (Node × Array Node) := #[]
  let mut factorsSplit : Std.HashSet Key := {}
  for st in ctx.shared do
    let v ← absValue st
    match post.findIdx? (·.1 == v) with
    | some i => post := post.modify i fun (v, ts) => (v, ts.push st)
    | none => post := post.push (v, #[st])
    if isNlMult st then
      for f in st.getChildren do
        if !(vals'.any (·.1 == f)) && !factorsSplit.contains ⟨f⟩ then
          factorsSplit := factorsSplit.insert ⟨f⟩
          let eq := Node.eqNode f (zeroOf f)
          addPending { id := "ARITH_NL_SHARED_TERM_FACTOR_SPLIT", lem := Node.orNode eq (Node.notNode eq), info := .split eq }
  for (_, ts) in post do
    let mut cv : Option Node := none
    for st in ts do
      let stv := ((pre.find? (·.1 == st)).map (·.2)).getD st
      match cv with
      | none => cv := some stv
      | some c =>
        if stv != c then
          let eq := Node.eqNode st ts[0]!
          addPending { id := "ARITH_NL_SHARED_TERM_SPLIT", lem := Node.orNode eq (Node.notNode eq), info := .split eq }
  return some vals'

/-- `NonlinearExtension::presolve`: the initial sign lemmas of the monomials
preregistered. -/
def presolve : NlM Unit := do
  if (← read).quantified then return
  let ms := (← get).terms.filter isNlMult
  if ms.isEmpty then return
  for m in ms do register m
  checkInitialRefine ms

end Telos.Solver.Arith.Nl
