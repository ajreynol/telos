import Telos.Solver.Theory.Backtrack

/-!
# Explanations

cvc5's `TheoryEngine::getExplanation`: the explanation of a propagated literal,
as the assumptions the SAT solver asserted, each step recorded with its
justification (`explainAllSteps`), and the clauses that these steps add to the
SAT proof (`derivedClauses`).
-/

namespace Telos.Solver

/-- A literal that `explainAllSteps` explained other than as a literal of the
SAT solver: by the linear solver (`arith`, with the certificate of the
explanation), or by the equality engine. -/
structure ExplainStep where
  lit : Node
  exp : Array Node
  arith : Bool
  cert : Option LinCert := none
  deriving Inhabited

/-- A literal that `explainAllSteps` is to explain. -/
structure ToExplain where
  lit : Node
  /-- It is one of those given, or of an explanation of the linear solver. -/
  top : Bool
  /-- It is a literal of the equality engine. -/
  inEE : Bool
  /-- The time when the literal it explains was propagated: literals the SAT
  solver asserted later are no reasons (`NodeTheoryPair::d_timestamp`). -/
  before : Nat
  deriving Inhabited

/-- The explanation of literals as literals the SAT solver asserted: each
literal that it did not assert (all of them, with `all`; else all but the
first) is explained by the equality engine, in turn, until all are;
conjunctions are split, and `true` dropped (`TheoryEngine::getExplanation`).
With `record`, also the steps: each literal the linear solver explained, and
each literal the equality engine explained that is one of `lits` or of a linear
solver's explanation (the others are below an explanation of the equality
engine, which proves them from the literals of the SAT solver); with
`recordAll`, those too. The literals `late` are explained although the SAT
solver asserted them: it did so after the literal to explain
(`TheoryEngine::d_propagationMap` has a timestamp for this). With `ofEE`, `lits`
are literals of the equality engine, as those of its explanations are: one that
arithmetic gave it (`givenByArith`) is explained by arithmetic, although the SAT
solver asserted it after, and so are the reasons that the SAT solver asserted
after. -/
def explainAllSteps (lits : Array Node) (all : Bool) (record : Bool) (recordAll : Bool := false)
    (late : Array Node := #[]) (ofEE : Bool := false) :
    EngineM (Array Node × Array ExplainStep) := do
  let asg := (← get).assignment
  let fromSat (l : Node) : Bool :=
    let (a, p) := atomOf l
    asg.get? ⟨a⟩ == some p
  let mut out : Array Node := #[]
  let mut steps : Array ExplainStep := #[]
  let now := (← get).asserted.size
  let mut todo : Array ToExplain := lits.map (⟨·, true, ofEE, now⟩)
  if !all then
    -- (the literal to explain was propagated to the SAT solver)
    if let some l := lits[0]? then
      if let some (_, t) := (← get).propagator.get? ⟨l⟩ then todo := todo.set! 0 ⟨l, true, ofEE, t⟩
  -- (a literal is explained again for an earlier time)
  let mut seen : Std.HashMap Key Nat := {}
  let mut i := 0
  while i < todo.size do
    let ⟨l, top, inEE, before⟩ := todo[i]!
    let forced := !all && i == 0
    i := i + 1
    if let some t := seen.get? ⟨l⟩ then if t ≤ before then continue
    seen := seen.insert ⟨l⟩ before
    if l == Node.mkTrue || l == Node.notNode Node.mkFalse then continue
    let c ← read
    -- (a shared literal that the equality engine asserted to arithmetic is
    -- the equality engine's: `d_propagationMap` has it from THEORY_BUILTIN,
    -- even if it became a literal of the SAT solver after, which is then
    -- assigned after what arithmetic propagated from it)
    let sa := (← get).sharedArith
    let shared := c.arithSolver && sa.contains ⟨l⟩
    let given := (← get).givenByArith.get? ⟨l⟩
    let ofArith := inEE && c.arithSolver && given.any (· ≤ before)
    let late := late.contains l || before < now &&
      ((← get).markedBuiltin.get? (if inEE then ⟨l⟩ else markKey (c.theoryOf (atomOf l).1) l)).any (· > before)
    if !forced && !shared && !ofArith && fromSat l && !late then
      if !out.contains l then out := out.push l
      continue
    match l with
    | .app (.kind .AND) cs => todo := todo ++ cs.map (⟨·, top, inEE, before⟩)
    | _ =>
      -- (by the theory that propagated it, `d_propagationMap`; else by the
      -- theory of its atom)
      let byArith := match (← get).propagator.get? ⟨l⟩ with
        | some (T, _) => T == .THEORY_ARITH
        | none => c.theoryOf (atomOf l).1 == .THEORY_ARITH
      -- (the literal to explain, if arithmetic propagated it, is arithmetic's,
      -- though the equality engine shared it back after)
      let mine := forced && ((← get).propagator.get? ⟨l⟩).any (·.1 == .THEORY_ARITH)
      let arithExp ← if c.arithSolver && (ofArith || byArith && (mine || !shared)) then withArith (Arith.explain l)
        else pure #[]
      -- (a literal arithmetic has no explanation of, such as one it does not
      -- know, is the equality engine's)
      if !arithExp.isEmpty then
        -- `TheoryArith::explain`
        let e := arithExp
        if record && !forced then
          steps := steps.push { lit := l, exp := e, arith := true, cert := ← withArith (Arith.explainCert l) }
        let before := if ofArith then given.getD before else before
        todo := todo ++ e.map (⟨·, true, false, before⟩)
      else
        let (exp, _) ← runEE (Uf.EE.explainLit l)
        -- (a shared literal that the SAT solver asserted to the equality
        -- engine is its own explanation there: the SAT solver's literal)
        if shared && exp.contains l && fromSat l then
          if !out.contains l then out := out.push l
          continue
        -- (one that arithmetic propagated to the equality engine, which shared
        -- it back, is its own explanation there too: arithmetic's)
        if exp.contains l && c.arithSolver then
          let e ← withArith (Arith.explain l)
          if !e.isEmpty && !e.contains l then
            if record && !forced then
              steps := steps.push { lit := l, exp := e, arith := true, cert := ← withArith (Arith.explainCert l) }
            todo := todo ++ e.map (⟨·, true, false, before⟩)
            continue
        -- (a late literal with no other explanation stays)
        if late && exp.contains l then
          if !out.contains l then out := out.push l
          continue
        if record && !forced && (top || recordAll) then steps := steps.push { lit := l, exp, arith := false }
        todo := todo ++ exp.map (⟨·, false, true, before⟩)
  return (out, steps)

def explainAll (lits : Array Node) (all : Bool) : EngineM (Array Node) :=
  return (← explainAllSteps lits all false).1

/-- The clause `[lit, ¬lit₀]`, for literals whose atoms have the same rewrite
(with the same polarity), or where the negation of one atom has the rewrite of
the other (with opposite polarities: the arithmetic rewriter turns
`(not (>= t c))` over the integers into an atom), with its certificate: the
refutation of `¬lit` and `lit₀`. It relates a literal of a lemma as a theory
stated it (`lit₀`) to the literal of its rewrite (`lit`). -/
def rewriteClause (lit lit₀ : Node) : Option (Array Node × SatProof.Just) :=
  let (a, pos) := atomOf lit
  let (a₀, pos₀) := atomOf lit₀
  -- `(l, true)` from the assumption `i`, the literal `l`
  let isTrue (i : Nat) (l : Node) : EqProof := match l with
    | .app (.kind .EQUAL) #[_, _] => .eqTrue (.assume i)
    | _ => .assume i
  let A := #[negate lit, lit₀]
  if pos != pos₀ then
    -- `(not a)` and `a₀` have the same rewrite
    let na := Node.notNode a
    if Telos.rewrite na != Telos.rewrite a₀ then none else
    let same : EqProof := .trans (.rw na) (.symm (.rw a₀))
    -- `(not a)` is `true` (`a` is `false`, assumption 0) or `false` (`a` is
    -- `true`); `a₀` the opposite (assumption 1)
    let q : EqProof := if pos then
        let naTrue : EqProof := .trans (.cong na #[some (.assume 0)]) (.rw (Node.notNode Node.mkFalse))
        .trans (.symm naTrue) (.trans same (.assume 1))
      else
        let naFalse : EqProof := .trans (.cong na #[some (isTrue 0 a)]) (.rw (Node.notNode Node.mkTrue))
        .trans (.symm (isTrue 1 a₀)) (.trans (.symm same) naFalse)
    some (#[lit, negate lit₀], .theory A q)
  else
  if Telos.rewrite a != Telos.rewrite a₀ then none else
  let same : EqProof := .trans (.rw a) (.symm (.rw a₀))
  -- (`(a, false)` and `(a₀, true)`, or `(a, true)` and `(a₀, false)`)
  let q : EqProof := if pos then .trans (.symm (.trans same (isTrue 1 a₀))) (.assume 0)
    else .trans (.symm (isTrue 0 a)) (.trans same (.assume 1))
  -- (not checked here: the certificate is checked with the refutation that
  -- uses the clause, `SatProof.Cert.check`; checking it now ran Logos on both
  -- rewrites for every such clause, most of which no refutation uses)
  some (#[lit, negate lit₀], .theory A q)

/-- The steps of an explanation that a certificate over the literals of the SAT
solver and those the linear solver explained needs: the linear solver's, and the
equality engine's for the literals of these (a shared equality that the equality
engine gave to arithmetic, which is no literal of the clause). -/
def neededSteps (steps : Array ExplainStep) : Array ExplainStep :=
  let ariths := steps.filter (·.arith)
  if ariths.size == steps.size then steps else
  steps.filter fun st => st.arith || ariths.any (·.exp.contains st.lit)

/-- The clauses of the steps of an explanation (`explainAllSteps`) whose
literals of the SAT solver are `out`, with their certificates: for a literal
the linear solver explained, its explanation and the literal; for one the
equality engine explained, the literal from that explanation, or else from
`out` and the literals the linear solver explained (from the literals of the
clause only). The latter may name a literal that the step itself serves to
explain, which gives no unit propagation. With them, the clause
of a certificate over the literals explained gives the clause over `out` by
unit propagation. -/
def stepClauses (out : Array Node) (steps : Array ExplainStep) :
    EngineM (Array (Array Node × Option SatProof.Just)) := do
  let ints := (steps.filter (·.arith)).map (·.lit)
  let ee := (← get).ee
  -- (a literal explained by itself gives a tautology, which is not needed)
  let steps := steps.filter fun st => !st.exp.contains st.lit
  withPCache <| steps.mapIdxM fun i st => do
    if st.arith then
      return ((st.exp.map negate).push st.lit, st.cert.map (.arith (st.exp.push (negate st.lit))))
    else
      let prove (E : Array Node) := Uf.EE.conflictOfPropagation ee (E.push (negate st.lit)) E st.lit (negate st.lit) true
      -- from the equality engine's own explanation, if later steps explain its
      -- literals (so that no steps explain each other)
      let known := out ++ (steps.extract (i + 1) steps.size).map (·.lit)
      let E := (st.exp.flatMap fun l => match l with
        | .app (.kind .AND) cs => cs
        | l => #[l]).filter (· != Node.mkTrue)
      if E.all known.contains then
        if let .ok (A, q) ← prove E then return (A.map negate, some (.theory A q))
      match ← prove ((out ++ ints).filter (· != st.lit)) with
      | .ok (A, q) => return (A.map negate, some (.theory A q))
      | .error _ => return ((E.map negate).push st.lit, none)

/-- The conflict of the literals `lits`, refuted by the equality engine from the
literals that its explanation reached (`explainAllSteps`, each recorded), as
clauses (`BaseTag.derived`): when the literals of the SAT solver alone do not
give the refutation `refute` (an equality of the graph was asserted for a
literal that the engine had propagated itself). -/
def derivedClauses (lits : Array Node) (all : Bool)
    (refute : Uf.EE.EqualityEngine → Array Node → Uf.EE.PCM (Except String (Array Node × EqProof)))
    (late : Array Node := #[]) (ofEE : Bool := false) :
    EngineM (Option (Array Node × Array (Array Node × Option SatProof.Just))) := do
  let (exp, steps) ← explainAllSteps lits all true true late ofEE
  let ee := (← get).ee
  match ← withPCache (refute ee (exp ++ steps.map (·.lit))) with
  | .ok (A, q) =>
    let cs ← stepClauses exp steps
    -- (only if every step has its certificate)
    if cs.any (·.2.isNone) then return none
    return some (exp, #[(A.map negate, some (.theory A q))] ++ cs)
  | .error _ => return none

/-! ### The CNF stream (`Config.satMode`) -/

end Telos.Solver
