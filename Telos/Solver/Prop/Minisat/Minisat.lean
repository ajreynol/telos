import Std.Data.HashSet
import Telos.Solver.Prop.Minisat.SolverTypes

/-!
# MiniSat, as cvc5 modified it

A port of cvc5's MiniSat (`src/prop/minisat/core/Solver.cc`), the CDCL(T)
solver of cvc5's `--sat-solver=minisat`, in the configuration telos targets
(proofs on, so level-0 false literals are kept in clauses; not incremental, so
one assertion level; MiniSat's simplifications off, as with proofs):
- two-watched-literal propagation, then the theories' (`propagate`): their
  check, their propagations, with lazy reasons explained when conflict
  analysis needs them (`reason`), and their lemmas, added when MiniSat is busy
  (`updateLemmas`);
- first-UIP conflict analysis with deep minimization (`analyze`,
  `litRedundant`), VSIDS (`activity`, the heap), phase saving, Luby restarts,
  and the reduction of learned clauses (`reduceDB`);
- decisions asked of the theories and the decision engine first
  (`pickBranchLit`, `getNextDecisionRequest`);
- (telos's own) for the certificate of a refutation, each learned clause's
  hint, the ids of the clauses that conflict analysis resolved and
  minimization used (`analyze`), and the literals assigned at level 0 with
  their reasons (`zeros`), which the hints leave out.

The solver is generic in its host's monad `m`: it reaches its state through
`MonadStateOf Solver m`, and the theories through `TheoryProxy m`, cvc5's
`TheoryProxy` as MiniSat calls it. That interface is the boundary that another
CDCL(T) solver (verified, or one with an IPASIR-UP interface) plugs into
(`docs/theory-engine-plan.md`, Stage 6). The host can call `newVar` and
`addClause` from its callbacks, as cvc5's CNF stream does for lemmas.

Clauses are never relocated: a removed clause is marked deleted. MiniSat's
garbage collection only relocates, without changing any order, so the search
is the same.
-/

namespace Telos.Solver.Minisat

/-- A clause reference: an index in the clause store, or `undef`, or `lazy`
(the reason of a theory propagation, computed when it is needed). -/
abbrev CRef := Nat

-- (below `2 ^ 32`, as `Lit.undef`, so that they compile to scalars; no clause
-- store reaches that size)
def CRef.undef : CRef := 4294967294
def CRef.lazy : CRef := 4294967295

/-- The id of a clause for the certificate of a refutation: `2 * i` for the
host's clause `i` (in the order the host gives them), `2 * j + 1` for the
learned clause `j` (in the order of `notifySatClause`), or `noId`. -/
def noId : Nat := 4294967294

/-- What `Solver.arena` leaves out of a clause: propagation reads only its
literals. -/
structure ClauseInfo where
  /-- The position of the clause in the arena. -/
  pos : Nat
  removable : Bool
  /-- The assertion level of the clause (always 0 here). -/
  level : Nat := 0
  /-- In single precision, as MiniSat's: which clauses `reduceDB` removes
  depends on the rounding. -/
  activity : Float32 := 0
  deleted : Bool := false
  deriving Inhabited

structure VarData where
  reason : CRef := CRef.undef
  level : Int := -1
  trailIndex : Int := -1
  deriving Inhabited

/-- The position of a clause in the arena and one of its literals (`blocker`),
in one number: a list of watchers is then an array of scalars, and propagation
reads it without following a pointer for each. A literal is below `2 ^ 31` (there
are fewer than `2 ^ 30` variables), and `Lit.undef` is never a blocker. -/
structure Watcher where
  ofNat ::
  packed : Nat
  deriving Inhabited

namespace Watcher

@[inline] def mk (pos : Nat) (blocker : Lit) : Watcher := ⟨pos * 2147483648 + blocker.x⟩

@[inline] def pos (w : Watcher) : Nat := w.packed / 2147483648

@[inline] def blocker (w : Watcher) : Lit := ⟨w.packed % 2147483648⟩

end Watcher

/-- The effort of a theory check that MiniSat asks for. -/
inductive Effort where
  | standard
  | full
  deriving BEq, Inhabited

/-- What MiniSat asks of the theories (cvc5's `TheoryProxy`). -/
class TheoryProxy (m : Type → Type) where
  /-- Reserve one search iteration. False stops the solve. -/
  spendSearchStep [Pure m] : m Bool := pure true
  /-- Check the literals asserted so far. -/
  theoryCheck : Effort → m Unit
  /-- The literals the theories propagate. -/
  theoryPropagate : m (Array Lit)
  /-- The explanation of a propagated literal `l`: a clause with `l` first,
  and its id (`noId`). -/
  explainPropagation : Lit → m (Array Lit × Nat)
  /-- A theory literal was assigned. -/
  enqueueTheoryLiteral : Lit → m Unit
  /-- The SAT context: a new decision level, and leaving the last `n` at once
  (a backjump often leaves hundreds). -/
  contextPush : m Unit
  contextPop (n : Nat) : m Unit
  /-- Backtracking happened (`notifyBacktrack`). -/
  notifyBacktrack : m Unit
  /-- A decision requested by the theories or the decision engine
  (`Lit.undef` if none), whether its phase is required, and whether to stop
  the search. -/
  getNextDecisionRequest : m (Lit × Bool × Bool)
  isDecisionEngineDone : m Bool
  /-- The theories need another check (`theoryNeedCheck`). -/
  theoryNeedCheck : m Bool
  /-- A learned clause, with its hint: the ids of the clauses that it follows
  from by unit propagation, in order, except the units of the literals
  assigned at level 0 (`CertInfo.zeros`). -/
  notifySatClause : Array Lit → Array Nat → m Unit
  notifyRestart : m Unit
  /-- A decision: the literal, and whether it is a request (of the theories or
  of the decision engine) rather than MiniSat's own (for tracing). -/
  notifyDecision : Lit → Bool → m Unit

/-- A literal assigned at level 0, for the certificate of a refutation. -/
structure Zero where
  lit : Lit
  /-- The number of learned clauses when it was noted (`nLearned`). -/
  learned : Nat
  /-- The id of a unit clause of `lit`, or `noId`. -/
  unit : Nat := noId
  /-- The id of the clause that propagated it, or `noId`. -/
  reason : Nat := noId
  /-- Its reason is a theory's, not explained when it was noted. -/
  lazy : Bool := false
  deriving Inhabited

/-- What the certificate of a refutation needs of the solver (telos's own),
apart from it: each update of the solver rebuilds all its fields. -/
structure CertInfo where
  /-- The id of each lemma of `Solver.lemmas`. -/
  lemmasId : Array Nat := #[]
  /-- The id of each clause, by `CRef` (apart from the clauses, which
  propagation rebuilds). -/
  clauseIds : Array Nat := #[]
  /-- For each variable assigned at level 0 by a unit clause, its id (or
  `noId`, or out of range). -/
  unitIds : Array Nat := #[]
  /-- The level-0 literals, in trail order, noted up to `zerosDone`. -/
  zeros : Array Zero := #[]
  zerosDone : Nat := 0
  nLearned : Nat := 0
  /-- The id of the clause in conflict at level 0, or `noId`. -/
  finalConflict : Nat := noId
  /-- The id of the lemma of a conflict `CRef.lazy`. -/
  lazyConflict : Nat := noId
  deriving Inhabited

structure Solver where
  /-- Keep level-0 false literals in clauses (proofs on). -/
  needProof : Bool := true
  ok : Bool := true
  /-- The clauses, one after the other, as in MiniSat's `ClauseAllocator`: for
  each its `CRef`, its size and its literals, the watched ones first. (An array
  for each clause would be scattered in memory, and propagation would mostly
  wait for it.) -/
  arena : Array Nat := #[]
  /-- The rest of each clause, by `CRef`. -/
  clauseInfo : Array ClauseInfo := #[]
  clausesPersistent : Array CRef := #[]
  clausesRemovable : Array CRef := #[]
  claInc : Float := 1
  activity : FloatArray := {}
  varInc : Float := 1
  watches : Array (Array Watcher) := #[]
  dirty : Array Bool := #[]
  dirties : Array Lit := #[]
  assigns : Array LBool := #[]
  /-- The preferred polarity (bit 0, true for negative) and whether it is
  frozen (bit 1). -/
  polarity : Array Nat := #[]
  decision : Array Bool := #[]
  theory : Array Bool := #[]
  trail : Array Lit := #[]
  trailLim : Array Nat := #[]
  vardata : Array VarData := #[]
  qhead : Nat := 0
  simpDBAssigns : Int := -1
  simpDBProps : Int := 0
  orderHeap : Heap := {}
  seen : Array Bool := #[]
  analyzeStack : Array Lit := #[]
  analyzeToclear : Array Lit := #[]
  maxLearnts : Float := 0
  learntsizeAdjustConfl : Float := 0
  learntsizeAdjustCnt : Int := 0
  lemmas : Array (Array Lit) := #[]
  lemmasRemovable : Array Bool := #[]
  cert : CertInfo := {}
  recheck : Bool := false
  theoryConflict : Bool := false
  /-- A theory check ran out of resources during propagation. -/
  resourceOut : Bool := false
  busy : Bool := false
  model : Array LBool := #[]
  -- parameters (cvc5's defaults)
  varDecay : Float := 0.95
  clauseDecay : Float := 0.999
  randomVarFreq : Float := 0
  randomSeed : Float := 91648253
  restartFirst : Nat := 25
  restartInc : Float := 3
  learntsizeFactor : Float := 1
  learntsizeInc : Float := 1.5
  learntsizeAdjustStartConfl : Nat := 100
  learntsizeAdjustInc : Float := 1.5
  -- statistics
  decisions : Nat := 0
  conflicts : Nat := 0
  propagations : Nat := 0
  decVars : Int := 0
  clausesLiterals : Nat := 0
  learntsLiterals : Nat := 0
  deriving Inhabited

namespace Solver

variable {m : Type → Type} [Monad m] [MonadStateOf Solver m] [TheoryProxy m]

/-- Update the solver in place. -/
@[inline] def upd (f : Solver → Solver) : m Unit := modifyThe Solver f

@[inline] def st : m Solver := getThe Solver

/-- Update the certificate's part of the solver. -/
@[inline] def modifyCert (s : Solver) (f : CertInfo → CertInfo) : Solver :=
  let c := s.cert
  let s := { s with cert := {} }
  { s with cert := f c }

@[inline] def setOk (s : Solver) (ok : Bool) : Solver := { s with ok }

/-- The id of a clause. -/
@[inline] def clauseId (s : Solver) (cr : CRef) : Nat := s.cert.clauseIds.getD cr noId

/-- The unit id of a variable. -/
@[inline] def unitId (s : Solver) (v : Var) : Nat := s.cert.unitIds.getD v noId

/-- Set the unit id of a variable (rare: `unitIds` grows when it is set). -/
def setUnitId (s : Solver) (v : Var) (id : Nat) : Solver :=
  s.modifyCert fun c =>
    let u := c.unitIds
    let c := { c with unitIds := #[] }
    let u := if v < u.size then u else u ++ Array.replicate (max (v + 1) (2 * u.size) - u.size) noId
    { c with unitIds := u.set! v id }

def nVars (s : Solver) : Nat := s.vardata.size

@[inline] def value (s : Solver) (p : Lit) : LBool := s.assigns[p.var]!.xor p.sign

def valueVar (s : Solver) (v : Var) : LBool := s.assigns[v]!

def level (s : Solver) (v : Var) : Int := s.vardata[v]!.level

def decisionLevel (s : Solver) : Nat := s.trailLim.size

def trailIndex (s : Solver) (v : Var) : Int := s.vardata[v]!.trailIndex

/-- `insertVarOrder`. -/
def insertVarOrder (s : Solver) (x : Var) : Solver :=
  if !s.orderHeap.inHeap x && s.decision[x]! then
    let h := s.orderHeap
    let s := { s with orderHeap := {} }
    { s with orderHeap := h.insert s.activity x }
  else s

/-- `setDecisionVar`. -/
def setDecisionVar (s : Solver) (v : Var) (b : Bool) : Solver :=
  let dv := if b && !s.decision[v]! then s.decVars + 1
    else if !b && s.decision[v]! then s.decVars - 1 else s.decVars
  let d := s.decision
  let s := { s with decision := #[] }
  insertVarOrder { s with decision := d.set! v b, decVars := dv } v

/-- `newVar`, on the solver. -/
def addVar (s : Solver) (sign : Bool := true) (dvar : Bool := true) (isTheoryAtom : Bool := false) :
    Var × Solver :=
    let v := s.nVars
    let s := { s with
      watches := (s.watches.push #[]).push #[]
      dirty := (s.dirty.push false).push false
      assigns := s.assigns.push .undef
      vardata := s.vardata.push {}
      activity := s.activity.push 0
      seen := s.seen.push false
      polarity := s.polarity.push (if sign then 1 else 0)
      decision := s.decision.push false
      theory := s.theory.push isTheoryAtom }
    (v, setDecisionVar s v dvar)

/-- `newVar`: a variable with its preferred polarity `sign`, whether it is a
decision variable, and whether it is a theory atom. -/
def newVar (sign : Bool := true) (dvar : Bool := true) (isTheoryAtom : Bool := false) : m Var := do
  modifyGetThe Solver (addVar · sign dvar isTheoryAtom)

@[inline] private def assignLiteral (s : Solver) (p : Lit) (from_ : CRef) : Solver :=
  let a := s.assigns
  let vd := s.vardata
  let tr := s.trail
  let s := { s with assigns := #[], vardata := #[], trail := #[] }
  let d : VarData := { reason := from_, level := s.decisionLevel, trailIndex := tr.size }
  { s with assigns := a.set! p.var (LBool.ofBool !p.sign), vardata := vd.set! p.var d, trail := tr.push p }

/-- `uncheckedEnqueue`: assign `p`, with the reason `from`. -/
def uncheckedEnqueue (p : Lit) (from_ : CRef := CRef.undef) : m Unit := do
  let isTheory ← modifyGetThe Solver fun s => (s.theory[p.var]!, assignLiteral s p from_)
  if isTheory then TheoryProxy.enqueueTheoryLiteral p

/-- The comparison of `lemma_lt`: unassigned literals first, then true ones,
then false ones, the later assigned first among those of the same value. -/
def lemmaLt (s : Solver) (x y : Lit) : Bool :=
  let xv := s.value x
  let yv := s.value y
  if xv == .undef && yv == .undef then x < y
  else if xv == .undef then true
  else if yv == .undef then false
  else if xv == yv then s.trailIndex x.var > s.trailIndex y.var
  else xv == .tt

/-- The position of a clause in the arena. -/
@[inline] def clausePos (s : Solver) (cr : CRef) : Nat := s.clauseInfo[cr]!.pos

@[inline] def clauseSize (s : Solver) (cr : CRef) : Nat := s.arena[s.clausePos cr + 1]!

/-- The literal in position `i` of a clause. -/
@[inline] def clauseLit (s : Solver) (cr : CRef) (i : Nat) : Lit := ⟨s.arena[s.clausePos cr + 2 + i]!⟩

/-- The literals of a clause, copied. -/
def clauseLits (s : Solver) (cr : CRef) : Array Lit :=
  let pos := s.clausePos cr
  (s.arena.extract (pos + 2) (pos + 2 + s.arena[pos + 1]!)).map Lit.ofNat

/-- `attachClause`. -/
def attachClause (s : Solver) (cr : CRef) : Solver :=
  let pos := s.clausePos cr
  let size := s.clauseSize cr
  let l₀ := s.clauseLit cr 0
  let l₁ := s.clauseLit cr 1
  let w := s.watches
  let s := { s with watches := #[] }
  let w := w.modify l₀.neg.x (·.push (.mk pos l₁))
  let w := w.modify l₁.neg.x (·.push (.mk pos l₀))
  if s.clauseInfo[cr]!.removable then
    { s with watches := w, learntsLiterals := s.learntsLiterals + size }
  else { s with watches := w, clausesLiterals := s.clausesLiterals + size }

/-- Allocate a clause, with its id. -/
def alloc (s : Solver) (lits : Array Lit) (removable : Bool) (id : Nat := noId) : CRef × Solver :=
  let is := s.clauseInfo
  let a := s.arena
  let s := { s with arena := #[], clauseInfo := #[] }
  let cr := is.size
  let is := is.push { pos := a.size, removable }
  let a := lits.foldl (fun a l => a.push l.x) ((a.push cr).push lits.size)
  let s := { s with arena := a, clauseInfo := is }
  (cr, s.modifyCert fun c => { c with clauseIds := c.clauseIds.push id })

/-- `isPropagatedBy`, for `locked`. -/
def locked (s : Solver) (cr : CRef) : Bool :=
  let l := s.clauseLit cr 0
  s.value l == .tt && s.vardata[l.var]!.reason == cr

/-- `detachClause` (not strict: the watchers are removed lazily). -/
def detachClause (s : Solver) (cr : CRef) : Solver :=
  let size := s.clauseSize cr
  let l₁ := s.clauseLit cr 1
  let smudge (s : Solver) (l : Lit) : Solver :=
    if s.dirty[l.x]! then s else
      let d := s.dirty
      let ds := s.dirties
      let s := { s with dirty := #[], dirties := #[] }
      { s with dirty := d.set! l.x true, dirties := ds.push l }
  let s := smudge (smudge s (s.clauseLit cr 0).neg) l₁.neg
  if s.clauseInfo[cr]!.removable then { s with learntsLiterals := s.learntsLiterals - size }
  else { s with clausesLiterals := s.clausesLiterals - size }

-- An update in place, not inlined: in `xs.modify i fun d => { d with .. }`, Lean's
-- code tests whether the element is shared before it takes the element out of the
-- array, and so always allocates a new one.
@[noinline] private def VarData.unassign (d : VarData) : VarData := { d with trailIndex := -1 }

/-- `removeClause`. -/
def removeClause (s : Solver) (cr : CRef) : Solver :=
  let s := detachClause s cr
  let s := if locked s cr then
      let v := (s.clauseLit cr 0).var
      let vd := s.vardata
      let s := { s with vardata := #[] }
      { s with vardata := vd.modify v fun d => { d with reason := CRef.undef } }
    else s
  let is := s.clauseInfo
  let s := { s with clauseInfo := #[] }
  { s with clauseInfo := is.modify cr fun c => { c with deleted := true } }

/-- `watches.cleanAll`: drop the watchers of deleted clauses. -/
def cleanAll (s : Solver) : Solver := Id.run do
  let mut w := s.watches
  let mut d := s.dirty
  let ds := s.dirties
  let mut s := { s with watches := #[], dirty := #[], dirties := #[] }
  for l in ds do
    if d[l.x]! then
      let is := s.clauseInfo
      let a := s.arena
      w := w.modify l.x fun ws => ws.filter fun x => !is[a[x.pos]!]!.deleted
      d := d.set! l.x false
  return { s with watches := w, dirty := d }

private structure Reloc where
  old : Array Nat
  new : Array Nat
  info : Array ClauseInfo

/-- `ClauseAllocator::reloc`: the clause of a watcher moves to the new arena, if
it has not yet. The old one then has its new position, and size 0. -/
private def Reloc.watcher (r : Reloc) (w : Watcher) : Reloc × Watcher :=
  let { old, new, info } := r
  let size := old[w.pos + 1]!
  if size == 0 then
    let pos := old[w.pos]!
    (⟨old, new, info⟩, .mk pos w.blocker)
  else
    let cr := old[w.pos]!
    let pos := new.size
    let new := Nat.fold (size + 2) (fun i _ new => new.push old[w.pos + i]!) new
    let info := info.modify cr fun c => { c with pos }
    (⟨(old.set! w.pos pos).set! (w.pos + 1) 0, new, info⟩, .mk pos w.blocker)

/-- `garbageCollect`: move the clauses to a new arena, in the order of the watch
lists. Each clause that is not deleted has two watchers. -/
def garbageCollect (s : Solver) : Solver := Id.run do
  let s := cleanAll s
  let { arena, clauseInfo, watches, .. } := s
  let s := { s with arena := #[], clauseInfo := #[], watches := #[] }
  let mut r : Reloc := ⟨arena, Array.mkEmpty arena.size, clauseInfo⟩
  let mut watches := watches
  for i in [0:watches.size] do
    let ws := watches[i]!
    watches := watches.set! i #[]
    let mut moved : Array Watcher := Array.mkEmpty ws.size
    for w in ws do
      let (r', w) := r.watcher w
      r := r'
      moved := moved.push w
    watches := watches.set! i moved
  return { s with arena := r.new, clauseInfo := r.info, watches }

/-- `checkGarbage`: collect when a fifth of the arena is of deleted clauses
(`garbage_frac`). -/
def checkGarbage (s : Solver) : Solver :=
  let used := s.clausesLiterals + s.learntsLiterals +
    2 * (s.clausesPersistent.size + s.clausesRemovable.size)
  if (s.arena.size - used) * 5 > s.arena.size then garbageCollect s else s

private structure Unassigned where
  assigns : Array LBool
  vardata : Array VarData
  polarity : Array Nat
  heap : Heap

/-- `cancelUntil`'s loop: unassign the literals of `trail` below `c` and from
`lim` on, the last first, saving their phases and putting their variables back
in the heap. -/
private def unassign (activity : FloatArray) (decision : Array Bool) (trail : Array Lit)
    (lim : Nat) (assigns : Array LBool) (vardata : Array VarData) (polarity : Array Nat)
    (heap : Heap) : Nat → Unassigned
  | 0 => ⟨assigns, vardata, polarity, heap⟩
  | c + 1 =>
    if c + 1 ≤ lim then ⟨assigns, vardata, polarity, heap⟩
    else
      let l := trail[c]!
      let x := l.var
      -- phase saving (full)
      let polarity := if polarity[x]! &&& 2 == 0 then polarity.set! x (if l.sign then 1 else 0)
        else polarity
      let heap := if !heap.inHeap x && decision[x]! then heap.insert activity x else heap
      unassign activity decision trail lim (assigns.set! x .undef)
        (vardata.modify x VarData.unassign) polarity heap c

/-- `cancelUntil`: backtrack to decision level `lvl`. -/
def cancelUntil (lvl : Nat) : m Unit := do
  let s ← st
  if s.decisionLevel ≤ lvl then return
  TheoryProxy.contextPop (s.trailLim.size - lvl)
  upd fun s =>
    let lim := s.trailLim[lvl]!
    let { assigns, vardata, polarity, trail, orderHeap, .. } := s
    let s := { s with assigns := #[], vardata := #[], polarity := #[], trail := #[], orderHeap := {} }
    let r := unassign s.activity s.decision trail lim assigns vardata polarity orderHeap trail.size
    { s with assigns := r.assigns, vardata := r.vardata, polarity := r.polarity, orderHeap := r.heap,
             qhead := lim, trail := trail.shrink lim, trailLim := s.trailLim.shrink lvl }
  TheoryProxy.notifyBacktrack

/-- `freezePolarity`: the decision heuristic always uses the literal's sign
for its variable (`MinisatSatSolver::preferPhase`). -/
def freezePolarity (s : Solver) (l : Lit) : Solver :=
  { s with polarity := s.polarity.set! l.var ((if l.sign then 1 else 0) ||| 2) }

-- (constants: a scientific literal inside a function can be evaluated at each
-- call, by the software model of floats)
private def actLimit : Float := 1e100
private def actScale : Float := 1e-100
private def claLimit : Float := 1e20
private def claScale : Float := 1e-20

/-- `varBumpActivity`, on the activities, the heap and the increment. -/
@[inline] private def bumpVar (act : FloatArray) (heap : Heap) (varInc : Float) (v : Var) :
    FloatArray × Heap × Float := Id.run do
  let mut act := act.set! v (act[v]! + varInc)
  let mut varInc := varInc
  if act[v]! > actLimit then
    for i in [0:act.size] do act := act.set! i (act[i]! * actScale)
    varInc := varInc * actScale
  let heap := if heap.inHeap v then heap.decrease act v else heap
  return (act, heap, varInc)

private structure Bumped where
  seen : Array Bool
  activity : FloatArray
  heap : Heap
  varInc : Float
  pathC : Nat
  out : Array Lit

/-- `analyze`'s loop over the literals from `j` to `stop` of the arena: each one
not seen yet and of a level above 0 is seen and bumped, then counted if it is
of the current level `level`, else added to `out`. -/
private def bumpLits (vardata : Array VarData) (level : Nat) (arena : Array Nat) (seen : Array Bool)
    (activity : FloatArray) (heap : Heap) (varInc : Float) (pathC : Nat) (out : Array Lit)
    (j stop : Nat) : Bumped :=
  if j < stop then
    let q : Lit := ⟨arena[j]!⟩
    let lv := vardata[q.var]!.level
    if !seen[q.var]! && lv > 0 then
      let (activity, heap, varInc) := bumpVar activity heap varInc q.var
      let seen := seen.set! q.var true
      if lv ≥ level then bumpLits vardata level arena seen activity heap varInc (pathC + 1) out (j + 1) stop
      else bumpLits vardata level arena seen activity heap varInc pathC (out.push q) (j + 1) stop
    else bumpLits vardata level arena seen activity heap varInc pathC out (j + 1) stop
  else ⟨seen, activity, heap, varInc, pathC, out⟩
termination_by stop - j

/-- The last position at or below `i` of a seen variable on the trail. -/
private def lastSeen (seen : Array Bool) (trail : Array Lit) (i : Nat) : Nat :=
  if seen[trail[i]!.var]! then i else if i = 0 then 0 else lastSeen seen trail (i - 1)
termination_by i

/-- `claBumpActivity`. -/
def claBumpActivity (s : Solver) (cr : CRef) : Solver := Id.run do
  let is := s.clauseInfo
  let mut s := { s with clauseInfo := #[] }
  let mut is := is.modify cr fun c => { c with activity := (c.activity.toFloat + s.claInc).toFloat32 }
  if is[cr]!.activity.toFloat > claLimit then
    for r in s.clausesRemovable do
      is := is.modify r fun c => { c with activity := (c.activity.toFloat * claScale).toFloat32 }
    s := { s with claInc := s.claInc * claScale }
  return { s with clauseInfo := is }

/-- `abstractLevel`. (A shift of a `Nat` goes through GMP; one of a `UInt32`
does not.) -/
def abstractLevel (s : Solver) (v : Var) : Nat :=
  ((1 : UInt32) <<< ((s.level v).toNat % 32).toUInt32).toNat

/-- The explanation `out` of the value of `x`, as a clause, is its reason. -/
@[noinline] def addReason (x : Var) (out : Array Lit) (id : Nat) (s : Solver) : CRef × Solver :=
  let (cr, s) := alloc s out true id
  let vd := s.vardata
  let s := { s with vardata := #[] }
  let s := { s with vardata := vd.modify x fun d => { d with reason := cr },
                    clausesRemovable := s.clausesRemovable.push cr }
  (cr, attachClause s cr)

/-- `reason`: the reason of `x`, explaining a theory propagation (a lazy
reason) as a clause, which is added. -/
def reason (x : Var) : m CRef := do
  let s ← st
  let r := s.vardata[x]!.reason
  if r != CRef.lazy then return r
  let l := Lit.mk x (s.valueVar x != .tt)
  let (expl, id) ← TheoryProxy.explainPropagation l
  modifyGetThe Solver fun s => Id.run do
    let expl := sort (lemmaLt s) expl
    -- Drop duplicates, after the first literal. (cvc5 means to drop the level-0
    -- literals also, but tests `user_level(var(e) == 0)` for `user_level(var(e)) == 0`,
    -- which never holds, so it keeps them: their number counts in `simpDBProps`.)
    let mut out : Array Lit := #[]
    let mut prev := Lit.undef
    for i in [0:expl.size] do
      let e := expl[i]!
      if i == 0 then
        out := out.push e
        prev := e
        continue
      if e == prev then continue
      out := out.push e
      prev := e
    if out.size == 1 then out := out.push (Lit.mk 0 true)
    addReason x out id s

/-- `SatProofManager::explainLit`, for the explanations it asks of the
theories: the reason of the true literal `p` (which a theory explains, if it
propagated `p`), then, recursively, of the other literals of that reason; the
literals in `seen` are explained already. -/
partial def explainLitPf (p : Lit) (seen : Std.HashSet Var) : m (Std.HashSet Var) := do
  if seen.contains p.var then return seen
  let mut seen := seen.insert p.var
  let r ← reason p.var
  if r == CRef.undef then return seen
  for q in (← st).clauseLits r do
    if q.var == p.var then continue
    seen ← explainLitPf q.neg seen
  return seen

/-- `SatProofManager::finalizeProof` on the clause `c` in conflict at level 0
(with proofs): the negations of its literals are explained (`explainLitPf`).
(cvc5 then explains the remaining leaves of its proof of `false`; telos
explains the theory propagations at level 0 after the refutation, quietly.) -/
def finalizeExplain (c : Array Lit) : m Unit := do
  if !(← st).needProof then return
  let mut seen : Std.HashSet Var := {}
  for q in c do seen ← explainLitPf q.neg seen

-- (the keys of the minimization hint: a trail index times this, plus an id,
-- below it, as `noId` is. Below `2 ^ 32`, so that it compiles to a scalar: a
-- larger literal is parsed from a string each time it is evaluated, even as a
-- definition, which is inlined.)
private def keyBase : Nat := 4294967295

/-- The key of the reason of a literal of minimization: by its trail index. -/
@[inline] private def hintKey (s : Solver) (q : Lit) : Nat :=
  (s.trailIndex q.var).toNat * keyBase + s.clauseId s.vardata[q.var]!.reason

/-- `litRedundant`. -/
partial def litRedundant (p : Lit) (abstractLevels : Nat) : m Bool := do
  upd fun s => { s with analyzeStack := #[p] }
  let top := (← st).analyzeToclear.size
  let rec loop : m Bool := do
    let s ← st
    if s.analyzeStack.isEmpty then return true
    let q := s.analyzeStack.back!
    let cr ← reason q.var
    upd fun s => { s with analyzeStack := s.analyzeStack.pop }
    -- (`reason` can add clauses, so the arena is read again for each literal)
    let pos := (← st).clausePos cr + 2
    for i in [1:(← st).clauseSize cr] do
      let s ← st
      let p2 : Lit := ⟨s.arena[pos + i]!⟩
      if !s.seen[p2.var]! && s.level p2.var > 0 then
        let r2 ← reason p2.var
        let s ← st
        if r2 != CRef.undef && (abstractLevel s p2.var &&& abstractLevels) != 0 then
          upd fun s => { s with seen := s.seen.set! p2.var true,
                                analyzeStack := s.analyzeStack.push p2,
                                analyzeToclear := s.analyzeToclear.push p2 }
        else
          upd fun s => Id.run do
            let mut sn := s.seen
            for j in [top:s.analyzeToclear.size] do sn := sn.set! s.analyzeToclear[j]!.var false
            return { s with seen := sn, analyzeToclear := s.analyzeToclear.shrink top }
          return false
    loop
  loop

/-- `analyze`: the learned clause of the conflict `confl` (its asserting
literal first, a literal of the next highest level second), the level to
backtrack to, and its hint (`notifySatClause`): the reasons that minimization
uses, then those of the resolved literals, in trail order, then the conflict. -/
def analyze (confl : CRef) : m (Array Lit × Nat × Array Nat) := do
  let mut pathC := 0
  let mut p := Lit.undef
  let mut out : Array Lit := #[Lit.undef]
  let mut index : Int := (← st).trail.size - 1
  let mut confl := confl
  -- the ids of the clauses resolved, the conflict first
  let mut used : Array Nat := #[]
  repeat
    used := used.push ((← st).clauseId confl)
    if (← st).clauseInfo[confl]!.removable then upd fun s => claBumpActivity s confl
    let start := if p == Lit.undef then 0 else 1
    let (pc, o, found) ← modifyGetThe Solver fun s =>
      let { seen, activity, orderHeap, .. } := s
      let s := { s with seen := #[], activity := {}, orderHeap := {} }
      let pos := s.clausePos confl + 2
      let r := bumpLits s.vardata s.decisionLevel s.arena seen activity orderHeap s.varInc pathC out
        (pos + start) (pos + s.clauseSize confl)
      -- the next literal of the trail to look at
      let found := lastSeen r.seen s.trail index.toNat
      let s := { s with seen := r.seen, activity := r.activity, orderHeap := r.heap, varInc := r.varInc }
      ((r.pathC, r.out, found), s)
    pathC := pc
    out := o
    index := (found : Int) - 1
    p := (← st).trail[found]!
    confl ← reason p.var
    upd fun s => { s with seen := s.seen.set! p.var false }
    pathC := pathC - 1
    if pathC == 0 then break
  out := out.set! 0 p.neg
  -- deep minimization
  upd fun s => { s with analyzeToclear := out }
  let s ← st
  let mut absLevel := 0
  for i in [1:out.size] do absLevel := absLevel ||| abstractLevel s out[i]!.var
  let mut j := 1
  let mut out' := out
  -- (the literals removed)
  let mut removed : Array Lit := #[]
  for i in [1:out.size] do
    let l := out[i]!
    let r ← reason l.var
    if r == CRef.undef then
      out' := out'.set! j l
      j := j + 1
    else if !(← litRedundant l absLevel) then
      out' := out'.set! j l
      j := j + 1
    else removed := removed.push l
  let mut learnt := out'.take j
  -- the backtrack level
  let s ← st
  let mut bt := 0
  if learnt.size > 1 then
    let mut maxI := 1
    for k in [2:learnt.size] do
      if s.level learnt[k]!.var > s.level learnt[maxI]!.var then maxI := k
    let p2 := learnt[maxI]!
    learnt := (learnt.set! maxI learnt[1]!).set! 1 p2
    bt := (s.level p2.var).toNat
  upd fun s => Id.run do
    let mut sn := s.seen
    for l in s.analyzeToclear do sn := sn.set! l.var false
    return { s with seen := sn }
  -- the hint: the reasons of the literals that minimization removed and of
  -- those it explored when it succeeded (after `out` in `analyzeToclear`), in
  -- trail order, then those of the resolved literals, then the conflict
  let s ← st
  let mut keys : Array Nat := removed.map (hintKey s)
  for k in [out.size:s.analyzeToclear.size] do keys := keys.push (hintKey s s.analyzeToclear[k]!)
  let mut hint := (keys.qsort (· < ·)).map (· % keyBase)
  for k in [1:used.size] do hint := hint.push used[used.size - k]!
  return (learnt, bt, hint.push used[0]!)

private structure WatchScan where
  lit : Lit
  watchers : Array Watcher
  next : Nat
  kept : Nat

private inductive PropagationStep where
  | done (conflict : CRef)
  | enqueue (lit : Lit) (reason : CRef) (resume : WatchScan)
  deriving Nonempty

/-- The state that propagation changes, taken out of the solver while it scans:
the scan passes it as arguments, since each update of the solver rebuilds all
its fields. -/
private structure Props where
  arena : Array Nat
  watches : Array (Array Watcher)
  assigns : Array LBool
  vardata : Array VarData
  trail : Array Lit
  qhead : Nat
  /-- The trail literals whose watchers were scanned. -/
  props : Nat
  step : PropagationStep
  deriving Nonempty

@[inline] private def valueIn (assigns : Array LBool) (p : Lit) : LBool :=
  assigns[p.var]!.xor p.sign

/-- The first position of the arena from `k` to `stop` whose literal is not
false, or `stop`. -/
private def findWatch (assigns : Array LBool) (arena : Array Nat) (k stop : Nat) : Nat :=
  if k < stop then
    if valueIn assigns ⟨arena[k]!⟩ != .ff then k else findWatch assigns arena (k + 1) stop
  else stop
termination_by stop - k

/-- `ws` with its watchers from `src` on moved to `dst` on, and cut after them. -/
private def closeGap (ws : Array Watcher) (src dst : Nat) : Array Watcher :=
  if h : src < ws.size then closeGap (ws.set! dst ws[src]) (src + 1) (dst + 1)
  else ws.shrink dst
termination_by ws.size - src
decreasing_by simp; omega

/-- Scan the detached watch list `ws` of the true literal `p` from `i` on, its
kept watchers in a compacted prefix of length `kept`. At the end of the list,
move on to the next trail literal. A theory literal to assign stops the scan,
so that the caller can notify the theory before resuming it. -/
private partial def scan (theory : Array Bool) (level : Nat) (arena : Array Nat)
    (watches : Array (Array Watcher)) (assigns : Array LBool) (vardata : Array VarData)
    (trail : Array Lit) (qhead : Nat) (p : Lit) (ws : Array Watcher) (i kept props : Nat) :
    Props :=
  if i ≥ ws.size then
    -- Any watchers added during the theory callback go after the kept prefix.
    let watches := if p == Lit.undef then watches else watches.modify p.x (ws.shrink kept ++ ·)
    if qhead ≥ trail.size then ⟨arena, watches, assigns, vardata, trail, qhead, props, .done CRef.undef⟩
    else
      let q := trail[qhead]!
      let ws := watches[q.x]!
      scan theory level arena (watches.set! q.x #[]) assigns vardata trail (qhead + 1) q ws 0 0
        (props + 1)
  else
    let wt := ws[i]!
    if valueIn assigns wt.blocker == .tt then
      let ws := if kept == i then ws else ws.set! kept wt
      scan theory level arena watches assigns vardata trail qhead p ws (i + 1) (kept + 1) props
    else
      let falseLit := p.neg
      let pos := wt.pos
      let stop := pos + 2 + arena[pos + 1]!
      let l₀ : Lit := ⟨arena[pos + 2]!⟩
      -- The falsified watch belongs in position 1, and its partner in 0.
      let swap := l₀ == falseLit
      let first := if swap then ⟨arena[pos + 3]!⟩ else l₀
      let firstValue := valueIn assigns first
      let w := if first == wt.blocker then wt else .mk pos first
      let k := if firstValue == .tt then stop else findWatch assigns arena (pos + 4) stop
      if k < stop then
        let l : Lit := ⟨arena[k]!⟩
        let arena := ((arena.set! (pos + 2) first.x).set! (pos + 3) l.x).set! k falseLit.x
        scan theory level arena (watches.modify l.neg.x (·.push w)) assigns vardata trail qhead p
          ws (i + 1) kept props
      else
        let arena := if swap then (arena.set! (pos + 2) first.x).set! (pos + 3) falseLit.x else arena
        let ws := if kept != i || first != wt.blocker then ws.set! kept w else ws
        if firstValue == .tt then
          scan theory level arena watches assigns vardata trail qhead p ws (i + 1) (kept + 1) props
        else if firstValue == .ff then
          let ws := if kept == i then ws else closeGap ws (i + 1) (kept + 1)
          let watches := watches.modify p.x (ws ++ ·)
          ⟨arena, watches, assigns, vardata, trail, trail.size, props, .done arena[pos]!⟩
        else if theory[first.var]! then
          ⟨arena, watches, assigns, vardata, trail, qhead, props,
            .enqueue first arena[pos]! ⟨p, ws, i + 1, kept + 1⟩⟩
        else
          let d : VarData := { reason := arena[pos]!, level, trailIndex := trail.size }
          scan theory level arena watches (assigns.set! first.var (LBool.ofBool !first.sign))
            (vardata.set! first.var d) (trail.push first) qhead p ws (i + 1) (kept + 1) props

/-- Run `scan` on the solver's state, from `resume` (or the next trail literal). -/
private def scanSolver (s : Solver) (resume : Option WatchScan) : PropagationStep × Nat × Solver :=
  let { arena, watches, assigns, vardata, trail, qhead, .. } := s
  let s := { s with arena := #[], watches := #[], assigns := #[], vardata := #[], trail := #[] }
  let r := match resume with
    | none => scan s.theory s.decisionLevel arena watches assigns vardata trail qhead Lit.undef #[] 0 0 0
    | some sc => scan s.theory s.decisionLevel arena watches assigns vardata trail qhead sc.lit
      sc.watchers sc.next sc.kept 0
  let { arena, watches, assigns, vardata, trail, qhead, props, step } := r
  (step, props, { s with arena, watches, assigns, vardata, trail, qhead })

/-- `propagateBool`: two-watched-literal propagation; a conflicting clause, or
`undef`. -/
def propagateBool : m CRef := do
  upd cleanAll
  let mut resume : Option WatchScan := none
  let mut numProps : Nat := 0
  repeat
    let (step, props) ← modifyGetThe Solver fun s =>
      let (step, props, s) := scanSolver s resume
      ((step, props), s)
    numProps := numProps + props
    match step with
    | .done cr =>
      upd fun s => { s with propagations := s.propagations + numProps,
                            simpDBProps := s.simpDBProps - numProps }
      return cr
    | .enqueue lit reason scan =>
      uncheckedEnqueue lit reason
      resume := some scan

/-- `updateLemmas`: add the lemmas the theories sent, backtracking if needed;
a conflict, or `undef`. -/
def updateLemmas : m CRef := do
  let mut conflict := CRef.undef
  let mut backtrackLevel := (← st).decisionLevel
  -- the backtrack level, over the lemmas (sorted)
  let mut i := 0
  repeat
    let s ← st
    if i ≥ s.lemmas.size then break
    while i < (← st).lemmas.size do
      let s ← st
      let lemma := sort (lemmaLt s) s.lemmas[i]!
      if lemma.size == 0 then
        conflict := CRef.lazy
        backtrackLevel := 0
        let id := s.cert.lemmasId[i]!
        upd (·.modifyCert fun c => { c with lazyConflict := id })
      else if lemma.size == 1 || s.value lemma[1]! == .ff then
        let cur : Nat := if lemma.size == 1 then 0 else (s.level lemma[1]!.var).toNat
        if s.value lemma[0]! != .tt || s.level lemma[0]!.var > cur then
          if cur < backtrackLevel then backtrackLevel := cur
      -- (after the last use of `s`, which would share the lemmas: each update
      -- would copy them all)
      upd fun s => { s with lemmas := s.lemmas.set! i lemma }
      i := i + 1
    cancelUntil backtrackLevel
  let backtrackIndex := (← st).trail.size
  let lemmas := (← st).lemmas
  let removables := (← st).lemmasRemovable
  let ids := (← st).cert.lemmasId
  for j in [0:lemmas.size] do
    let lemma := lemmas[j]!
    let removable := removables[j]!
    let id := ids[j]!
    let mut lemmaRef := CRef.undef
    if lemma.size > 1 then
      let cr ← modifyGetThe Solver fun s =>
        let (cr, s) := alloc s lemma removable id
        let s := if removable then { s with clausesRemovable := s.clausesRemovable.push cr }
          else { s with clausesPersistent := s.clausesPersistent.push cr }
        (cr, attachClause s cr)
      lemmaRef := cr
    let s ← st
    if conflict == CRef.undef && s.value lemma[0]! != .tt then
      if lemma.size == 1 ||
          (s.value lemma[1]! == .ff && s.trailIndex lemma[1]!.var < backtrackIndex) then
        if s.value lemma[0]! == .ff then
          conflict := if lemma.size > 1 then lemmaRef else CRef.lazy
          if lemma.size == 1 then upd (·.modifyCert fun c => { c with lazyConflict := id })
        else
          if lemma.size == 1 then upd (·.setUnitId lemma[0]!.var id)
          uncheckedEnqueue lemma[0]! lemmaRef
  upd fun s =>
    let s := s.modifyCert fun c => { c with lemmasId := #[] }
    { s with lemmas := #[], lemmasRemovable := #[],
                        theoryConflict := s.theoryConflict || conflict != CRef.undef }
  return conflict

/-- The kind of a propagation (`TheoryCheckType`). -/
inductive CheckType where
  | withoutTheory
  | withTheory
  | final
  deriving BEq

/-- The literals of a clause to add (`addClause_`'s first part): sorted,
without duplicates, and, without proofs, without level-0 false literals; with
the number of false literals; or `none` if it is satisfied (or a tautology). -/
def filterClause (s : Solver) (ps : Array Lit) : Option (Array Lit × Nat) := Id.run do
  let ps := sort (· < ·) ps
  let mut out : Array Lit := #[]
  let mut p := Lit.undef
  let mut falseCount := 0
  for q in ps do
    if q == p.neg then return none
    if s.value q == .tt && s.level q.var == 0 then return none
    if q == p then continue
    if s.value q == .ff then
      if !s.needProof && s.level q.var == 0 then continue
      falseCount := falseCount + 1
    out := out.push q
    p := q
  return some (out, falseCount)

/-- `addClause_` while MiniSat is busy: the clause is queued as a lemma, with
its id. -/
def queueClause (ps : Array Lit) (removable : Bool) (id : Nat := noId) : m Unit := do
  let s ← st
  if !s.ok then return
  match filterClause s ps with
  | none => pure ()
  | some (out, _) =>
    upd fun s =>
      let s := s.modifyCert fun c => { c with lemmasId := c.lemmasId.push id }
      { s with lemmas := s.lemmas.push out, lemmasRemovable := s.lemmasRemovable.push removable }

/-- `propagateTheory`: assign the theories' propagations; a false one is
explained, and its explanation added as a clause. -/
def propagateTheory : m Unit := do
  let lits ← TheoryProxy.theoryPropagate
  for p in lits do
    let s ← st
    if s.value p == .undef then uncheckedEnqueue p CRef.lazy
    else if s.value p == .ff then
      let (expl, id) ← TheoryProxy.explainPropagation p
      queueClause expl true id

/-- The body of `propagate`. -/
def propagateCore (type : CheckType) : m CRef := do
  if !(← st).lemmas.isEmpty then
    let confl ← updateLemmas
    if confl != CRef.undef then return confl
  if type == .final then
    TheoryProxy.theoryCheck .full
    if (← st).resourceOut then return CRef.undef
    propagateTheory
    if !(← st).lemmas.isEmpty then
      upd fun s => { s with recheck := true }
      return ← updateLemmas
    let nc ← TheoryProxy.theoryNeedCheck
    upd fun s => { s with recheck := nc }
    return CRef.undef
  let mut confl := CRef.undef
  repeat
    confl ← propagateBool
    if confl == CRef.undef && type != .withoutTheory then
      TheoryProxy.theoryCheck .standard
      if (← st).resourceOut then return CRef.undef
      propagateTheory
      if !(← st).lemmas.isEmpty then confl ← updateLemmas
    else if !(← st).lemmas.isEmpty then
      let oldLevel := (← st).decisionLevel
      let lemmaConflict ← updateLemmas
      if lemmaConflict != CRef.undef then confl := lemmaConflict
      else if oldLevel > (← st).decisionLevel then confl := CRef.undef
    let s ← st
    if confl != CRef.undef || s.qhead ≥ s.trail.size then break
  return confl

/-- `propagate`: Boolean propagation, then the theories', with their lemmas;
a conflict, or `undef`. MiniSat is busy meanwhile: clauses added are lemmas. -/
def propagate (type : CheckType) : m CRef := do
  upd fun s => { s with recheck := false, theoryConflict := false }
  let wasBusy := (← st).busy
  upd fun s => { s with busy := true }
  let result ← propagateCore type
  upd fun s => { s with busy := wasBusy }
  return result

/-- Note the clause in conflict at level 0, for the certificate. -/
def noteConflict (confl : CRef) : m Unit :=
  upd fun s =>
    let id := if confl == CRef.lazy then s.cert.lazyConflict else s.clauseId confl
    s.modifyCert fun c => { c with finalConflict := id }

/-- Give a learned clause and its hint to the host; its id. -/
def notifyLearned (c : Array Lit) (hint : Array Nat) : m Nat := do
  TheoryProxy.notifySatClause c hint
  modifyGetThe Solver fun s =>
    (2 * s.cert.nLearned + 1, s.modifyCert fun c => { c with nLearned := c.nLearned + 1 })

/-- Note the literals assigned at level 0 since the last time (`zeros`), with
their reasons, which `simplify` can remove. -/
def noteZeros (s : Solver) : Solver := Id.run do
  let top := if s.trailLim.isEmpty then s.trail.size else s.trailLim[0]!
  if s.cert.zerosDone ≥ top then return s
  let c := s.cert
  let s := { s with cert := {} }
  let mut zs := c.zeros
  let c := { c with zeros := #[] }
  for k in [c.zerosDone:top] do
    let l := s.trail[k]!
    let r := s.vardata[l.var]!.reason
    let reason := if r == CRef.undef || r == CRef.lazy then noId else c.clauseIds.getD r noId
    zs := zs.push { lit := l, learned := c.nLearned, unit := c.unitIds.getD l.var noId, reason,
                    lazy := r == CRef.lazy }
  return { s with cert := { c with zeros := zs, zerosDone := top } }

/-- `addClause_`: while busy, the clause is queued as a lemma. Otherwise, at
level 0, it is added, and a unit propagated. Returns false if the clauses are
then unsatisfiable. `id` is its id for the certificate. -/
def addClause (ps : Array Lit) (removable : Bool) (id : Nat := noId) : m Bool := do
  let s ← st
  if !s.ok then return false
  if s.busy then
    queueClause ps removable id
    return true
  let some (out, falseCount) := filterClause s ps
    | -- (a unit true at level 0 is the unit of its variable, if it has none)
      if h : ps.size = 1 then
        let v := ps[0].var
        if s.unitId v == noId && s.value ps[0] == .tt then
          upd (·.setUnitId v id)
      return true
  let mut out := out
  if out.size == falseCount then
    if s.needProof then
      if falseCount == 1 then
        finalizeExplain out
        upd fun s => (s.modifyCert fun c => { c with finalConflict := id }).setOk false
        return false
    else
      upd fun s => { s with ok := false }
      return false
  let mut cr := CRef.undef
  if out.size > 1 then
    let sorted := sort (lemmaLt s) out
    out := sorted
    let r ← modifyGetThe Solver fun s =>
      let (cr, s) := alloc s sorted false id
      (cr, attachClause { s with clausesPersistent := s.clausesPersistent.push cr } cr)
    cr := r
    if s.needProof && out.size == falseCount then
      finalizeExplain out
      upd fun s => (s.modifyCert fun c => { c with finalConflict := id }).setOk false
      return false
  if out.size == falseCount + 1 && (← st).valueVar out[0]!.var == .undef then
    if out.size == 1 then upd (·.setUnitId out[0]!.var id)
    uncheckedEnqueue out[0]! cr
    if out.size == 1 then let _ ← notifyLearned #[out[0]!] #[id]
    let confl ← propagate .withoutTheory
    let ok := confl == CRef.undef
    if !ok then noteConflict confl
    if !ok && confl != CRef.lazy then finalizeExplain ((← st).clauseLits confl)
    upd fun s => { s with ok }
    return ok
  return true

/-- `drand`: MiniSat's random numbers. -/
def drand (seed : Float) : Float × Float :=
  let seed := seed * 1389796
  let q := (seed / 2147483647).floor
  let seed := seed - q * 2147483647
  (seed / 2147483647, seed)

/-- `pickBranchLit`'s loop: the most active variable of the heap that is an
unassigned decision variable, taken off with those before it. -/
private partial def nextVar (activity : FloatArray) (decision : Array Bool) (assigns : Array LBool)
    (h : Heap) : Option Var × Heap :=
  if h.empty then (none, h)
  else
    let (v, h) := h.removeMin activity
    if v < assigns.size && assigns[v]! == .undef && decision[v]! then (some v, h)
    else nextVar activity decision assigns h

/-- `pickBranchLit`: the next decision, asked of the theories first; `undef`
if every decision variable is assigned. -/
def pickBranchLit : m Lit := do
  let (l, rp, stop) ← TheoryProxy.getNextDecisionRequest
  if stop then return Lit.undef
  let mut next := l
  let mut requirePhase := rp
  while next != Lit.undef do
    let s ← st
    let v := next.var
    if !requirePhase && s.polarity[v]! &&& 2 != 0 then next := Lit.mk v (s.polarity[v]! &&& 1 == 1)
    if s.valueVar v == .undef then
      upd fun s => { s with decisions := s.decisions + 1 }
      TheoryProxy.notifyDecision next true
      return next
    let (l, rp, stop) ← TheoryProxy.getNextDecisionRequest
    if stop then return Lit.undef
    next := l
    requirePhase := rp
  -- VSIDS (random decisions are off: the random number is still drawn)
  let (r, seed) := drand (← st).randomSeed
  upd fun s => { s with randomSeed := seed }
  let _ := r
  -- Take the heap out of the state before changing it: otherwise its arrays
  -- are shared with the state, and `removeMin` copies them on every decision.
  let v? ← modifyGetThe Solver fun s =>
    let h := s.orderHeap
    let s := { s with orderHeap := {} }
    let (v?, h) := nextVar s.activity s.decision s.assigns h
    (v?, { s with orderHeap := h })
  let some v := v? | return Lit.undef
  upd fun s => { s with decisions := s.decisions + 1 }
  let l := Lit.mk v ((← st).polarity[v]! &&& 1 == 1)
  TheoryProxy.notifyDecision l false
  return l

/-- `newDecisionLevel`. -/
def newDecisionLevel : m Unit := do
  upd fun s => { s with trailLim := s.trailLim.push s.trail.size }
  TheoryProxy.contextPush

/-- `reduceDB`: remove half of the learned clauses (not binary, not locked). -/
def reduceDB : m Unit := do
  upd fun s => Id.run do
    let extraLim := s.claInc / s.clausesRemovable.size.toFloat
    let a := s.arena
    let is := s.clauseInfo
    let lt (x y : CRef) : Bool :=
      let c := is[x]!
      let d := is[y]!
      a[c.pos + 1]! > 2 && (a[d.pos + 1]! == 2 || c.activity < d.activity)
    let sorted := sort lt s.clausesRemovable
    let mut s := { s with clausesRemovable := #[] }
    let mut kept : Array CRef := #[]
    for i in [0:sorted.size] do
      let cr := sorted[i]!
      if s.clauseSize cr > 2 && !locked s cr &&
          (i < sorted.size / 2 || s.clauseInfo[cr]!.activity.toFloat < extraLim) then
        s := removeClause s cr
      else kept := kept.push cr
    return checkGarbage { s with clausesRemovable := kept }

/-- `satisfied`. -/
def satisfied (s : Solver) (cr : CRef) : Bool := (s.clauseLits cr).any (s.value · == .tt)

/-- `rebuildOrderHeap`. -/
def rebuildOrderHeap (s : Solver) : Solver :=
  let vs := (List.range s.nVars).filter (fun v => s.decision[v]! && s.valueVar v == .undef)
  let h := s.orderHeap
  let s := { s with orderHeap := {} }
  { s with orderHeap := h.build s.activity vs.toArray }

/-- `simplify`: at level 0, remove the satisfied learned clauses, and rebuild the
heap. The satisfied problem clauses stay: cvc5's `SimpSolver` sets
`remove_satisfied` to false, and only variable elimination, which is off with
proofs, sets it to true. (They count in `simpDBProps`, and so in when the heap is
next rebuilt, which decides among equally active variables.) -/
def simplify : m Bool := do
  if !(← st).ok then return false
  let confl ← propagate .withoutTheory
  if confl != CRef.undef then
    noteConflict confl
    upd fun s => { s with ok := false }
    return false
  upd noteZeros
  let s ← st
  if s.trail.size == s.simpDBAssigns || s.simpDBProps > 0 then return true
  upd fun s => Id.run do
    let mut s := s
    let mut kept := #[]
    for cr in s.clausesRemovable do
      if satisfied s cr then s := removeClause s cr else kept := kept.push cr
    s := rebuildOrderHeap (checkGarbage { s with clausesRemovable := kept })
    return { s with simpDBAssigns := s.trail.size,
                    simpDBProps := s.clausesLiterals + s.learntsLiterals }
  return true

/-- The result of a search. -/
inductive Result where
  | sat
  | unsat
  | unknown
  | resourceOut
  deriving BEq, Inhabited, Repr

/-- `search`: until a model, a refutation, or `nofConflicts` conflicts (a
restart). -/
partial def search (nofConflicts : Nat) : m Result := do
  let mut conflictC := 0
  let mut checkType := CheckType.withTheory
  repeat
    if !(← TheoryProxy.spendSearchStep) then return .resourceOut
    let confl ← propagate checkType
    if (← st).resourceOut then return .resourceOut
    if confl != CRef.undef then
      upd fun s => { s with conflicts := s.conflicts + 1 }
      conflictC := conflictC + 1
      if (← st).decisionLevel == 0 then
        noteConflict confl
        if confl != CRef.lazy then finalizeExplain ((← st).clauseLits confl)
        return .unsat
      let (learnt, bt, hint) ← analyze confl
      cancelUntil bt
      let id ← notifyLearned learnt hint
      if learnt.size == 1 then
        upd (·.setUnitId learnt[0]!.var id)
        uncheckedEnqueue learnt[0]!
      else
        let cr ← modifyGetThe Solver fun s =>
          let (cr, s) := alloc s learnt true id
          (cr, s)
        upd fun s => claBumpActivity (attachClause { s with clausesRemovable := s.clausesRemovable.push cr } cr) cr
        uncheckedEnqueue learnt[0]! cr
      upd fun s => { s with varInc := s.varInc * (1 / s.varDecay),
                            claInc := s.claInc * (1 / s.clauseDecay) }
      upd fun s =>
        let cnt := s.learntsizeAdjustCnt - 1
        if cnt == 0 then
          let confl := s.learntsizeAdjustConfl * s.learntsizeAdjustInc
          { s with learntsizeAdjustConfl := confl, learntsizeAdjustCnt := confl.toUInt64.toNat,
                   maxLearnts := s.maxLearnts * s.learntsizeInc }
        else { s with learntsizeAdjustCnt := cnt }
      checkType := .withTheory
    else
      if checkType == .final then
        let done ← TheoryProxy.isDecisionEngineDone
        let s ← st
        if !done && (!s.orderHeap.empty || s.qhead < s.trail.size) then
          checkType := .withTheory
          continue
        else if s.recheck then continue
        else return .sat
      if conflictC ≥ nofConflicts then
        cancelUntil 0
        TheoryProxy.notifyRestart
        return .unknown
      -- (not `&&`: the nested action would run at every level)
      if (← st).decisionLevel == 0 then
        if !(← simplify) then return .unsat
      let s ← st
      if s.clausesRemovable.size.toFloat - s.trail.size.toFloat ≥ s.maxLearnts then reduceDB
      let next ← pickBranchLit
      if next == Lit.undef then
        checkType := .final
        continue
      newDecisionLevel
      uncheckedEnqueue next
  return .unknown

/-- `luby`. -/
def luby (y : Float) (x : Nat) : Float := Id.run do
  let mut size := 1
  let mut seq := 0
  while size < x + 1 do
    seq := seq + 1
    size := 2 * size + 1
  let mut x := x
  while size - 1 != x do
    size := (size - 1) / 2
    seq := seq - 1
    x := x % size
  return y ^ seq.toFloat

/-- `solve_`: searches with Luby restarts. -/
partial def solve : m Result := do
  if !(← st).ok then return .unsat
  upd fun s =>
    let ml := s.clausesPersistent.size.toFloat * s.learntsizeFactor
    { s with maxLearnts := ml, learntsizeAdjustConfl := s.learntsizeAdjustStartConfl.toFloat,
             learntsizeAdjustCnt := s.learntsizeAdjustStartConfl, model := #[], resourceOut := false }
  let wasBusy := (← st).busy
  upd fun s => { s with busy := true }
  let mut restarts := 0
  let mut status := Result.unknown
  while status == .unknown do
    let s ← st
    let base := luby s.restartInc restarts
    status ← search (base * s.restartFirst.toFloat).toUInt64.toNat
    restarts := restarts + 1
  if status == .sat then upd fun s => { s with model := s.assigns }
  else if status == .unsat then upd fun s => { s with ok := false }
  upd fun s => { s with busy := wasBusy }
  return status

/-- The initial solver: the variables `true` and `false`, assigned. -/
def init : m Unit := do
  let vt ← newVar true false false
  let vf ← newVar false false false
  uncheckedEnqueue (Lit.mk vt false)
  uncheckedEnqueue (Lit.mk vf true)

end Solver

end Telos.Solver.Minisat
