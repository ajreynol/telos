import Telos.Core.InPlace
import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.Key
import Telos.Core.Node.Order
import Telos.Core.Node.NodeOrder
import Telos.Rewriter.Rewrite
import Telos.Solver.Theory.Event
import Telos.Solver.Theory.Datatypes.State
import Telos.Solver.Theory.Sets.State
import Telos.Solver.Theory.Arrays.State
import Telos.Solver.Theory.Strings.State
import Telos.Solver.Theory.Uf.DistinctState
import Telos.Solver.Theory.Uf.Lookup

/-!
# The equality engine

A port of cvc5's `eq::EqualityEngine` (`src/theory/uf/equality_engine.cpp`):
congruence closure over curried applications, with an equality graph whose
edges record why two terms were merged, from which explanations are
reconstructed.

The port follows cvc5 closely, because the events that telos compares with
cvc5's (`Telos/Solver/Theory/Event.lean`) depend on its details:
- node ids are given in the order terms are added;
- an application `f(t₁, …, tₙ)` is curried into `n` application nodes, of which
  the last is the term's node;
- the merge queue is processed in order;
- the representative is a non-internal node, then a constant, then the larger
  class's, then the first candidate's;
- triggers fire in the order of the merged class's nodes, each node's newest
  first;
- explanations follow the paths of the equality graph (`findPath`).

What is not ported yet:
- trigger terms (shared terms, `addTriggerTerm`) and the trigger-term sets of
  constants (`constantsAreTriggers`), which matter only for theory combination.
  In a logic with one theory, the only classes with trigger-term sets are those
  of `true` and `false`, and their disequality propagation is inert;
- interpreted function kinds and their evaluation (`MERGED_THROUGH_CONSTANTS` of
  `f(c₁, …, cₙ) = c`), which no theory telos has uses yet;
- the master equality engine of quantified logics.

The engine is context dependent, as cvc5's is on the SAT context: `push` saves
its counters (cvc5's `CDO`s: the numbers of nodes, merges, lookups, triggers
and deduced disequalities), and `popTo` restores them and undoes what came
after (`backtrack`, `undoMerge`), in cvc5's order.

Instead of calling back the theory engine (`EqualityEngineNotify`), the engine
records notes (`Note`), which the caller turns into events. The one callback
whose answer matters, the propagation of a trigger predicate, is answered as
cvc5's theory engine answers it on inputs without SAT structure: the
propagation fails exactly when the literal is false in the SAT assignment, or
the engine is already in conflict (`notifyTriggerPredicate`).
-/

namespace Telos.Solver.Uf.EE

/-- `FunctionApplication`: the application of `a` to `b`, or the equality of `a`
and `b`. -/
structure FunApp where
  type : AppType
  a : Nat
  b : Nat
  deriving Inhabited

/-- Why two nodes were merged (`MergeReasonType`). -/
inductive MergeReason where
  | congruence
  | equality
  | reflexivity
  | constants
  deriving DecidableEq, Inhabited, Repr

/-- A pending merge (`MergeCandidate`). -/
structure Candidate where
  t1 : Nat
  t2 : Nat
  type : MergeReason
  reason : Node
  deriving Inhabited

/-- An edge of the equality graph, which joins two nodes: why they are equal. -/
structure Edge where
  type : MergeReason
  reason : Node
  deriving Inhabited

structure TriggerInfo where
  trigger : Node
  polarity : Bool
  deriving Inhabited

/-- What the engine tells its owner, in order (`EqualityEngineNotify`). -/
inductive Note where
  | newClass (t : Node)
  | merge (t₁ t₂ : Node)
  | disequal (t₁ t₂ reason : Node)
  /-- A trigger predicate became true (`lit`) or false (`(not lit)`). -/
  | propagate (lit : Node)
  /-- Two constants were merged: the engine is inconsistent. -/
  | constantMerge (t₁ t₂ : Node)
  /-- A theory's output, from a notification or a check: an internal fact (with
  its explanation), a lemma, a conflict (as its explanation). -/
  | fact (T : Theory) (id : String) (lit exp : Node)
  | lemma (T : Theory) (id : String) (lem : Node)
  | conflict (T : Theory) (id : String) (exp : Node)
  /-- A shared equality (or disequality) for the theory with tag `tag`
  (`SharedSolver::propagateSharedEquality`), after its propagation. -/
  | sharedEq (tag : Nat) (lit : Node)
  /-- A skolem a theory created (for naming skolems in the order cvc5 creates
  them). -/
  | skolem (k : Node)
  deriving Inhabited

/-- The context-dependent counters of the engine, saved at each push. -/
structure Counters where
  nodes : Nat
  assertedEqs : Nat
  lookups : Nat
  triggers : Nat
  deducedDiseqs : Nat
  deducedReasons : Nat
  propLog : Nat
  tsetLog : Nat
  evalLog : Nat
  done : Bool
  deriving Inhabited

/-- A set of trigger terms (`TriggerTermSet`): for each tag (a theory, by cvc5's
`TheoryId`), the trigger term of the class, sorted by tag. -/
abbrev TSet := Array (Nat × Nat)

/-- The number of cvc5's theories (`THEORY_LAST`), all of which are tags of the
trigger sets of constants. -/
def numTags : Nat := 14

/-- The tag of a theory: its `TheoryId` in cvc5. -/
def _root_.Telos.Solver.Theory.tag : Theory → Nat
  | .THEORY_BUILTIN => 0
  | .THEORY_BOOL => 1
  | .THEORY_UF => 2
  | .THEORY_ARITH => 3
  | .THEORY_BV => 4
  | .THEORY_ARRAYS => 7
  | .THEORY_DATATYPES => 8
  | .THEORY_SETS => 10
  | .THEORY_STRINGS => 12
  | .THEORY_QUANTIFIERS => 13

/-- `1 <<< t` for the tags `t` (64 of them, `lastTag` included), from a table:
a `Nat` shift goes through GMP even when it is small. -/
@[noinline] def tagBits : Array Nat := (Array.range 64).map (1 <<< ·)

/-- `1 <<< t`. -/
@[inline] def tagBit (t : Nat) : Nat := tagBits[t]?.getD (1 <<< t)

/-- The tags of a trigger set, as a bit set. -/
def TSet.tags (t : Option TSet) : Nat :=
  match t with
  | some ts => ts.foldl (fun m (tag, _) => m ||| tagBit tag) 0
  | none => 0

def TSet.get (ts : TSet) (tag : Nat) : Nat := ((ts.find? (·.1 == tag)).map (·.2)).getD 0

/-- The tags of a bit set, in increasing order. -/
def tagList (m : Nat) : List Nat := (List.range numTags).filter fun t => (m >>> t) % 2 == 1

/-- The tag of `THEORY_LAST`, which cvc5 uses to mark a disequality as
propagated with its reasons stored. -/
def lastTag : Nat := 63

structure EqualityEngine where
  nodes : Array Node := #[]
  nodeIds : Std.HashMap Key Nat := {}
  -- cvc5's records `EqualityNode`, `UseListNode`, `EqualityEdge` and `Trigger`
  -- are here arrays of numbers, one for each field, since a record in an array
  -- is behind a pointer. A *link* to the entry `k` is `k + 1`; `0` is no link.
  /-- The application of each application node, as added (cvc5's `d_original`):
  its type, and its parts. The first part is a link, `0` for other nodes. -/
  appTypes : Array AppType := #[]
  appFuns : Array Nat := #[]
  appArgs : Array Nat := #[]
  /-- The class of each node, by its representative (`d_findId`). -/
  finds : Array Nat := #[]
  /-- The next node in the ring of the class (`d_nextId`). -/
  nexts : Array Nat := #[]
  /-- The number of nodes of the class of each representative. -/
  sizes : Array Nat := #[]
  /-- The newest use of each node, a link. -/
  useLists : Array Nat := #[]
  /-- The application of each use, and the link to the next use of the node. -/
  useApps : Array Nat := #[]
  useNexts : Array Nat := #[]
  /-- The equality graph is a forest (an edge joins two classes), kept as rooted
  trees, a tree for each class: the link of each node to the edge to its parent.
  The edge `e` of `edges` is `2e` from its first node to its second, and
  `2e + 1` back. -/
  parents : Array Nat := #[]
  edges : Array Edge := #[]
  /-- The target of each directed edge. -/
  targets : Array Nat := #[]
  /-- The newest trigger of each node, a link. -/
  nodeTriggers : Array Nat := #[]
  /-- Triggers come in pairs `2k`, `2k + 1`, one for each side: the class of the
  side, and the link to the next trigger of the same node. -/
  triggerClasses : Array Nat := #[]
  triggerNexts : Array Nat := #[]
  triggerInfos : Array TriggerInfo := #[]
  isConstant : Array Bool := #[]
  isInternal : Array Bool := #[]
  isEquality : Array Bool := #[]
  /-- The applications, by the classes of their parts. -/
  lookup : Lookup := {}
  queue : Array Candidate := #[]
  qhead : Nat := 0
  inPropagate : Bool := false
  /-- The engine is inconsistent (`d_done`): it ignores further work. -/
  done : Bool := false
  /-- The disequalities propagated, with the tags they were propagated for. -/
  propagatedDiseqs : Std.HashMap (Nat × Nat) Nat := {}
  /-- The reasons of each propagated disequality: a range of `deducedReasons`. -/
  diseqReasons : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  deducedReasons : Array (Nat × Nat) := #[]
  deducedReasonsSize : Nat := 0
  trueId : Nat := 0
  falseId : Nat := 1
  notes : Array Note := #[]
  /-- The solver's rewrite cache, lent to the engine while it runs (the
  solver's `runEE`); empty otherwise, so that copies of the engine do not
  keep it. -/
  rwc : RwCache := {}
  /-- The theory engine is in conflict: a propagation failed. -/
  teConflict : Bool := false
  /-- The merges, in order (`d_assertedEqualities`): the class kept and the
  class merged into it, or `none` for a merge of constants. -/
  assertedEqs : Array (Option (Nat × Nat)) := #[]
  /-- The disequalities whose reasons were stored, in order
  (`d_deducedDisequalities`). -/
  deducedDiseqs : Array (Nat × Nat) := #[]
  /-- The previous values of the entries of `propagatedDiseqs` set, in order
  (it is a `CDHashMap` in cvc5). -/
  propLog : Array ((Nat × Nat) × Option Nat) := #[]
  /-- The counters saved at each push: the `i`-th, when leaving level `i`. -/
  saved : Array Counters := #[]
  /-- The trigger terms of each class (`d_nodeIndividualTrigger`). -/
  termTriggers : Array (Option TSet) := #[]
  /-- The updates of `termTriggers`, with the previous values, in order
  (`d_triggerTermSetUpdates`). -/
  tsetLog : Array (Nat × Option TSet) := #[]
  /-- The state of the theory of datatypes, which reacts to the engine's
  notifications (`Telos/Solver/Theory/Datatypes/TheoryDatatypes.lean`). -/
  dt : Datatypes.State := {}
  /-- The state of the theory of sets, likewise
  (`Telos/Solver/Theory/Sets/TheorySetsPrivate.lean`). -/
  sets : Sets.State := {}
  /-- The state of the theory of arrays, likewise
  (`Telos/Solver/Theory/Arrays/TheoryArrays.lean`). -/
  arrays : Arrays.State := {}
  /-- The state of the theory of strings, likewise
  (`Telos/Solver/Theory/Strings/TheoryStrings.lean`). -/
  strings : Strings.State := {}
  /-- The state of UF's `distinct` extension, likewise
  (`Telos/Solver/Theory/Uf/DistinctExtension.lean`). -/
  distinct : Distinct.State := {}
  /-- The number of children of each interpreted application not yet equal to
  a constant (`d_subtermsToEvaluate`). -/
  toEvaluate : Array Nat := #[]
  /-- The applications whose count went down, in order (`d_subtermEvaluates`). -/
  evalLog : Array Nat := #[]
  /-- The applications to evaluate (`d_evaluationQueue`). -/
  evalQueue : Array Nat := #[]
  /-- The nodes built during solving, numbered after those of the context's
  order, as cvc5's node ids (which are not undone on backtracking). -/
  freshIds : FreshIds := {}
  deriving Inhabited

/-- What the engine reads from its owner that does not change during a run
(made once, as each call of the engine needs it). -/
structure FixedCtx where
  /-- The kinds whose applications are congruence-closed (`addFunctionKind`). -/
  congruenceKinds : Kind → Bool
  /-- Builtin applications that share a kind in Telos, but have a separate
  congruence-closed kind in cvc5. -/
  congruenceTerm : Node → Bool := fun _ => false
  /-- The theories' handling of a notification (`.newClass`, `.merge`), called
  when it happens, as cvc5's `EqualityEngineNotify` is: it reads the engine as it
  is then, and records its outputs as notes. It is given the SAT assignment. -/
  onNote : Std.HashMap Key Bool → Note → EqualityEngine → EqualityEngine := fun _ _ ee => ee
  /-- Imitate cvc5's order of nodes where it only decides the form of what is
  produced (the orientation of equalities), so that the events are cvc5's
  (`Config.cvc5Order`). -/
  cvc5Order : Bool := true
  /-- The declared constants, by their order of declaration (cvc5's node ids
  for them). -/
  declOrder : Std.HashMap String Nat := {}
  /-- cvc5's node ids, approximated, for the theories' rewrites. -/
  order : NodeOrder := {}
  /-- The congruence kinds that are interpreted (`addFunctionKind` with
  `interpreted`): an application whose children are all equal to constants is
  evaluated, by the rewriter, and merged with its value. -/
  interpretedKinds : Kind → Bool := fun _ => false
  /-- Whether the owner reads the notes of new classes, and those of merges and
  disequalities. -/
  notesClasses : Bool := true
  notesMerges : Bool := true

/-- What the engine reads from its owner. -/
structure Ctx extends FixedCtx where
  /-- The SAT values of the atoms. -/
  assignment : Std.HashMap Key Bool := {}

/-- The SAT value of an atom. -/
def Ctx.value (c : Ctx) (atom : Node) : Option Bool := c.assignment.get? ⟨atom⟩

abbrev EEM := ReaderT Ctx (StateM EqualityEngine)

instance : MonadRwCache EEM where
  modifyGetRw f := modifyGet fun ee =>
    -- (the cache taken out first, so that it is updated in place)
    let c := ee.rwc
    let ee := { ee with rwc := {} }
    let (a, c) := f c
    (a, { ee with rwc := c })

/-- A constant, in cvc5's sense (`Node::isConst`). -/
def isConstNode (n : Node) : Bool := n.isConst

def note (n : Note) : EEM Unit := modify fun s => { s with notes := s.notes.push n }

/-- Record a notification, if the owner reads its kind, and let the theories
handle it now. -/
def notify (n : Note) : EEM Unit := do
  let c ← read
  let kept := match n with
    | .newClass _ => c.notesClasses
    | _ => c.notesMerges
  if kept then note n
  modify (c.onNote c.assignment n)

/-- Update the state of the theory of datatypes in place. -/
def modifyDt (f : Datatypes.State → Datatypes.State) : EEM Unit := do
  let dt ← modifyGet fun s => (s.dt, { s with dt := {} })
  modify fun s => { s with dt := f dt }

/-- The context's order with the nodes of `t` numbered (`NodeOrder.numberFresh`):
for the rewrite of a term built during solving. -/
def numbered (t : Node) : EEM NodeOrder := do
  let o := (← read).order
  let f ← modifyGet fun s => (s.freshIds, { s with freshIds := {} })
  let f := o.numberFreshRewrite f t
  modify fun s => { s with freshIds := f }
  return { o with fresh := f }

/-- Update the state of the theory of strings in place. -/
def modifyStrings (f : Strings.State → Strings.State) : EEM Unit := do
  let st ← modifyGet fun s => (s.strings, { s with strings := {} })
  modify fun s => { s with strings := f st }

/-- Update the state of the `distinct` extension in place. -/
def modifyDistinct (f : Distinct.State → Distinct.State) : EEM Unit := do
  let d ← modifyGet fun s => (s.distinct, { s with distinct := {} })
  modify fun s => { s with distinct := f d }

/-- Update the state of the theory of sets in place. -/
def modifySets (f : Sets.State → Sets.State) : EEM Unit := do
  let st ← modifyGet fun s => (s.sets, { s with sets := {} })
  modify fun s => { s with sets := f st }

/-- Update the state of the theory of arrays in place. -/
def modifyArrays (f : Arrays.State → Arrays.State) : EEM Unit := do
  let st ← modifyGet fun s => (s.arrays, { s with arrays := {} })
  modify fun s => { s with arrays := f st }

@[inline] def find (ee : EqualityEngine) (id : Nat) : Nat := ee.finds[id]!

/-- The application of the node `id`, if it is one. -/
def EqualityEngine.app? (ee : EqualityEngine) (id : Nat) : Option FunApp :=
  let f := ee.appFuns[id]!
  if f == 0 then none else some { type := ee.appTypes[id]!, a := f - 1, b := ee.appArgs[id]! }

/-- The application of the application node `id`. -/
@[inline] def EqualityEngine.app! (ee : EqualityEngine) (id : Nat) : FunApp :=
  { type := ee.appTypes[id]!, a := ee.appFuns[id]! - 1, b := ee.appArgs[id]! }

def getFind (id : Nat) : EEM Nat := do return find (← get) id

def hasTerm (t : Node) : EEM Bool := do return (← get).nodeIds.contains ⟨t⟩

def nodeId (t : Node) : EEM Nat := do return (← get).nodeIds.getD ⟨t⟩ 0

def enqueue (c : Candidate) : EEM Unit := modify fun s => { s with queue := s.queue.push c }

/-- `newNode`: a fresh node for `t`, its own class. -/
def newNode (t : Node) : EEM Nat :=
  modifyGet fun s =>
    let id := s.nodes.size
    (id, { s with
      nodes := s.nodes.push t
      nodeIds := s.nodeIds.insert ⟨t⟩ id
      appTypes := s.appTypes.push default
      appFuns := s.appFuns.push 0
      appArgs := s.appArgs.push 0
      finds := s.finds.push id
      nexts := s.nexts.push id
      sizes := s.sizes.push 1
      useLists := s.useLists.push 0
      parents := s.parents.push 0
      nodeTriggers := s.nodeTriggers.push 0
      termTriggers := s.termTriggers.push none
      isConstant := s.isConstant.push false
      isInternal := s.isInternal.push true
      isEquality := s.isEquality.push false
      toEvaluate := s.toEvaluate.push 0 })

/-- `storeApplicationLookup`: `funId` is the application of the class `a` to
`b`; an equality of a class with itself is true, of two constants false. -/
def storeApplicationLookup (type : AppType) (a b funId : Nat) : EEM Unit := do
  modify fun s => { s with lookup := s.lookup.insert (Lookup.key type a b) funId }
  if type == .equality then
    let s ← get
    if a == b then
      enqueue { t1 := funId, t2 := s.trueId, type := .reflexivity, reason := Node.mkTrue }
    else if s.isConstant[a]! && s.isConstant[b]! then
      enqueue { t1 := funId, t2 := s.falseId, type := .constants, reason := Node.mkTrue }

/-- `usedIn`: `funId` uses the node `id`. -/
def usedIn (id funId : Nat) : EEM Unit :=
  modify fun s =>
    -- (what the update reads comes first: the fields of `{ s with .. }` are
    -- computed in the order of the structure, and a field read after its update
    -- is copied)
    let u := s.useApps.size + 1
    let old := s.useLists[id]!
    { s with useApps := s.useApps.push funId
             useNexts := s.useNexts.push old
             useLists := s.useLists.set! id u }

/-- `newApplicationNode`: the application of `t₁` to `t₂` (or their equality),
for the term `original`; merged by congruence with an existing application of
the same classes. -/
def newApplicationNode (original : Node) (t₁ t₂ : Nat) (type : AppType) : EEM Nat := do
  let funId ← newNode original
  let s ← get
  let a := find s t₁
  let b := find s t₂
  let existing := s.lookup.find (Lookup.key type a b)
  modify fun s => { s with appTypes := s.appTypes.set! funId type,
                           appFuns := s.appFuns.set! funId (t₁ + 1),
                           appArgs := s.appArgs.set! funId t₂ }
  if existing == 0 then storeApplicationLookup type a b funId
  else enqueue { t1 := funId, t2 := existing - 1, type := .congruence, reason := Node.mkTrue }
  usedIn t₁ funId
  usedIn t₂ funId
  return funId

/-- Make `x` the root of its tree, then the child of the node that the edge of
the link `p` goes to: the edges from `x` to the old root are turned around. -/
partial def reroot (targets : Array Nat) (x p : Nat) (parents : Array Nat) : Array Nat :=
  let old := parents[x]!
  let parents := parents.set! x p
  if old == 0 then parents
  else reroot targets targets[old - 1]! (((old - 1) ^^^ 1) + 1) parents

/-- `addGraphEdge`: an edge between two classes. The tree of the smaller one is
put below the other. -/
def addGraphEdge (t₁ t₂ : Nat) (type : MergeReason) (reason : Node) : EEM Unit :=
  modify fun s =>
    let e := s.targets.size
    let s := { s with edges := s.edges.push { type, reason },
                      targets := (s.targets.push t₂).push t₁ }
    { s with parents :=
        if s.sizes[find s t₁]! < s.sizes[find s t₂]! then reroot s.targets t₁ (e + 1) s.parents
        else reroot s.targets t₂ (e + 2) s.parents }

/-- The depth of a node in its tree, added to `d`, and the root. -/
partial def depthRoot (ee : EqualityEngine) (x : Nat) (d : Nat := 0) : Nat × Nat :=
  let p := ee.parents[x]!
  if p == 0 then (d, x) else depthRoot ee ee.targets[p - 1]! (d + 1)

/-- The path from `x` to `y`, of depths `dx` and `dy` in the same tree: the
deeper one goes to its parent until they meet. `up` and `down` are the edges
before `x` and after `y`. -/
partial def climb (ee : EqualityEngine) (x y dx dy : Nat) (up : Array (Nat × Nat × Edge))
    (down : List (Nat × Nat × Edge)) : Option (Array (Nat × Nat × Edge)) :=
  if x == y then some (up.appendList down)
  else if dx ≥ dy then
    let p := ee.parents[x]!
    if p == 0 then none else
    let z := ee.targets[p - 1]!
    climb ee z y (dx - 1) dy (up.push (x, z, ee.edges[(p - 1) / 2]!)) down
  else
    let p := ee.parents[y]!
    if p == 0 then none else
    let z := ee.targets[p - 1]!
    climb ee x z dx (dy - 1) up ((z, y, ee.edges[(p - 1) / 2]!) :: down)

/-- The edges of the path from `t₁` to `t₂` in the equality graph, in order, as
(source, target, edge). The graph is a forest, so this is the path that cvc5's
`getExplanation` finds, by a breadth-first search of the class. -/
def findPath (ee : EqualityEngine) (t₁ t₂ : Nat) : Option (Array (Nat × Nat × Edge)) :=
  let (d₁, r₁) := depthRoot ee t₁
  let (d₂, r₂) := depthRoot ee t₂
  if r₁ == r₂ then climb ee t₁ t₂ d₁ d₂ #[] [] else none

def hasPropagatedDiseq (l r : Nat) : EEM Bool := do
  return (← get).propagatedDiseqs.contains (l, r)

def hasPropagatedDiseqTag (tag l r : Nat) : EEM Bool := do
  return match (← get).propagatedDiseqs.get? (l, r) with
    | some tags => (tags >>> tag) % 2 == 1
    | none => false

/-- `storePropagatedDisequality`: with the reasons pushed since the last one,
if any. -/
def storePropagatedDiseq (tag l r : Nat) : EEM Unit := do
  -- take the maps and the log out of the state, so that they are updated in place
  let (pd, log) ← modifyGet fun s => ((s.propagatedDiseqs, s.propLog), { s with propagatedDiseqs := {}, propLog := #[] })
  let tags := (pd.getD (l, r) 0) ||| (tagBit tag)
  let log := (log.push ((l, r), pd.get? (l, r))).push ((r, l), pd.get? (r, l))
  let pd := (pd.insert (l, r) tags).insert (r, l) tags
  modify fun s =>
    if s.deducedReasons.size > s.deducedReasonsSize then
      let ref := (s.deducedReasonsSize, s.deducedReasons.size)
      { s with propagatedDiseqs := pd, propLog := log
               diseqReasons := (s.diseqReasons.insert (l, r) ref).insert (r, l) ref
               deducedDiseqs := s.deducedDiseqs.push (l, r)
               deducedReasonsSize := s.deducedReasons.size }
    else { s with propagatedDiseqs := pd, propLog := log }

def pushReason (a b : Nat) : EEM Unit :=
  modify fun s => { s with deducedReasons := s.deducedReasons.push (a, b) }

/-- The notification of a trigger predicate, answered as cvc5's theory engine
does without sharing (`TheoryEngine::propagate`): it fails if the engine is in
conflict, or the literal is false in the SAT assignment, which puts the engine
in conflict. -/
def notifyTriggerPredicate (p : Node) (value : Bool) : EEM Bool := do
  let lit := if value then p else Node.notNode p
  -- in a conflict, nothing is propagated (`TheoryInferenceManager::propagateLit`)
  if (← get).teConflict then return false
  note (.propagate lit)
  match (← read).value p with
  | some v =>
    if v != value then
      modify fun s => { s with teConflict := true }
      return false
    return true
  | none => return true

/-! ### Trigger terms -/

/-- Set the trigger set of a class, logging the previous one. -/
def setTermTriggers (c : Nat) (v : Option TSet) : EEM Unit := do
  let (tt, log) ← modifyGet fun s => ((s.termTriggers, s.tsetLog), { s with termTriggers := #[], tsetLog := #[] })
  let log := log.push (c, tt[c]!)
  modify fun s => { s with termTriggers := tt.set! c v, tsetLog := log }

/-- An approximation of cvc5's order of node ids (creation order), which
orients equalities: constants (and nullary constructors) first, as they are
created with their declarations, then declared symbols, then the other terms
(skolems included) by the order in which the engine met them (a term it does
not have is the newest: `2 ^ 32 - 1`, which compiles to a scalar where a larger
literal is parsed from a string at each use). -/
def ageKey (ids : Std.HashMap Key Nat) (t : Node) (decl : Std.HashMap String Nat := {}) : Nat × Nat :=
  let rank := if t.isConst then 0 else match t with
    | .var name _ => if name.startsWith "@" then 2 else 1
    | _ => 2
  match t with
  | .var name _ => match decl.get? name with
    | some i => (1, i)
    | none => (rank, ids.getD ⟨t⟩ 4294967295)
  | _ => (rank, ids.getD ⟨t⟩ 4294967295)

def ageLt (ids : Std.HashMap Key Nat) (a b : Node) (decl : Std.HashMap String Nat := {})
    (o : NodeOrder := {}) : Bool :=
  -- two terms of the input or of preprocessing: in the order cvc5 created
  -- them (`NodeOrder`, with the solvers' constants after the first assertion;
  -- a constant of the input or of preprocessing is not older than the terms
  -- before it, as the solvers' own constants are)
  let inInput (t : Node) : Option Nat :=
    (o.id? t).filter (· < o.decl.size + o.ids.size)
  match inInput a, inInput b with
  | some i, some j => i < j
  | _, _ =>
  let (r₁, i₁) := ageKey ids a decl
  let (r₂, i₂) := ageKey ids b decl
  r₁ < r₂ || (r₁ == r₂ && i₁ < i₂)

/-- `notifyTriggerTermEquality`, answered as cvc5's central equality engine
manager does (`eqNotifyTriggerTermEquality`): the (dis)equality, oriented as
cvc5's node order would, is propagated, and given to the theory of the tag as a
shared equality (unless it is UF). -/
def notifyTriggerTermEquality (tag : Nat) (t₁ t₂ : Node) (value : Bool) : EEM Bool := do
  -- cvc5 orients by node ids, the older term first: approximated by the order
  -- in which the engine met the terms
  let ids := (← get).nodeIds
  let c ← read
  let older : Bool := c.cvc5Order &&
    -- (by the numbers of the terms made during solving too, if they have them; of
    -- a constant made then only against a term of the input, as cvc5 often has it
    -- before the terms made then)
    let o := { c.order with fresh := (← get).freshIds }
    let byId := (!t₁.isConst || (c.order.id? t₂).isSome) && (!t₂.isConst || (c.order.id? t₁).isSome)
    match (if byId then o.id? t₁ else none), o.id? t₂ with
    | some i, some j => j < i
    | _, _ => ageLt ids t₂ t₁ c.declOrder c.order
  let (a, b) := if older then (t₂, t₁) else (t₁, t₂)
  let eq := Node.eqNode a b
  let lit := if value then eq else Node.notNode eq
  if (← get).teConflict then return false
  note (.propagate lit)
  if let some v := (← read).value eq then
    if v != value then
      modify fun s => { s with teConflict := true }
      return false
  if tag != Theory.THEORY_UF.tag then note (.sharedEq tag lit)
  return true

/-- A disequality of a class, to be propagated for tags (`TaggedEquality`):
the equality, the trigger set of the other side's class, and whether the class
is its left side. -/
structure TaggedEq where
  eqId : Nat
  tset : TSet
  lhs : Bool

/-- `getDisequalities`: the equalities asserted false with a side in the class
`c`, whose other side's class has triggers for some of `tags`. -/
def getDisequalities (allowConstants : Bool) (c : Nat) (tags : Nat) : EEM (Array TaggedEq) := do
  if tags == 0 then return #[]
  let mut out : Array TaggedEq := #[]
  let mut visited : Std.HashSet Nat := {}
  let mut cur := c
  let mut fuel := (← get).finds.size + 1
  repeat
    if fuel == 0 then break
    fuel := fuel - 1
    let s ← get
    let mut u := s.useLists[cur]!
    while u != 0 do
      let funId := s.useApps[u - 1]!
      if s.appTypes[funId]! == .equality && find s funId == find s s.falseId then
        let fn := s.app! funId
        let (toCompare, lhs) := if fn.b == cur then (fn.a, true) else (fn.b, false)
        let rep := find s toCompare
        if rep == c then return #[]
        if !visited.contains rep then
          visited := visited.insert rep
          if allowConstants || !s.isConstant[rep]! then
            if let some ts := s.termTriggers[rep]! then
              if TSet.tags (some ts) &&& tags != 0 then
                out := out.push { eqId := funId, tset := ts, lhs }
      u := s.useNexts[u - 1]!
    cur := s.nexts[cur]!
    if s.done || cur == c then break
  return out

/-- `propagateTriggerTermDisequalities`: the disequalities of a class whose
trigger set is `ts`, for the tags `tags`. -/
def propagateTriggerTermDiseqs (tags : Nat) (ts : Option TSet) (diseqs : Array TaggedEq) :
    EEM Bool := do
  if tags == 0 then return !(← get).done
  let some my := ts | return !(← get).done
  for d in diseqs do
    if (← get).done then break
    let common := TSet.tags (some d.tset) &&& tags
    let s ← get
    let fn := s.app! d.eqId
    let (toCompare, myCompare) := if d.lhs then (fn.a, fn.b) else (fn.b, fn.a)
    if find s toCompare == find s myCompare then return !(← get).done
    for tag in tagList common do
      if (← get).done then break
      let tagRep := d.tset.get tag
      let myRep := my.get tag
      if !(← hasPropagatedDiseqTag tag myRep tagRep) then
        if !(← hasPropagatedDiseq myRep tagRep) then
          pushReason myCompare myRep
          pushReason toCompare tagRep
          pushReason d.eqId (← get).falseId
        storePropagatedDiseq tag myRep tagRep
        let s ← get
        if !(← notifyTriggerTermEquality tag s.nodes[myRep]! s.nodes[tagRep]! false) then
          modify fun s => { s with done := true }
  return !(← get).done

/-- `subtermEvaluates`: one more child of the interpreted application `id` is
equal to a constant; with none left, it is evaluated. -/
def subtermEvaluates (id : Nat) : EEM Unit :=
  modifyInPlace fun s =>
    let n := s.toEvaluate[id]! - 1
    { s with toEvaluate := s.toEvaluate.set! id n, evalLog := s.evalLog.push id,
             evalQueue := if n == 0 then s.evalQueue.push id else s.evalQueue }

/-- The triggers of a node, from the link `t`, when its class becomes `c`:
their classes, and those whose other side is in `c` too, fired. -/
partial def moveTriggers (nexts : Array Nat) (c t : Nat) (classes fired : Array Nat) :
    Array Nat × Array Nat :=
  if t == 0 then (classes, fired) else
  let other := classes[(t - 1) ^^^ 1]!
  if other != classes[t - 1]! then
    moveTriggers nexts c nexts[t - 1]! (classes.set! (t - 1) c)
      (if other == c then fired.push (t - 1) else fired)
  else moveTriggers nexts c nexts[t - 1]! classes fired

/-- The nodes of the ring of `c₂`, from `cur`, into the class `c₁`: the classes
of the nodes, and of their triggers, and the triggers fired. -/
partial def moveClass (nexts nodeTriggers triggerNexts : Array Nat) (c₁ c₂ cur : Nat)
    (finds classes fired : Array Nat) : Array Nat × Array Nat × Array Nat :=
  let finds := finds.set! cur c₁
  let t := nodeTriggers[cur]!
  let (classes, fired) := if t == 0 then (classes, fired) else
    moveTriggers triggerNexts c₁ t classes fired
  let cur := nexts[cur]!
  if cur == c₂ then (finds, classes, fired)
  else moveClass nexts nodeTriggers triggerNexts c₁ c₂ cur finds classes fired

/-- The nodes of `c₂` into the class `c₁`, and the triggers fired. -/
@[noinline] def moveInto (c₁ c₂ : Nat) (s : EqualityEngine) : Array Nat × EqualityEngine :=
  let finds := s.finds
  let classes := s.triggerClasses
  let s := { s with finds := #[], triggerClasses := #[] }
  let (finds, triggerClasses, fired) :=
    moveClass s.nexts s.nodeTriggers s.triggerNexts c₁ c₂ c₂ finds classes #[]
  (fired, { s with finds, triggerClasses })

/-- `merge`: the class `c₂` into the class `c₁`. Returns the triggers fired. -/
def merge (c₁ c₂ : Nat) : EEM (Array Nat × Bool) := do
  let s ← get
  let n₁ := s.nodes[c₁]!
  let n₂ := s.nodes[c₂]!
  -- the trigger terms of the classes, and their disequalities to propagate
  let ts₁ := s.termTriggers[c₁]!
  let ts₂ := s.termTriggers[c₂]!
  let tags₁ := TSet.tags ts₁
  let tags₂ := TSet.tags ts₂
  let only₁ := tags₁ ^^^ (tags₁ &&& tags₂)
  let only₂ := tags₂ ^^^ (tags₁ &&& tags₂)
  let const₁ := s.isConstant[c₁]!
  let const₂ := s.isConstant[c₂]!
  let (diseqs₂, diseqs₁) ← if !const₁ || !const₂ then do
      let d₂ ← getDisequalities (!const₁) c₂ only₁
      let d₁ ← getDisequalities (!const₂) c₁ only₂
      pure (d₂, d₁)
    else pure (#[], #[])
  let doNotify := find s (s.nodeIds.getD ⟨n₁⟩ 0) == c₁ && find s (s.nodeIds.getD ⟨n₂⟩ 0) == c₂
  -- update the representative of the nodes of class 2, and fire triggers
  let fired ← modifyGet (moveInto c₁ c₂)
  -- update the lookups of the applications using class 2
  if !(← get).isEquality[c₂]! then
    let mut cur := c₂
    repeat
      let mut u := (← get).useLists[cur]!
      while u != 0 do
        let s ← get
        let funId := s.useApps[u - 1]!
        let next := s.useNexts[u - 1]!
        let type := s.appTypes[funId]!
        -- an interpreted application with one more child equal to a constant
        if const₁ && (type == .interpreted || type == .prefixInterpreted) && !s.isInternal[cur]! then
          subtermEvaluates (s.nodeIds.getD ⟨s.nodes[funId]!⟩ funId)
        let s ← get
        let a := find s (s.appFuns[funId]! - 1)
        let b := find s s.appArgs[funId]!
        let other := s.lookup.find (Lookup.key type a b)
        if other == 0 then storeApplicationLookup type a b funId
        else if find s funId != find s (other - 1) then
          enqueue { t1 := funId, t2 := other - 1, type := .congruence, reason := Node.mkTrue }
        u := next
      cur := (← get).nexts[cur]!
      if cur == c₂ then break
  -- merge the rings
  modifyInPlace fun s =>
    let n₁ := s.nexts[c₁]!
    let n₂ := s.nexts[c₂]!
    { s with nexts := (s.nexts.set! c₁ n₂).set! c₂ n₁,
             sizes := s.sizes.set! c₁ (s.sizes[c₁]! + s.sizes[c₂]!) }
  if doNotify then notify (.merge n₁ n₂)
  -- the disequalities of the trigger terms
  if !(← propagateTriggerTermDiseqs only₁ ts₁ diseqs₂) then return (fired, false)
  if !(← propagateTriggerTermDiseqs only₂ ts₂ diseqs₁) then return (fired, false)
  -- the trigger terms of both classes, with a notification for each common tag
  if let some s₂ := ts₂ then
    match ts₁ with
    | none => setTermTriggers c₁ (some s₂)
    | some s₁ =>
      let mut merged : TSet := #[]
      for tag in tagList (tags₁ ||| tags₂) do
        let in₁ := (tags₁ >>> tag) % 2 == 1
        let in₂ := (tags₂ >>> tag) % 2 == 1
        if in₁ then
          merged := merged.push (tag, s₁.get tag)
          if in₂ then
            let s ← get
            if !(← notifyTriggerTermEquality tag s.nodes[s₁.get tag]! s.nodes[s₂.get tag]! true) then
              return (fired, false)
        else merged := merged.push (tag, s₂.get tag)
      if tags₁ != tags₂ then setTermTriggers c₁ (some merged)
  return (fired, true)

/-- `evaluateTerm`: an interpreted application with its children replaced by
their constant representatives, rewritten. -/
def evaluateTerm (id : Nat) : EEM Node := do
  let s ← get
  let t := s.nodes[id]!
  match t with
  | .app op cs =>
    let cs' := cs.map fun c => match s.nodeIds.get? ⟨c⟩ with
      | some i => s.nodes[find s i]!
      | none => c
    rewriteC (.app op cs')
  | _ => return t

/-- `propagate`: process the evaluation queue (`processEvaluationQueue`, the
value of each application added with `addT`) and the merge queue. -/
def propagateWith (addT : Node → EEM Unit) : EEM Unit := do
  if (← get).inPropagate then return
  modifyInPlace fun s => { s with inPropagate := true }
  repeat
    let s ← get
    if s.qhead ≥ s.queue.size && s.evalQueue.isEmpty then break
    if s.done then
      modifyInPlace fun s => { s with queue := #[], qhead := 0, evalQueue := #[] }
      continue
    if !s.evalQueue.isEmpty then
      let q := s.evalQueue
      modifyInPlace fun s => { s with evalQueue := #[] }
      for id in q do
        let v ← evaluateTerm id
        addT v
        let vid ← nodeId v
        enqueue { t1 := id, t2 := vid, type := .constants, reason := Node.mkTrue }
      continue
    let cand := s.queue[s.qhead]!
    modifyInPlace fun s => { s with qhead := s.qhead + 1 }
    let s ← get
    let c₁ := find s cand.t1
    let c₂ := find s cand.t2
    if c₁ == c₂ then continue
    addGraphEdge cand.t1 cand.t2 cand.type cand.reason
    let s ← get
    if s.isConstant[c₁]! && s.isConstant[c₂]! then
      modifyInPlace fun s => { s with done := true, teConflict := true,
                                      assertedEqs := s.assertedEqs.push none }
      note (.constantMerge s.nodes[c₁]! s.nodes[c₂]!)
      continue
    let into :=
      if s.isInternal[c₂]! != s.isInternal[c₁]! then
        if s.isInternal[c₁]! then c₂ else c₁
      else if s.isConstant[c₂]! != s.isConstant[c₁]! then
        if s.isConstant[c₂]! then c₂ else c₁
      else if s.sizes[c₂]! > s.sizes[c₁]! then c₂
      else c₁
    let other := if into == c₂ then c₁ else c₂
    modifyInPlace fun s => { s with assertedEqs := s.assertedEqs.push (some (into, other)) }
    let (fired, ok) ← merge into other
    if !ok then modifyInPlace fun s => { s with done := true }
    for tid in fired do
      if (← get).done then break
      let info := (← get).triggerInfos[tid]!
      let ok ← match info.trigger with
        | .app (.kind .EQUAL) #[lhs, rhs] =>
          if !info.polarity then do
            let original ← nodeId info.trigger
            let l ← nodeId lhs
            let r ← nodeId rhs
            if !(← hasPropagatedDiseqTag lastTag l r) then
              if !(← hasPropagatedDiseq l r) then pushReason original (← get).falseId
              storePropagatedDiseq lastTag l r
              notifyTriggerPredicate info.trigger info.polarity
            else pure true
          else notifyTriggerPredicate info.trigger info.polarity
        | _ => notifyTriggerPredicate info.trigger info.polarity
      if !ok then modifyInPlace fun s => { s with done := true }
  modifyInPlace fun s => { s with inPropagate := false, queue := #[], qhead := 0 }

/-- The node of the operator `f` of an application of kind `k`. A tester's is
not its constructor's: in cvc5 they are different nodes (`is_C` and `C`), and
the tester of `x` must not be the partial application of `C` to `x`. -/
def operatorNode (k : Kind) (f : Node) : Node :=
  if k == .APPLY_TESTER then .app (.kind .APPLY_TESTER) #[f] else f

/-- The operator of an application of a builtin kind (cvc5's `getOperator()`,
a `BUILTIN` node of the kind): an internal node, whose name no input has. -/
def kindOperator (k : Kind) (is : Array Int := #[]) : Node :=
  .var (if is.isEmpty then s!"\u0000op {reprStr k}" else s!"\u0000op {reprStr k} {is}") .boolean

/-- The operator node and the arguments of a congruence application, if `t` is
one. -/
def congruenceApp (t : Node) : EEM (Option (Node × Array Node)) := do
  match t with
  | .app (.node k f) cs =>
    if (← read).congruenceKinds k && cs.size > 0 then return some (operatorNode k f, cs)
    else return none
  | .app (.kind k) cs =>
    let ctx ← read
    if k != .EQUAL && cs.size > 0 && (ctx.congruenceKinds k || ctx.congruenceTerm t) then
      return some (kindOperator k, cs)
    else return none
  | .app (.indexed k is) cs =>
    if (← read).congruenceKinds k && cs.size > 0 then return some (kindOperator k is, cs)
    else return none
  | _ => return none

/-- `addTermInternal`. -/
partial def addTermInternal (t : Node) (isOperator : Bool := false) : EEM Unit := do
  if (← hasTerm t) || (← get).done then return
  let result ← match t with
    | .app (.kind .EQUAL) #[l, r] => do
      addTermInternal l
      addTermInternal r
      let res ← newApplicationNode t (← nodeId l) (← nodeId r) .equality
      modifyInPlace fun s => { s with isInternal := s.isInternal.set! res false,
                                      isConstant := s.isConstant.set! res false }
      pure res
    | _ => do
      -- (an operator is a leaf: a tester's, which has its constructor below it,
      -- must not make the constructor a term)
      match ← (if isOperator then pure none else congruenceApp t) with
      | some (op, cs) =>
        -- APPLY_UF is not an external operator kind: its operator is internal
        addTermInternal op true
        let mut res ← nodeId op
        let ik := (← read).interpretedKinds
        let interp := match t with
          | .app (.kind k) _ => ik k
          | _ => false
        let mut left := cs.size
        for c in cs do
          addTermInternal c
          left := left - 1
          -- (only the last application is `t`; the others are its prefixes)
          let type : AppType := match interp, left with
            | true, 0 => .interpreted
            | true, _ => .prefixInterpreted
            | false, 0 => .uninterpreted
            | false, _ => .prefixUninterpreted
          res ← newApplicationNode t res (← nodeId c) type
        let res' := res
        modifyInPlace fun s => { s with isInternal := s.isInternal.set! res' false,
                                        isConstant := s.isConstant.set! res' (isConstNode t) }
        if interp then
          -- the children not yet equal to constants
          modifyInPlace fun s => { s with toEvaluate := s.toEvaluate.set! res' cs.size }
          for c in cs do
            let s ← get
            if s.isConstant[find s (s.nodeIds.getD ⟨c⟩ 0)]! then subtermEvaluates res'
        pure res
      | none => do
        let res ← newNode t
        modifyInPlace fun s => { s with isInternal := s.isInternal.set! res isOperator,
                                        isConstant := s.isConstant.set! res (!isOperator && isConstNode t) }
        pure res
  match t with
  | .app (.kind .EQUAL) _ => modifyInPlace fun s => { s with isEquality := s.isEquality.set! result true }
  | _ =>
    notify (.newClass t)
    -- constants are trigger terms for every tag (`d_constantsAreTriggers`)
    if (← get).isConstant[result]! then
      setTermTriggers result (some ((Array.range numTags).map (·, result)))
  propagateWith (addTermInternal ·)

/-- `addTerm`. -/
def addTerm (t : Node) : EEM Unit := addTermInternal t

/-- `propagate`. -/
def propagate : EEM Unit := propagateWith addTerm

/-- The initial engine, with `true` and `false` (`init`). Their classes are not
notified, as in cvc5, whose notification class is set after `init`. -/
def init (c : Ctx) : EqualityEngine :=
  let ((), s) := ((do addTerm Node.mkTrue; addTerm Node.mkFalse : EEM Unit).run c).run {}
  { s with trueId := s.nodeIds.getD ⟨Node.mkTrue⟩ 0, falseId := s.nodeIds.getD ⟨Node.mkFalse⟩ 1,
           notes := #[] }

def areEqual (t₁ t₂ : Node) : EEM Bool := do
  let s ← get
  return find s (s.nodeIds.getD ⟨t₁⟩ 0) == find s (s.nodeIds.getD ⟨t₂⟩ 0)

/-- `areDisequal`: with `ensureProof`, the reasons of a deduced disequality are
stored, for its explanation. -/
def areDisequal (t₁ t₂ : Node) (ensureProof : Bool) : EEM Bool := do
  let i₁ ← nodeId t₁
  let i₂ ← nodeId t₂
  if ← hasPropagatedDiseq i₁ i₂ then return true
  let s ← get
  let c₁ := find s i₁
  let c₂ := find s i₂
  if s.isConstant[c₁]! && s.isConstant[c₂]! && c₁ != c₂ then
    if ensureProof then
      pushReason i₁ c₁
      pushReason i₂ c₂
      storePropagatedDiseq lastTag i₁ i₂
    return true
  let falseClass := find s s.falseId
  let check (a b : Nat) (x y : Nat) : EEM Bool := do
    let s ← get
    let e := s.lookup.find (Lookup.key .equality a b)
    if e != 0 then
      let e := e - 1
      if find s e == falseClass then
        if ensureProof then
          let orig := s.app! e
          pushReason x orig.a
          pushReason e s.falseId
          pushReason y orig.b
          storePropagatedDiseq lastTag i₁ i₂
        return true
    return false
  if ← check c₁ c₂ i₁ i₂ then return true
  check c₂ c₁ i₂ i₁

/-- `areEqual`, read off the state. -/
def EqualityEngine.sameClass (s : EqualityEngine) (t₁ t₂ : Node) : Bool :=
  find s (s.nodeIds.getD ⟨t₁⟩ 0) == find s (s.nodeIds.getD ⟨t₂⟩ 0)

/-- `areDisequal` without `ensureProof`, which changes nothing: read off the
state. -/
def EqualityEngine.knownDisequal (s : EqualityEngine) (t₁ t₂ : Node) : Bool :=
  let i₁ := s.nodeIds.getD ⟨t₁⟩ 0
  let i₂ := s.nodeIds.getD ⟨t₂⟩ 0
  if s.propagatedDiseqs.contains (i₁, i₂) then true else
  let c₁ := find s i₁
  let c₂ := find s i₂
  if s.isConstant[c₁]! && s.isConstant[c₂]! && c₁ != c₂ then true else
  let falseClass := find s s.falseId
  let check (a b : Nat) : Bool :=
    let e := s.lookup.find (Lookup.key .equality a b)
    e != 0 && find s (e - 1) == falseClass
  check c₁ c₂ || check c₂ c₁

/-- `addTriggerEqualityInternal`. -/
def addTriggerEqualityInternal (t₁ t₂ trigger : Node) (polarity : Bool) : EEM Unit := do
  if (← get).done then return
  let s ← get
  let c₁ := find s (s.nodeIds.getD ⟨t₁⟩ 0)
  let c₂ := find s (s.nodeIds.getD ⟨t₂⟩ 0)
  modify fun s =>
    let id := s.triggerClasses.size
    let t₁ := s.nodeTriggers[c₁]!
    let t₂ := s.nodeTriggers[c₂]!
    { s with triggerClasses := (s.triggerClasses.push c₁).push c₂,
             triggerNexts := (s.triggerNexts.push t₁).push t₂,
             triggerInfos := (s.triggerInfos.push { trigger, polarity }).push { trigger, polarity },
             nodeTriggers := (s.nodeTriggers.set! c₁ (id + 1)).set! c₂ (id + 2) }

/-- `addTriggerEquality`. -/
def addTriggerEquality (eq : Node) : EEM Unit := do
  let .app (.kind .EQUAL) #[l, r] := eq | return
  if (← get).done then return
  addTermInternal l
  addTermInternal r
  let mut skip := false
  if ← areEqual l r then
    let _ ← notifyTriggerPredicate eq true
    skip := true
  if ← areDisequal l r true then
    let _ ← notifyTriggerPredicate eq false
    skip := true
  if skip then return
  addTermInternal eq
  addTriggerEqualityInternal l r eq true
  addTriggerEqualityInternal eq Node.mkFalse eq false

/-- `addTriggerPredicate`. -/
def addTriggerPredicate (p : Node) : EEM Unit := do
  if let .app (.kind .EQUAL) _ := p then return ← addTriggerEquality p
  if (← get).done then return
  addTermInternal p
  let mut skip := false
  if ← areEqual p Node.mkTrue then
    let _ ← notifyTriggerPredicate p true
    skip := true
  if ← areEqual p Node.mkFalse then
    let _ ← notifyTriggerPredicate p false
    skip := true
  if skip then return
  addTriggerEqualityInternal p Node.mkTrue p true
  addTriggerEqualityInternal p Node.mkFalse p false

/-- `assertEqualityInternal`. -/
def assertEqualityInternal (t₁ t₂ reason : Node) : EEM Unit := do
  if (← get).done then return
  addTermInternal t₁
  addTermInternal t₂
  enqueue { t1 := ← nodeId t₁, t2 := ← nodeId t₂, type := .equality, reason }

/-- `assertPredicate`. -/
def assertPredicate (t : Node) (polarity : Bool) (reason : Node) : EEM Bool := do
  let b := Node.mkBool polarity
  if (← hasTerm t) && (← areEqual t b) then return false
  assertEqualityInternal t b reason
  propagate
  return true

/-- `assertEquality`. The disequality propagation of trigger terms is not
ported (see the module documentation). -/
def assertEquality (eq : Node) (polarity : Bool) (reason : Node) : EEM Bool := do
  let .app (.kind .EQUAL) #[l, r] := eq | return false
  if polarity then
    if (← hasTerm l) && (← hasTerm r) && (← areEqual l r) then return false
    assertEqualityInternal l r reason
    propagate
  else
    if (← hasTerm l) && (← hasTerm r) && (← areDisequal l r false) then return false
    -- `eqNotifyDisequal`, before the disequality is asserted
    notify (.disequal l r reason)
    assertEqualityInternal eq Node.mkFalse reason
    propagate
    if (← get).done then return true
    -- the disequality of the trigger terms of the two classes, for each common tag
    let a ← nodeId l
    let b ← nodeId r
    let eqId ← nodeId eq
    let s ← get
    let ca := find s a
    let cb := find s b
    if s.isConstant[ca]! && s.isConstant[cb]! then return true
    if let (some ta, some tb) := (s.termTriggers[ca]!, s.termTriggers[cb]!) then
      for tag in tagList (TSet.tags (some ta) &&& TSet.tags (some tb)) do
        let aShared := ta.get tag
        let bShared := tb.get tag
        if !(← hasPropagatedDiseqTag tag aShared bShared) then
          if !(← hasPropagatedDiseq aShared bShared) then
            pushReason aShared a
            pushReason bShared b
            pushReason eqId (← get).falseId
          storePropagatedDiseq tag aShared bShared
          let s ← get
          if !(← notifyTriggerTermEquality tag s.nodes[aShared]! s.nodes[bShared]! false) then break
  return true

/-- `addTriggerTerm`: `t` is a trigger term of the theory with tag `tag`. -/
def addTriggerTerm (t : Node) (tag : Nat) : EEM Unit := do
  if (← get).done then return
  addTermInternal t
  let id ← nodeId t
  let s ← get
  let c := find s id
  let ts := s.termTriggers[c]!
  if (TSet.tags ts >>> tag) % 2 == 1 then
    let trig := (ts.getD #[]).get tag
    if id != trig then
      if !(← notifyTriggerTermEquality tag t s.nodes[trig]! true) then
        modify fun s => { s with done := true }
  else
    let diseqs ← getDisequalities (!s.isConstant[c]!) c (tagBit tag)
    let old := ts.getD #[]
    let mut new : TSet := #[]
    for tg in tagList (TSet.tags ts ||| (tagBit tag)) do
      new := new.push (tg, if tg == tag then id else old.get tg)
    setTermTriggers c (some new)
    let _ ← propagateTriggerTermDiseqs (tagBit tag) (some new) diseqs

/-- `addTriggerTerm` of `t` for the tags from the `i`-th on, up to the first that
gives notes, which the owner processes before the next; the next tag. -/
def addTriggerTermsFrom (t : Node) (tags : Array Nat) (i : Nat) : EEM Nat := do
  let mut i := i
  while h : i < tags.size do
    addTriggerTerm t tags[i]
    i := i + 1
    if !(← get).notes.isEmpty then break
  return i

/-- `getExplanation`: the reasons of the merge of `t₁` and `t₂`, appended in
cvc5's order. The cache of pairs explained is not symmetric, as in cvc5 with
proofs on. -/
partial def getExplanation (ee : EqualityEngine) (t₁ t₂ : Nat) :
    StateM (Std.HashSet (Nat × Nat) × Array Node) Unit := do
  if (← get).1.contains (t₁, t₂) then return
  modify fun (c, r) => (c.insert (t₁, t₂), r)
  if t₁ == t₂ then return
  let some path := findPath ee t₁ t₂ | return
  -- from `t₂` back to `t₁`
  for (cur, next, edge) in path.toList.reverse do
    match edge.type with
    | .congruence =>
      let f₁ := ee.app! cur
      let f₂ := ee.app! next
      getExplanation ee f₁.a f₂.a
      getExplanation ee f₁.b f₂.b
    | .reflexivity =>
      let eqId := if cur == ee.trueId then next else cur
      let f := ee.app! eqId
      getExplanation ee f.a f.b
    | .constants =>
      -- the non-constant side's arguments are explained to be the constants
      -- they are equal to
      let interpreted := if isConstNode ee.nodes[cur]! then ee.nodes[next]! else ee.nodes[cur]!
      let args := match interpreted with
        | .app _ cs => cs
        | _ => #[]
      for c in args do
        let cid := ee.nodeIds.getD ⟨c⟩ 0
        getExplanation ee cid (find ee cid)
    | .equality => modify fun (c, r) => (c, r.push edge.reason)

/-- The explanation of the equality or disequality of `t₁` and `t₂`
(`explainEquality`), appended to `out`. -/
def explainEquality (t₁ t₂ : Node) (polarity : Bool) (out : Array Node) : EEM (Array Node) := do
  let ee ← get
  let i₁ := ee.nodeIds.getD ⟨t₁⟩ 0
  let i₂ := ee.nodeIds.getD ⟨t₂⟩ 0
  if polarity then
    return ((getExplanation ee i₁ i₂).run ({}, out)).2.2
  match ee.diseqReasons.get? (i₁, i₂) with
  | none => return out
  | some (lo, hi) =>
    let go : StateM (Std.HashSet (Nat × Nat) × Array Node) Unit := do
      for k in [lo:hi] do
        let (a, b) := ee.deducedReasons[k]!
        getExplanation ee a b
    return (go.run ({}, out)).2.2

/-- The explanation of a predicate's value (`explainPredicate`). -/
def explainPredicate (p : Node) (polarity : Bool) (out : Array Node) : EEM (Array Node) := do
  let ee ← get
  let i := ee.nodeIds.getD ⟨p⟩ 0
  return ((getExplanation ee i (if polarity then ee.trueId else ee.falseId)).run ({}, out)).2.2

/-- The explanation of a literal as cvc5's proof equality engine computes it
(`ProofEqEngine::explainWithProof`): its assumptions, without duplicates, in
order, and without `true` (the reason of an internal fact that has no premise,
which is no free assumption of its proof: `mkScope` drops it). -/
def explainLit (lit : Node) : EEM (Array Node) := do
  let (atom, pol) := match lit with
    | .app (.kind .NOT) #[a] => (a, false)
    | _ => (lit, true)
  let raw ← match atom with
    | .app (.kind .EQUAL) #[l, r] =>
      if l == r then pure #[]
      else do
        if !pol then let _ ← areDisequal l r true
        explainEquality l r pol #[]
    | _ => explainPredicate atom pol #[]
  return raw.foldl (fun acc a => if acc.contains a || a == Node.mkTrue then acc else acc.push a) #[]

/-- The conjunction of the assumptions (`NodeManager::mkAnd`). -/
def mkAnd (as : Array Node) : Node :=
  if as.isEmpty then Node.mkTrue
  else if as.size == 1 then as[0]!
  else Node.mkNode .AND as

/-! ## Context levels -/

/-- The counters now. -/
def counters (s : EqualityEngine) : Counters :=
  { nodes := s.nodes.size, assertedEqs := s.assertedEqs.size, lookups := s.lookup.log.size,
    triggers := s.triggerClasses.size, deducedDiseqs := s.deducedDiseqs.size,
    deducedReasons := s.deducedReasonsSize, propLog := s.propLog.size, tsetLog := s.tsetLog.size,
    evalLog := s.evalLog.size, done := s.done }

/-- Enter a new context level. -/
def push (s : EqualityEngine) : EqualityEngine :=
  let dt := s.dt
  let sets := s.sets
  let strs := s.strings
  let arrs := s.arrays
  let dist := s.distinct
  let s := { s with dt := {}, sets := {}, strings := {}, arrays := {}, distinct := {} }
  { s with saved := s.saved.push (counters s), dt := dt.push, sets := sets.push, strings := strs.push,
           arrays := arrs.push, distinct := dist.push }

/-- The triggers of a node, from the link `t`, back to the class `c`. -/
partial def undoTriggers (nexts : Array Nat) (c t : Nat) (classes : Array Nat) : Array Nat :=
  if t == 0 then classes
  else undoTriggers nexts c nexts[t - 1]! (classes.set! (t - 1) c)

/-- The nodes of the ring of `c`, from `cur`, and their triggers, back to the
class `c`. -/
partial def undoClass (nexts nodeTriggers triggerNexts : Array Nat) (c cur : Nat)
    (finds classes : Array Nat) : Array Nat × Array Nat :=
  let finds := finds.set! cur c
  let classes := undoTriggers triggerNexts c nodeTriggers[cur]! classes
  let cur := nexts[cur]!
  if cur == c then (finds, classes)
  else undoClass nexts nodeTriggers triggerNexts c cur finds classes

/-- `undoMerge`: separate the class `c₂` from the class `c₁` it was merged
into. -/
def undoMerge (s : EqualityEngine) (c₁ c₂ : Nat) : EqualityEngine :=
  -- the same swap of the rings as the merge, and the size back
  let n₁ := s.nexts[c₁]!
  let n₂ := s.nexts[c₂]!
  let finds := s.finds
  let classes := s.triggerClasses
  let s := { s with nexts := (s.nexts.set! c₁ n₂).set! c₂ n₁,
                    sizes := s.sizes.set! c₁ (s.sizes[c₁]! - s.sizes[c₂]!),
                    finds := #[], triggerClasses := #[] }
  let (finds, triggerClasses) :=
    undoClass s.nexts s.nodeTriggers s.triggerNexts c₂ c₂ finds classes
  { s with finds, triggerClasses }

/-- `backtrack`: undo what came after the counters `c`, in cvc5's order. -/
def backtrack (s : EqualityEngine) (c : Counters) : EqualityEngine := Id.run do
  let mut s := s
  if c.assertedEqs < s.assertedEqs.size then
    s := { s with queue := #[], qhead := 0 }
    for k in [0:s.assertedEqs.size - c.assertedEqs] do
      let i := s.assertedEqs.size - 1 - k
      if let some (l, r) := s.assertedEqs[i]! then s := undoMerge s l r
    s := { s with assertedEqs := s.assertedEqs.shrink c.assertedEqs }
    -- (the trees stay as they are but for the edges removed: which node is the
    -- root of a tree does not matter)
    for k in [0:s.edges.size - c.assertedEqs] do
      let e := 2 * (s.edges.size - 1 - k)
      let t₁ := s.targets[e + 1]!
      let child := if s.parents[t₁]! == e + 1 then t₁ else s.targets[e]!
      s := { s with parents := s.parents.set! child 0 }
    s := { s with edges := s.edges.shrink c.assertedEqs, targets := s.targets.shrink (2 * c.assertedEqs) }
  -- the trigger sets of the classes
  if c.tsetLog < s.tsetLog.size then
    for k in [0:s.tsetLog.size - c.tsetLog] do
      let (cls, old) := s.tsetLog[s.tsetLog.size - 1 - k]!
      s := { s with termTriggers := s.termTriggers.set! cls old }
    s := { s with tsetLog := s.tsetLog.shrink c.tsetLog }
  if c.triggers < s.triggerClasses.size then
    for k in [0:s.triggerClasses.size - c.triggers] do
      let i := s.triggerClasses.size - 1 - k
      s := { s with nodeTriggers := s.nodeTriggers.set! s.triggerClasses[i]! s.triggerNexts[i]! }
    s := { s with triggerClasses := s.triggerClasses.shrink c.triggers,
                  triggerNexts := s.triggerNexts.shrink c.triggers,
                  triggerInfos := s.triggerInfos.shrink c.triggers }
  if c.lookups < s.lookup.log.size then s := { s with lookup := s.lookup.shrink c.lookups }
  -- the interpreted applications' counts
  if c.evalLog < s.evalLog.size then
    for k in [0:s.evalLog.size - c.evalLog] do
      let id := s.evalLog[s.evalLog.size - 1 - k]!
      s := { s with toEvaluate := s.toEvaluate.modify id (· + 1) }
    s := { s with evalLog := s.evalLog.shrink c.evalLog, evalQueue := #[] }
  if c.nodes < s.nodes.size then
    for k in [0:s.nodes.size - c.nodes] do
      let i := s.nodes.size - 1 - k
      s := { s with nodeIds := s.nodeIds.erase ⟨s.nodes[i]!⟩ }
      if s.appFuns[i]! != 0 then
        -- remove the application from the use lists of its arguments, b then a
        for x in [s.appArgs[i]!, s.appFuns[i]! - 1] do
          s := { s with useLists := s.useLists.set! x s.useNexts[s.useNexts.size - 1]!,
                        useApps := s.useApps.pop, useNexts := s.useNexts.pop }
    let n := c.nodes
    s := { s with toEvaluate := s.toEvaluate.shrink n }
    s := { s with nodes := s.nodes.shrink n, appTypes := s.appTypes.shrink n, appFuns := s.appFuns.shrink n,
                  appArgs := s.appArgs.shrink n, nodeTriggers := s.nodeTriggers.shrink n,
                  isConstant := s.isConstant.shrink n, isEquality := s.isEquality.shrink n,
                  termTriggers := s.termTriggers.shrink n,
                  isInternal := s.isInternal.shrink n, parents := s.parents.shrink n,
                  finds := s.finds.shrink n, nexts := s.nexts.shrink n, sizes := s.sizes.shrink n,
                  useLists := s.useLists.shrink n }
  if c.deducedDiseqs < s.deducedDiseqs.size then
    for k in [0:s.deducedDiseqs.size - c.deducedDiseqs] do
      let i := s.deducedDiseqs.size - 1 - k
      let (a, b) := s.deducedDiseqs[i]!
      s := { s with diseqReasons := (s.diseqReasons.erase (a, b)).erase (b, a) }
    s := { s with deducedReasons := s.deducedReasons.shrink c.deducedReasons,
                  deducedDiseqs := s.deducedDiseqs.shrink c.deducedDiseqs }
  s := { s with deducedReasonsSize := c.deducedReasons }
  -- the propagated disequalities, a context-dependent map
  if c.propLog < s.propLog.size then
    for k in [0:s.propLog.size - c.propLog] do
      let i := s.propLog.size - 1 - k
      let (key, old) := s.propLog[i]!
      s := { s with propagatedDiseqs := match old with
        | some v => s.propagatedDiseqs.insert key v
        | none => s.propagatedDiseqs.erase key }
    s := { s with propLog := s.propLog.shrink c.propLog }
  return { s with done := c.done }

/-- Return to context level `k`: restore the counters saved when leaving it. -/
def popTo (s : EqualityEngine) (k : Nat) : EqualityEngine :=
  if h : k < s.saved.size then
    let c := s.saved[k]
    -- `s` is consumed by the update, so that `backtrack` updates in place
    let dt := s.dt
    let sets := s.sets
    let strs := s.strings
    let arrs := s.arrays
    let dist := s.distinct
    let s := backtrack { s with saved := s.saved.shrink k, dt := {}, sets := {}, strings := {}, arrays := {},
                                distinct := {} } c
    { s with dt := dt.popTo k, sets := sets.popTo k, strings := strs.popTo k, arrays := arrs.popTo k,
             distinct := dist.popTo k }
  else s

end Telos.Solver.Uf.EE
