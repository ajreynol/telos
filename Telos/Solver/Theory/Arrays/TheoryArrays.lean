import Telos.Solver.Theory.Uf.EqualityEngine
import Telos.Solver.Theory.Uf.TheoryUf
import Telos.Rewriter.Rewrite

/-!
# The theory of arrays

A port of cvc5's `TheoryArrays` (`src/theory/arrays/theory_arrays.cpp`), with its
`ArrayInfo` and inference manager, with the central equality engine, in the
configuration of safe mode and cvc5's defaults: no constant arrays (`store_all`
and `eqrange` are outside safe mode), no weak equivalence
(`--arrays-weak-equiv`), the optimization of linear arrays
(`--arrays-optimize-linear`), eager index splitting (`--arrays-eager-index`),
lemmas not eager (`--arrays-eager-lemmas`), and propagation level 2
(`--arrays-prop`). Its state is the equality engine's field `arrays`
(`Telos/Solver/Theory/Arrays/State.lean`).

The theory reasons by the read-over-write rule: for `a = (store b i v)`,
`(select a i) = v` (`ARRAYS_READ_OVER_WRITE_1`, asserted when the store is
registered), and `(select a j) = (select b j)` unless `i = j`
(`ARRAYS_READ_OVER_WRITE`). Each class of arrays has the indices read from it,
the stores in it and the stores of it (`Info`); when a read, a store or a merge
of classes brings a store and an index together, a lemma `(a, b, i, j)` is
considered (`queueRowLemma`):
- if `i` and `j` are disequal, `(select a j) = (select b j)` is a fact
  (`propagateRowLemma`); if the reads are disequal, `j = i` is
  (`ARRAYS_READ_OVER_WRITE_CONTRA`);
- if a read is missing, a decision on `i = j` is requested, `true` first
  (eager index splitting), and the lemma is queued, to be sent at full effort
  (`dischargeLemmas`) unless it is redundant by then;
- otherwise the lemma `(=> (not (= i j)) (= (select a j) (select b j)))` is
  sent at once, unless rewriting makes it trivial (`ARRAYS_EQ_TAUTOLOGY`).
A store of a class that is not linear (two stores merged in it) also considers
the indices of the arrays it stores into.

A disequality of arrays `(not (= a b))` gives the extensionality lemma
`(=> (not (= a b)) (not (= (select a k) (select b k))))` for the skolem
`k = (@array_deq_diff a b)` (`ARRAYS_EXT`), and the disequality of the reads
as a fact when both reads exist.

The theory reacts to the central equality engine's notifications while it
propagates (`eqNotifyNewClass`, `eqNotifyMerge`), through the engine's hook
(`onNote`). Its facts, lemmas and conflicts are the engine's notes; the
decisions it requests are left to the engine (`pendingDecisions`), which has the
SAT solver. Its full-effort check runs in the theory engine's monad, through
`Ops`, so that each lemma is sent, and its atoms preregistered, before the next.
-/

namespace Telos.Solver.Arrays

open Uf.EE

def arraysTheory : Theory := .THEORY_ARRAYS

def st : EEM State := return (← get).arrays

/-- `getRepresentative`: the representative of a term, or the term if the
engine does not have it. -/
def rep (n : Node) : EEM Node := do
  let s ← get
  match s.nodeIds.get? ⟨n⟩ with
  | some i => return s.nodes[find s i]!
  | none => return n

def inConflict : EEM Bool := return (← get).teConflict

/-- Whether a term is an array. -/
def isArray (n : Node) : Bool :=
  match n.typeHint with
  | some (.array _ _) => true
  | _ => false

def mkSelect (a i : Node) : Node := Node.mkNode .SELECT #[a, i]

/-- `areEqual` of two terms of the engine (false for one it does not have). -/
def areEq (a b : Node) : EEM Bool := do
  if a == b then return true
  if (← hasTerm a) && (← hasTerm b) then areEqual a b else return false

/-- `areDisequal` of two terms of the engine. -/
def areDiseq (a b : Node) (ensureProof : Bool := false) : EEM Bool := do
  if a == b then return false
  if (← hasTerm a) && (← hasTerm b) then areDisequal a b ensureProof else return false

/-- The rewrite of a term built during solving. -/
def rw (t : Node) : EEM Node := do
  return Telos.rewrite t { (← read).order with fresh := (← get).freshIds }

/-! ## The inference manager -/

/-- Whether a literal holds in the engine (`ProofEqEngine::holds`). -/
def holds (atom : Node) (pol : Bool) : EEM Bool := do
  match atom with
  | .app (.kind .EQUAL) #[a, b] =>
    if !(← hasTerm a) || !(← hasTerm b) then return false
    if pol then areEqual a b else areDisequal a b false
  | _ =>
    if !(← hasTerm atom) then return false
    areEqual atom (if pol then Node.mkTrue else Node.mkFalse)

/-- `InferenceManager::assertInference` (`assertInternalFact`): the fact is
asserted to the engine with its explanation as its reason, unless it holds
already. -/
def assertInference (atom : Node) (pol : Bool) (id : String) (exp : Node) : EEM Unit := do
  let conc := if pol then atom else Node.notNode atom
  note (.fact arraysTheory id conc exp)
  if !(← holds atom pol) then
    -- (with the premises of the edge it makes)
    modifyArrays fun s => { s with facts := addFact s.facts conc id exp }
    let _ ← assertEquality atom pol exp

/-- `InferenceManager::arrayLemma`: the lemma `(=> exp conc)`. (The arrays'
inference manager does not cache lemmas: the same may be sent again.) -/
def arrayLemma (conc : Node) (id : String) (exp : Node) : EEM Bool := do
  note (.lemma arraysTheory id (Node.mkNode .IMPLIES #[exp, conc]))
  return true

/-- A decision on `(= i j)`, `true` first, requested of the engine
(`Valuation::ensureLiteral`, `preferPhase`, `d_decisionRequests`). -/
def requestDecision (eq : Node) : EEM Unit :=
  modifyArrays fun s => { s with pendingDecisions := s.pendingDecisions.push eq }

/-! ## Registration and the read-over-write lemmas -/

/-- A list of the `Info` of `a` as it is now (cvc5 iterates its lists by
index, and a list may grow during the iteration). -/
def listOf (a : Node) (f : Field) : EEM (Array Node) := do
  let i := (← st).infoOf a
  return match f with
    | .indices => i.indices
    | .stores => i.stores
    | .inStores => i.inStores

def isNonLinear (a : Node) : EEM Bool := return ((← st).infoOf a).nonLinear

/-- The class is treated as not linear: it is, or the optimization of linear
arrays is off. -/
def notLinear (a : Node) : EEM Bool := return !(← st).optLinear || ((← st).infoOf a).nonLinear

mutual
  /-- `preRegisterTermInternal`. An array term is in the classes of the arrays
  that may become equal from the start (a term that is not in the union-find
  is its own class). -/
  partial def preRegisterTermInternal (node : Node) : EEM Unit := do
    if ← inConflict then return
    if let .app (.kind .EQUAL) _ := node then
      Uf.addTriggerPredicate node
      return
    if ← hasTerm node then return
    addTerm node
    match node with
    | .app (.kind .SELECT) #[arr, idx] =>
      let store ← rep arr
      modifyArrays (·.addTo store .indices idx)
      -- the read, by its index when it is a constant (for the care graph)
      let index ← rep idx
      if index.isConst then
        modifyArrays fun s => { s.pushConstRead index node with constReadsList := s.constReadsList.push node }
      else
        modifyArrays fun s => { s with reads := s.reads.push node }
      checkRowForIndex idx store
    | .app (.kind .STORE) #[b, i, v] =>
      let a ← rep b
      modifyArrays (·.mayMerge node a)
      let ni := mkSelect node i
      if !(← hasTerm ni) then preRegisterTermInternal ni
      -- RIntro1
      assertInference (Node.eqNode ni v) true "ARRAYS_READ_OVER_WRITE_1" Node.mkTrue
      modifyArrays fun s => (s.addTo node .stores node).addTo a .inStores node
      checkStore node
    | _ => pure ()

  /-- `checkStore`: a store, against the indices read from its array, if that
  array's class is not linear. -/
  partial def checkStore (a : Node) : EEM Unit := do
    let .app (.kind .STORE) #[b, i, _] := a | return
    let brep ← rep b
    if !(← notLinear brep) then return
    let mut k := 0
    repeat
      let js ← listOf brep .indices
      if h : k < js.size then
        let j := js[k]
        k := k + 1
        if i == j then continue
        queueRowLemma (a, b, i, j)
      else break

  /-- `checkRowForIndex`: a new index `i` of the class `a`, against its stores,
  and its stores' arrays' stores if it is not linear. -/
  partial def checkRowForIndex (i a : Node) : EEM Unit := do
    let mut k := 0
    repeat
      let stores ← listOf a .stores
      if h : k < stores.size then
        let store := stores[k]
        k := k + 1
        let .app (.kind .STORE) #[b, j, _] := store | continue
        if i == j then continue
        queueRowLemma (store, b, j, i)
      else break
    if !(← notLinear a) then return
    k := 0
    repeat
      let instores ← listOf a .inStores
      if h : k < instores.size then
        let store := instores[k]
        k := k + 1
        let .app (.kind .STORE) #[b, j, _] := store | continue
        if i == j then continue
        queueRowLemma (store, b, j, i)
      else break

  /-- `propagateRowLemma`: `(select a j) = (select b j)` if `i` and `j` are
  disequal, or `j = i` if the reads are disequal. -/
  partial def propagateRowLemma (lem : Row) : EEM Unit := do
    let (a, b, i, j) := lem
    if (← areEq a b) || (← areEq i j) then return
    let aj := mkSelect a j
    let bj := mkSelect b j
    let ajExists ← hasTerm aj
    let bjExists ← hasTerm bj
    let bothExist := ajExists && bjExists
    -- (`--arrays-prop` is 2: the reads are made if they do not exist)
    if ← areDiseq i j true then
      let reason := if i.isConst && j.isConst then Node.mkTrue else Node.notNode (Node.eqNode i j)
      if !ajExists then preRegisterTermInternal aj
      if !bjExists then preRegisterTermInternal bj
      assertInference (Node.eqNode aj bj) true "ARRAYS_READ_OVER_WRITE" reason
      return
    if bothExist && (← areDiseq aj bj true) then
      let reason := if aj.isConst && bj.isConst then Node.mkTrue else Node.notNode (Node.eqNode aj bj)
      assertInference (Node.eqNode j i) true "ARRAYS_READ_OVER_WRITE_CONTRA" reason

  /-- The lemma `(a, b, i, j)` with both reads in the engine (the end of
  `queueRowLemma` and the body of `dischargeLemmas`): the reads' rewrites made
  equal to them (`ARRAYS_EQ_TAUTOLOGY`), and the lemma, unless rewriting makes
  it trivial. Whether a lemma was sent. -/
  partial def addRowLemma (lem : Row) (ajExists bjExists : Bool) : EEM Bool := do
    let (a, b, i, j) := lem
    let aj := mkSelect a j
    let bj := mkSelect b j
    let aj2 ← rw aj
    if aj != aj2 then
      if !ajExists then preRegisterTermInternal aj
      if !(← hasTerm aj2) then preRegisterTermInternal aj2
      assertInference (Node.eqNode aj aj2) true "ARRAYS_EQ_TAUTOLOGY" Node.mkTrue
    let bj2 ← rw bj
    if bj != bj2 then
      if !bjExists then preRegisterTermInternal bj
      if !(← hasTerm bj2) then preRegisterTermInternal bj2
      assertInference (Node.eqNode bj bj2) true "ARRAYS_EQ_TAUTOLOGY" Node.mkTrue
    if aj2 == bj2 then return false
    let eq1 := Node.eqNode aj2 bj2
    if (← rw eq1) == Node.mkTrue then
      if !(← hasTerm aj2) then preRegisterTermInternal aj2
      if !(← hasTerm bj2) then preRegisterTermInternal bj2
      assertInference eq1 true "ARRAYS_EQ_TAUTOLOGY" Node.mkTrue
      return false
    let eq2 := Node.eqNode i j
    if (← rw eq2) == Node.mkTrue then
      assertInference eq2 true "ARRAYS_EQ_TAUTOLOGY" Node.mkTrue
      return false
    modifyArrays fun s => { s with rowAdded := s.rowAdded.insert lem.key }
    -- (the reads as built, not rewritten: the theory preprocessor rewrites)
    arrayLemma (Node.eqNode aj bj) "ARRAYS_READ_OVER_WRITE" (Node.notNode eq2)

  /-- `queueRowLemma`. -/
  partial def queueRowLemma (lem : Row) : EEM Unit := do
    if (← inConflict) || (← st).rowAdded.contains lem.key then return
    let (a, b, i, j) := lem
    if (← areEq a b) || (← areEq i j) then return
    let aj := mkSelect a j
    let bj := mkSelect b j
    let ajExists ← hasTerm aj
    let bjExists ← hasTerm bj
    let bothExist := ajExists && bjExists
    propagateRowLemma lem
    -- prefer the equality of the indices, so as not to make new reads
    if (← st).eagerIndex && !bothExist && !(← areDiseq i j) then requestDecision (Node.eqNode i j)
    if bothExist then
      let _ ← addRowLemma lem ajExists bjExists
    else
      modifyArrays fun s => { s with rowQueue := s.rowQueue.push lem }

  /-- `checkRowLemmas`: `a` just became equal to `b`, so the indices of `a`
  meet the stores of `b`. -/
  partial def checkRowLemmas (a b : Node) : EEM Unit := do
    let ia ← listOf a .indices
    let stb ← listOf b .stores
    for i in ia do
      for store in stb do
        let .app (.kind .STORE) #[c, j, _] := store | continue
        queueRowLemma (store, c, j, i)
    if !(← notLinear b) then return
    let ia ← listOf a .indices
    let instb ← listOf b .inStores
    for i in ia do
      for store in instb do
        let .app (.kind .STORE) #[c, j, _] := store | continue
        queueRowLemma (store, c, j, i)

  /-- `setNonLinear`: the class `a` and the arrays its stores store into are
  not linear, and the lemmas ignored for them are considered. -/
  partial def setNonLinear (a : Node) : EEM Unit := do
    if ← isNonLinear a then return
    modifyArrays (·.setNonLinear a)
    let mut k := 0
    repeat
      let sts ← listOf a .stores
      if h : k < sts.size then
        let store := sts[k]
        k := k + 1
        if let .app (.kind .STORE) #[c, _, _] := store then setNonLinear c
      else break
    let ia ← listOf a .indices
    let inst ← listOf a .inStores
    for i in ia do
      for store in inst do
        let .app (.kind .STORE) #[c, j, _] := store | continue
        queueRowLemma (store, c, j, i)
end

/-- `mergeArrays`: the classes `a` (the new representative) and `b` of arrays
were merged. -/
def mergeArrays (a b : Node) : EEM Unit := do
  if ← inConflict then return
  let a ← rep a
  -- `--arrays-optimize-linear`
  if (← st).optLinear then
    let aNL ← isNonLinear a
    let bNL ← isNonLinear b
    if aNL then
      if !bNL then setNonLinear b
    else if bNL then setNonLinear a
    else
      let astores ← listOf a .stores
      let bstores ← listOf b .stores
      if !astores.isEmpty && !bstores.isEmpty then
        setNonLinear a
        setNonLinear b
  modifyArrays (·.mayMerge a b)
  checkRowLemmas a b
  checkRowLemmas b a
  -- `mergeInfo`: the lists of `b` added to those of `a`
  let ib := (← st).info? b
  if let some ib := ib then
    for x in ib.indices do modifyArrays (·.addTo a .indices x)
    for x in ib.stores do modifyArrays (·.addTo a .stores x)
    for x in ib.inStores do modifyArrays (·.addTo a .inStores x)

/-! ## Facts and notifications -/

/-- `notifyFact` of an asserted fact: a disequality of arrays gives the
extensionality lemma (`ARRAYS_EXT`), and the disequality of the reads at the
skolem when both exist. -/
def notifyFact (atom : Node) (pol : Bool) (fact : Node) : EEM Unit := do
  let .app (.kind .EQUAL) #[a, b] := atom | return
  if pol || !isArray a || (← inConflict) then return
  -- `getSkolem`
  let k := Node.skolem .ARRAY_DEQ_DIFF #[a, b]
  preRegisterTermInternal k
  let ak := mkSelect a k
  let bk := mkSelect b k
  let eq := Node.eqNode ak bk
  if (← hasTerm ak) && (← hasTerm bk) then
    assertInference eq false "ARRAYS_EXT" fact
  let _ ← arrayLemma (Node.notNode eq) "ARRAYS_EXT" fact

/-- `Theory::check`'s processing of one fact: the constants of an equality
added (`preNotifyFact`), the fact asserted to the engine with itself as its
reason, then notified. -/
def assertFact (fact : Node) : EEM Unit := do
  let (atom, pol) := match fact with
    | .app (.kind .NOT) #[a] => (a, false)
    | _ => (fact, true)
  match atom with
  | .app (.kind .EQUAL) #[l, r] =>
    if !(← hasTerm l) then addTerm l
    if !(← hasTerm r) then addTerm r
    let _ ← assertEquality atom pol fact
  | _ => let _ ← assertPredicate atom pol fact
  notifyFact atom pol fact

/-- `preRegisterTerm`: a read of Booleans is a trigger predicate too. -/
def preRegisterTerm (n : Node) : EEM Unit := do
  preRegisterTermInternal n
  if let .app (.kind .SELECT) _ := n then
    if n.typeHint == some .boolean then Uf.addTriggerPredicate n

/-- `notifySharedTerm`. -/
def notifySharedTerm (t : Node) : EEM Unit :=
  modifyArrays fun s =>
    if isArray t then
      if s.sharedArraySet.contains ⟨t⟩ then s
      else { s with sharedArrays := s.sharedArrays.push t, sharedArraySet := s.sharedArraySet.insert ⟨t⟩ }
    else s.setSharedTerms

/-- The theory's handling of the central equality engine's notifications
(`NotifyClass`): a merge of arrays. (A new class is in the union-find of the
arrays that may become equal from the start; cvc5's `preRegisterTermInternal`
of a term the engine has does nothing else.) -/
def handle : Note → EEM Unit
  | .merge t₁ t₂ => if isArray t₁ then mergeArrays t₁ t₂ else pure ()
  | _ => pure ()

/-- The hook of the central equality engine (`Uf.EE.Ctx.onNote`). -/
def onNote (c : Ctx) (n : Note) (ee : EqualityEngine) : EqualityEngine :=
  if ee.arrays.enabled then (((handle n).run c).run ee).2 else ee

/-- The kinds the theory adds to the equality engine (`finishInit`): `select`
(`store` is not a congruence kind, `d_ccStore` is off). -/
def congruenceKind (k : Kind) : Bool := k == .SELECT

/-! ## The full-effort check -/

/-- What the check needs from the theory engine. -/
structure Ops (m : Type → Type) where
  /-- Run an operation of the equality engine, process its notes, and register
  the atoms of the lemmas sent (`TheoryEngine::lemma`). -/
  run : {α : Type} → EEM α → m α

/-- One lemma of the queue (an iteration of `dischargeLemmas`): whether a
lemma was sent, or `none` if the theory is in conflict. -/
def dischargeOne (l : Row) : EEM (Option Bool) := do
  if (← st).rowAdded.contains l.key then return some false
  let (a, b, i, j) := l
  let aj := mkSelect a j
  let bj := mkSelect b j
  let ajExists ← hasTerm aj
  let bjExists ← hasTerm bj
  -- a redundant lemma
  if !(← hasTerm i) || !(← hasTerm j) || (← areEqual i j) || !(← hasTerm a) || !(← hasTerm b) ||
      (← areEqual a b) || (ajExists && bjExists && (← areEqual aj bj)) then
    return some false
  propagateRowLemma l
  if ← inConflict then return none
  some <$> addRowLemma l ajExists bjExists

section
variable {m : Type → Type} [Monad m] (ops : Ops m)

/-- `dischargeLemmas`: the lemmas queued now, in order, each sent (and its atoms
registered) in turn. Whether a lemma was sent, or the theory is in conflict. -/
def dischargeLemmas : m Bool := do
  let sz ← ops.run do let s ← st; return s.rowQueue.size - s.rowHead
  let mut added := false
  for _ in [0:sz] do
    let some l ← ops.run do
        let s ← st
        let l := s.rowQueue[s.rowHead]?
        modifyArrays fun s => { s with rowHead := s.rowHead + 1 }
        return l
      | break
    match ← ops.run (dischargeOne l) with
    | none => return true
    | some true => added := true
    | some false => pure ()
  return added

/-- `postCheck` at full effort: the queued lemmas are discharged, until one is
sent or the queue is empty. -/
def postCheck : m Unit := do
  repeat
    let s ← ops.run st
    if (← ops.run inConflict) || s.rowHead ≥ s.rowQueue.size then break
    if ← dischargeLemmas ops then break

end

end Telos.Solver.Arrays
