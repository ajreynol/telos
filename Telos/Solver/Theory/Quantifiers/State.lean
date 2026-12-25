import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.Key
import Telos.Core.Node.FastType
import Telos.Core.Node.NodeOrder
import Telos.Solver.Theory.Event
import Telos.Rewriter.Rewrite
import Telos.Rewriter.Theory.Quantifiers
import Telos.Preprocess.Options
import Telos.Solver.Theory.Quantifiers.FiniteModel
import Telos.Solver.Theory.Quantifiers.Mbqi

/-!
# The state of the quantifiers engine

The state of cvc5's quantifiers engine (`src/theory/quantifiers/`), in the
configuration of safe mode (`docs/theory-engine-plan.md`, Stage 10): its
registry and first-order model (the quantified formulas registered and
asserted, and their order of relevance), the skolemization and the
instantiation manager's record, and the term database (`TermDb`: the terms of
each operator, the relevant terms, the inactive, congruent ones), with the
data of a round of checks (the term index of each operator, the relevant
domains).

The parts on the SAT context (cvc5's `context::CD*`) are undone on
backtracking, through a trail: the terms processed and their lists by
operator, the inactive and the relevant terms, the asserted quantified
formulas, and whether a conflicting instance was found. The parts on the user
context (the registered and skolemized formulas, the instantiations recorded)
and the plain ones (the order of relevance) are not.

The equality engine is seen through `Ctx`: its terms, representatives,
(dis)equalities, its classes, and cvc5's node order (`TNode`'s `<`, by node
id), which orders the term index as cvc5's `std::map`s do.
-/

namespace Telos.Solver.Quantifiers

/-- What the quantifiers engine sees of the rest of the engine. -/
structure Ctx where
  hasTerm : Node → Bool
  rep : Node → Node
  areEqual : Node → Node → Bool
  areDisequal : Node → Node → Bool
  /-- cvc5's node order (by node id). -/
  lt : Node → Node → Bool
  /-- The representatives of the equality engine's classes, in its order
  (`EqClassesIterator`). -/
  reps : Thunk (Array Node)
  /-- The rewriter, without a cache: for the few pure uses. -/
  rewrite : Node → Node
  /-- `rewrite`, with the rewriter's cache (`rewriteCertCached`): the rewrite,
  and the cache after it. -/
  rewriteCached : Telos.Cache → Node → Node × Telos.Cache
  /-- The terms of the class of a representative, in the equality engine's
  order (`EqClassIterator`). -/
  members : Node → Array Node := fun n => #[n]
  /-- cvc5's node order (`NodeOrder`, without the nodes made while solving),
  to which an instance's nodes are added before it is rewritten. -/
  order : NodeOrder := {}
  /-- `order`, with the nodes made while solving. -/
  orderNow : NodeOrder := {}
  /-- The model at last call: the value of an integer term, and of a formula. -/
  modelInt : Node → Option Int := fun _ => none
  modelBool : Node → Option Bool := fun _ => none
  /-- The finite candidate model and the ground representatives of its elements. -/
  finiteModel : Option (Thunk (Model × Array (Node × MVal))) := none
  /-- The ground candidate, including the UF tables, for user bounded quantifiers. -/
  boundedModel : Option (Thunk Model) := none
  /-- Check a universal formula against the candidate model. -/
  mbqi : Option (Node → Mbqi.Answer) := none
  /-- The value of a term in the model, as a constant. -/
  modelConst : Node → Option Node := fun _ => none
  /-- The facts asserted to a theory. -/
  factsOf : Theory → Array Node := fun _ => #[]
  /-- The formulas of a lemma after `TheoryPreprocessor::preprocessLemma`: it,
  and those of its skolems, and their rewrites. The engine numbers the nodes of
  the run after it, so the numbers so far are given. -/
  preprocess : FreshIds → Node → Array Node := fun _ n => #[n]
  /-- Counterexample-guided instantiation (`cegqi`). -/
  cegqi : Bool := false
  /-- Pure bit-vector logic allows model values at full CEGQI effort. -/
  pureBv : Bool := false
  /-- In pure arithmetic and pure bit-vector logics with CEGQI, cvc5 runs
  E-matching at last call and disables `inst-no-entail`. -/
  instLastCallOnly : Bool := false
  /-- Conflict-based instantiation (`cbqi`). -/
  cbqi : Bool := true
  strictUserPatterns : Bool := false
  /-- Enumerative instantiation (`--enum-inst`, `Telos/Solver/Theory/Quantifiers/InstStrategyEnum.lean`), and its
  enumeration by the sum of the indices (`--enum-inst-sum`). -/
  enumInst : Bool := false
  enumInstSum : Bool := false
  quantDsplit : Preprocess.QuantDsplitMode := .disabled

/-- `InstantiationEngine::checkOwnership` for `user-pat=strict`. -/
def Ctx.userPatternsOwn (c : Ctx) (q : Node) : Bool :=
  c.strictUserPatterns && (QuantifiersRewriter.pats? q).any QuantifiersRewriter.hasPattern

/-- `TNodeTrie`: its children (or, at a leaf, the term), in cvc5's node order. -/
inductive Trie where
  | mk (data : Array (Node × Trie))
  deriving Inhabited

namespace Trie

def data : Trie → Array (Node × Trie)
  | .mk d => d

def empty : Trie := .mk #[]

/-- `search` by `lt` alone. -/
def searchLt (lt : Node → Node → Bool) (d : Array (Node × Trie)) (k : Node) : Nat × Bool := Id.run do
  let mut lo := 0
  let mut hi := d.size
  while lo < hi do
    let mid := (lo + hi) / 2
    let km := d[mid]!.1
    if km == k then return (mid, true)
    if lt km k then lo := mid + 1 else hi := mid
  return (lo, false)

/-- The position of `k` in `d` (sorted by `lt`), or where it goes. Two nodes are
told apart at once, where `lt` looks up the numbers of both, so a short `d` is
looked through; almost all are short. -/
def search (lt : Node → Node → Bool) (d : Array (Node × Trie)) (k : Node) : Nat × Bool :=
  match if d.size ≤ 256 then d.findIdx? (·.1 == k) else none with
  | some i => (i, true)
  | none => searchLt lt d k

/-- The position of `k` in `d`, if it is there. -/
def index? (lt : Node → Node → Bool) (d : Array (Node × Trie)) (k : Node) : Option Nat :=
  if d.size ≤ 256 then d.findIdx? (·.1 == k) else
  let (i, found) := searchLt lt d k
  if found then some i else none

/-- The child at `k`. -/
def find? (lt : Node → Node → Bool) (t : Trie) (k : Node) : Option Trie :=
  (index? lt t.data k).map (t.data[·]!.2)

/-- `addOrGetTerm`: the term indexed by `reps`, or `n`, added. -/
partial def addOrGetTerm (lt : Node → Node → Bool) (t : Trie) (n : Node) (reps : List Node) : Trie × Node :=
  match reps with
  | [] =>
    match t.data[0]? with
    | some (m, _) => (t, m)
    | none => (.mk #[(n, empty)], n)
  | r :: rs =>
    let d := t.data
    let (i, found) := search lt d r
    -- (the child is taken out of `d`, so that it is updated in place)
    let (child, d) := if found then
        let ((_, child), d) := d.swapAt! i (r, empty)
        (child, d)
      else (empty, d)
    let (child, m) := addOrGetTerm lt child n rs
    let d := if found then d.set! i (r, child) else d.insertIdx! i (r, child)
    (.mk d, m)

/-- `existsTerm`. -/
def existsTerm (lt : Node → Node → Bool) (t : Trie) (reps : List Node) : Option Node := do
  let leaf ← reps.foldlM (fun t r => t.find? lt r) t
  return (← leaf.data[0]?).1

end Trie

/-- An entry of the trail. -/
inductive Undo where
  | processed (k : Key)
  | opTerm (op : Key)
  | typeTerm (T : Option TypeNode)
  | newOp
  | inactive (k : Key)
  | hasTerm (k : Key)
  | asserted
  | conflictInst
  deriving Inhabited

/-- A pending lemma of the quantifiers' inference manager: its inference and
the lemma. -/
structure Lemma where
  id : String
  lem : Node
  /-- For its certificate: the instance `(q, t₁, …, tₙ)` and the lemma before
  its rewrite, or the formula skolemized. -/
  inst : Option (Node × Array Node × Node) := none
  skolemize : Option Node := none
  /-- The left side of a dynamic datatype split, with the split variable first. -/
  dsplit : Option Node := none
  /-- The counterexample literal, which gets its SAT literal before the lemma's. -/
  ceGuard : Option Node := none
  /-- The order the lemma was rewritten at. -/
  order : Option NodeOrder := none
  deriving Inhabited

structure State where
  /-- `TermDb::d_processed` (SAT context). -/
  processed : Std.HashSet Key := {}
  /-- `d_opMap`: the terms of each match operator, in order (SAT context). -/
  opTerms : Std.HashMap Key (Array Node) := {}
  /-- `d_typeMap`: the terms of each type, in order (SAT context). -/
  typeTerms : Std.HashMap (Option TypeNode) (Array Node) := {}
  /-- `d_ops` (SAT context). -/
  ops : Array Node := #[]
  /-- `d_inactive_map` (SAT context). -/
  inactive : Std.HashSet Key := {}
  /-- `d_has_map`, the relevant terms (SAT context). -/
  hasMap : Std.HashSet Key := {}
  /-- `d_par_op_map`: the operator of the applications of a parametric kind,
  by the type of their first argument (a term, the first met). -/
  parOp : Std.HashMap (Kind × Option Key × Option TypeNode) Node := {}
  /-- `d_quants_prereg`, `d_quants` (user context). -/
  preregistered : Std.HashSet Key := {}
  registered : Std.HashSet Key := {}
  /-- `FirstOrderModel::d_forall_asserts` (SAT context). -/
  asserted : Array Node := #[]
  /-- `d_forall_rlv_vec`, `d_last_forall_rlv`. -/
  rlvVec : Array Node := #[]
  lastRlv : Option Node := none
  /-- `Skolemize::d_skolemized` (user context). -/
  skolemized : Std.HashSet Key := {}
  /-- The instantiations recorded, `(q, t₁, …, tₙ)` (user context). -/
  insts : Std.HashSet Key := {}
  /-- `d_conflictInst` (SAT context). -/
  conflictInst : Bool := false
  /-- The lemmas sent, by node (the inference manager's cache, user context). -/
  lemmaCache : Std.HashSet Key := {}
  /-- Whether there are instantiation constants (`Telos/Solver/Theory/Quantifiers/Cegqi/InstStrategyCegqi.lean`), and the terms
  known to have one or not. -/
  anyInstConst : Bool := false
  instConsts : Std.HashMap Key Bool := {}
  /-- `d_ierCounter`, `d_ierCounterLc`, `d_ierCounterLastLc`. -/
  ierCounter : Nat := 0
  ierCounterLc : Nat := 0
  ierCounterLastLc : Nat := 0
  trail : Array Undo := #[]
  /-- The state of the decision strategy of each range of bounded integers
  (`Eng.bintRanges`, `DecisionStrategyFmf`): whether its current literal is
  true, and its index (SAT context); a range with no entry is at `(false, 0)`. -/
  bint : Array (Bool × Nat) := #[]
  bintSaved : Array (Array (Bool × Nat)) := #[]
  /-- The trail and list sizes saved at each push. -/
  saved : Array (Nat × Nat × Nat) := #[]
  /-- The solver's rewrite cache, lent to the quantifiers engine while it runs
  (`quantRun`). -/
  rwc : RwCache := {}
  deriving Inhabited

namespace State

/-- Record a trail entry. -/
def log (s : State) (u : Undo) : State := { s with trail := s.trail.push u }

def push (s : State) : State :=
  { s with saved := s.saved.push (s.trail.size, s.ops.size, s.asserted.size),
           bintSaved := s.bintSaved.push s.bint }

/-- Undo back to the push of level `k`. -/
def popTo (s : State) (k : Nat) : State := Id.run do
  let some (tsize, osize, asize) := s.saved[k]? | return s
  let trail := s.trail
  let mut processed := s.processed
  let mut opTerms := s.opTerms
  let mut typeTerms := s.typeTerms
  let mut inactive := s.inactive
  let mut hasMap := s.hasMap
  let mut conflictInst := s.conflictInst
  let s := { s with processed := {}, opTerms := {}, typeTerms := {}, inactive := {}, hasMap := {}, trail := #[] }
  for i in [0:trail.size - tsize] do
    match trail[trail.size - 1 - i]! with
    | .processed k => processed := processed.erase k
    | .opTerm op => opTerms := opTerms.modify op Array.pop
    | .typeTerm T => typeTerms := typeTerms.modify T Array.pop
    | .newOp => pure ()
    | .inactive k => inactive := inactive.erase k
    | .hasTerm k => hasMap := hasMap.erase k
    | .asserted => pure ()
    | .conflictInst => conflictInst := false
  return { s with processed, opTerms, typeTerms, inactive, hasMap, conflictInst, trail := trail.shrink tsize,
                  ops := s.ops.shrink osize, asserted := s.asserted.shrink asize, saved := s.saved.shrink k,
                  bint := (s.bintSaved[k]?).getD s.bint, bintSaved := s.bintSaved.shrink k }

end State

/-- The data of a round of checks (`TermDb::reset`): the term index of each
operator (`d_func_map_trie`), by class (`d_func_map_eqc_trie`), the
representatives of the arguments of each term (`d_arg_reps`), the relevant
domains (`d_fmapRelDom`), and the lemmas pending. -/
structure Round where
  funTrie : Std.HashMap Key Trie := {}
  ufTermsDone : Std.HashSet Key := {}
  eqcTrie : Std.HashMap Key Trie := {}
  argReps : Std.HashMap Key (Array Node) := {}
  relDom : Std.HashMap Key (Array (Std.HashSet Key)) := {}
  pending : Array Lemma := #[]
  /-- The term database found disequal congruent terms (`notifyInConflict`). -/
  inConflict : Bool := false
  /-- The rewriter's cache (`Ctx.rewriteCached`) for the terms `evaluateTerm`
  builds: the nodes created in this round (whose context, and so whose node
  order, is fixed). Its rewrites are the solver's (`State.rwc`). -/
  rwCache : Telos.Cache := {}
  deriving Inhabited

structure S where
  st : State
  rd : Round := {}
  deriving Inhabited

abbrev M := ReaderT Ctx (StateM S)

@[inline] def getSt : M State := return (← get).st
@[inline] def modifySt (f : State → State) : M Unit :=
  modify fun s =>
    let st := s.st
    let s := { s with st := default }
    { s with st := f st }
@[inline] def modifyRd (f : Round → Round) : M Unit :=
  modify fun s =>
    let rd := s.rd
    let s := { s with rd := default }
    { s with rd := f rd }

/-! ## Nodes -/

/-- `TriggerTermInfo::isAtomicTriggerKind`. -/
def isAtomicTriggerKind (k : Kind) : Bool :=
  k == .APPLY_UF || k == .SELECT || k == .STORE || k == .APPLY_CONSTRUCTOR ||
    k == .APPLY_SELECTOR || k == .APPLY_TESTER || k == .SET_UNION || k == .SET_INTER ||
    k == .SET_SUBSET || k == .SET_MINUS || k == .SET_MEMBER || k == .SET_SINGLETON ||
    k == .STRING_LENGTH

/-- The kinds whose match operator is a term of the kind, by the type of the
first argument (`getMatchOperator`'s parametric kinds). -/
def isParametricMatchKind (k : Kind) : Bool :=
  k == .SELECT || k == .STORE || k == .SET_UNION || k == .SET_INTER || k == .SET_SUBSET ||
    k == .SET_MINUS || k == .SET_MEMBER || k == .SET_SINGLETON || k == .APPLY_SELECTOR ||
    k == .APPLY_TESTER || k == .STRING_LENGTH

/-- `TermUtil::isBoolConnectiveTerm` (no separation logic). -/
def isBoolConnectiveTerm (n : Node) : Bool :=
  match n.getKind, n.getChildren with
  | .OR, _ | .AND, _ | .FORALL, _ | .NOT, _ => true
  | .EQUAL, #[a, _] => a.typeHint == some .boolean
  | .ITE, _ => n.typeHint == some .boolean
  | _, _ => false

/-- Whether `n` has a bound variable, free in it (`expr::hasBoundVar` for the
bound variables of a quantifier's body; a skolem is a leaf). Memoized. -/
partial def hasBoundVar (n : Node) : Bool :=
  let rec go (m : Std.HashMap Key Bool) (n : Node) : Std.HashMap Key Bool × Bool :=
    match m.get? ⟨n⟩ with
    | some b => (m, b)
    | none =>
      let (m, b) := match n with
        | .boundVar .. => (m, true)
        | .app _ cs => cs.foldl (fun (m, b) c => if b then (m, b) else go m c) (m, false)
        | _ => (m, false)
      (m.insert ⟨n⟩ b, b)
  (go {} n).2

/-- The variables of a quantified formula `(forall (x₁ … xₙ) body)`. -/
def quantVars (q : Node) : Array Node :=
  match q.getChildren[0]? with
  | some (Node.app (.kind .BOUND_VAR_LIST) vs) => vs
  | _ => #[]

def quantBody (q : Node) : Node := q.getChildren[1]!

/-- `n` with the variables `vs` replaced by `ts`, simultaneously, but under
the binders of their variables (`Node::substitute`): a binder of some of the
variables shadows those only, and the others are replaced in its body. The
terms `ts` are ground, so nothing is captured. Memoized per substitution:
linear in the number of distinct subterms, but for shadowing binders. -/
partial def substitute (vs ts : Array Node) (n : Node) : Node :=
  let σ : Std.HashMap Key Node := (vs.zip ts).foldl (fun m (v, t) => m.insert ⟨v⟩ t) {}
  let rec go (σ : Std.HashMap Key Node) (m : Std.HashMap Key Node) (n : Node) :
      Std.HashMap Key Node × Node :=
    match m.get? ⟨n⟩ with
    | some r => (m, r)
    | none =>
      let children (σ : Std.HashMap Key Node) (m : Std.HashMap Key Node) (op) (cs : Array Node) :=
        let (m, ds) := cs.foldl (fun (acc : Std.HashMap Key Node × Array Node) c =>
          let (m, d) := go σ acc.1 c; (m, acc.2.push d)) (m, #[])
        (m, if ds == cs then n else Node.app op ds)
      let (m, r) := match n with
        | .boundVar .. => (m, (σ.get? ⟨n⟩).getD n)
        | .app op cs =>
          let bound := if n.getKind == Kind.FORALL || n.getKind == Kind.EXISTS then quantVars n else #[]
          if bound.any (fun v => σ.contains ⟨v⟩) then
            -- the binder shadows these: the others are replaced in its body,
            -- with a memo of their own
            let σ' := bound.foldl (fun (s : Std.HashMap Key Node) v => s.erase ⟨v⟩) σ
            if σ'.isEmpty then (m, n) else (m, (children σ' {} op cs).2)
          else children σ m op cs
        | _ => (m, n)
      (m.insert ⟨n⟩ r, r)
  (go σ {} n).2

/-- The internal constants of counterexample-guided instantiation
(`Telos/Solver/Theory/Quantifiers/Cegqi/InstStrategyCegqi.lean`). -/
def isInstConst : Node → Bool
  | .var n _ => n.startsWith "@ic."
  | _ => false

/-- Whether `n` has an instantiation constant. Memoized (`State.instConsts`). -/
partial def hasInstConst (n : Node) : M Bool := do
  if !(← getSt).anyInstConst then return false
  if isInstConst n then return true
  let cs := match n with
    | .app _ cs | .skolem _ cs => cs
    | _ => #[]
  if cs.isEmpty then return false
  if let some b := (← getSt).instConsts.get? ⟨n⟩ then return b
  let mut r := false
  for c in cs do if !r then r := ← hasInstConst c
  let r' := r
  modifySt fun s => { s with instConsts := s.instConsts.insert ⟨n⟩ r' }
  return r

/-! ## The term database (`TermDb`) -/

/-- `getMatchOperator`: the operator of an atomic trigger term (the function of
an application, the constructor; for a parametric kind, the first term met
with the kind and the type of its first argument), if it is one. -/
def getMatchOperator (n : Node) : M (Option Node) := do
  let k := n.getKind
  if isParametricMatchKind k then
    -- (by the operator, which for selectors and testers is not just the kind)
    let op : Option Key := match n with
      | .app (.node _ f) _ => some ⟨f⟩
      | _ => none
    let key := (k, op, n.getChildren[0]?.bind (·.typeHint))
    match (← getSt).parOp.get? key with
    | some m => return some m
    | none =>
      modifySt fun s => { s with parOp := s.parOp.insert key n }
      return some n
  if isAtomicTriggerKind k then
    match n with
    | .app (.node _ f) _ => return some f
    | _ => return none
  return none

/-- `TermDb::addTerm`: the term and its subterms (not under binders), to the
lists of their match operators. -/
partial def addTerm (n : Node) : M Unit := do
  if (← getSt).processed.contains ⟨n⟩ then return
  modifySt fun s => (s.log (.processed ⟨n⟩)) |> fun s => { s with processed := s.processed.insert ⟨n⟩ }
  -- (not those with instantiation constants, `hasInstConstAttr`)
  if ← hasInstConst n then
    if n.getKind != .FORALL && n.getKind != .EXISTS then
      for c in n.getChildren do addTerm c
    return
  -- (logged first: `s` used again after `log` would share its trail and maps,
  -- which the updates would then copy)
  modifySt fun s =>
    let s := s.log (.typeTerm n.typeHint)
    { s with typeTerms := s.typeTerms.alter n.typeHint fun l => some ((l.getD #[]).push n) }
  if let some op ← getMatchOperator n then
    modifySt fun s =>
      let fresh := !s.opTerms.contains ⟨op⟩
      let s := if fresh then (let s := s.log .newOp; { s with ops := s.ops.push op }) else s
      let s := s.log (.opTerm ⟨op⟩)
      { s with opTerms := s.opTerms.alter ⟨op⟩ fun l => some ((l.getD #[]).push n) }
  if n.getKind != .FORALL && n.getKind != .EXISTS then
    for c in n.getChildren do addTerm c

/-- The first enumerated term of a closed enumerable type (`TypeEnumerator`):
`false`, `0`, the empty string, sequence or set (of a closed enumerable
element type). (Not of a datatype: their enumeration is not ported.) -/
def firstEnumerated : TypeNode → Option Node
  | .boolean => some Node.mkFalse
  | .integer => some (.const (.integer 0))
  | .real => some (.const (.rational 0))
  | .string => some (.const (.string []))
  | .sequence T => (firstEnumerated T).map fun _ => .const (.emptySeq T)
  | .set T => (firstEnumerated T).map fun _ => .const (.emptySet T)
  | _ => none

/-- `TermRegistry::getTermForType`: for a closed enumerable type, its first
enumerated term (`firstEnumerated`); else the first term of the type
(`getOrMakeTypeGroundTerm`); none if there is none (cvc5 makes a fresh
`@ground_term` skolem: `Telos/Solver/Theory/Quantifiers/InstStrategyEnum.lean` does, as a fresh constant). -/
def getTermForType (T : Option TypeNode) : M (Option Node) := do
  if let some t := T.bind firstEnumerated then return some t
  return ((← getSt).typeTerms.get? T).bind (·[0]?)

/-- `setHasTerm` on each of `ns`, in order: each term and its subterms are
relevant. One pass over the state: the set and the trail are taken out of it
once (unshared, updated in place), and the terms are visited in the order of
cvc5's recursion (a term, then its children from the first), with an explicit
stack; the walk stops at a term already marked. -/
def setHasTerms (ns : Array Node) : M Unit :=
  modifySt fun s => Id.run do
    let mut hasMap := s.hasMap
    let mut trail := s.trail
    let s := { s with hasMap := {}, trail := #[] }
    let mut stack : Array Node := #[]
    for n in ns do
      stack := stack.push n
      while !stack.isEmpty do
        let cur := stack.back!
        stack := stack.pop
        if !hasMap.contains ⟨cur⟩ then
          hasMap := hasMap.insert ⟨cur⟩
          trail := trail.push (.hasTerm ⟨cur⟩)
          -- (children pushed last to first, so the first is visited first)
          let cs := cur.getChildren
          for i in [0:cs.size] do stack := stack.push cs[cs.size - 1 - i]!
    return { s with hasMap, trail }

/-- `setHasTerm`: the term and its subterms are relevant. -/
def setHasTerm (n : Node) : M Unit := setHasTerms #[n]

/-- `hasTermCurrent` (`term-db-mode=relevant-all-delay`). -/
@[inline] def hasTermCurrent (n : Node) : M Bool := return (← getSt).hasMap.contains ⟨n⟩

@[inline] def isTermActive (n : Node) : M Bool := return !(← getSt).inactive.contains ⟨n⟩

def setTermInactive (n : Node) : M Unit :=
  modifySt fun s => if s.inactive.contains ⟨n⟩ then s else
    let s := s.log (.inactive ⟨n⟩); { s with inactive := s.inactive.insert ⟨n⟩ }

/-- `TermDb::reset` at full effort and last call: the round's data cleared.
cvc5 also marks the terms of the facts relevant here (`setHasTerm`); telos marks
them when each fact is asserted, at its level (`Engine.markRelevant`), which
gives the same relevant terms at each reset. The terms of the facts that
theories infer are marked by both when the fact is asserted. -/
def resetTermDb : M Unit :=
  modifyRd fun r => { r with funTrie := {}, ufTermsDone := {}, eqcTrie := {}, argReps := {}, relDom := {} }

/-- `computeArgReps`. -/
def argReps (n : Node) : M (Array Node) := do
  if let some r := (← get).rd.argReps.get? ⟨n⟩ then return r
  let c ← read
  let r := n.getChildren.map fun a => if c.hasTerm a then c.rep a else a
  modifyRd fun rd => { rd with argReps := rd.argReps.insert ⟨n⟩ r }
  return r

/-- `computeUfTerms`: the term index of `f`, its congruent terms inactive, and
its relevant domains; two disequal congruent terms are a lemma
(`QUANTIFIERS_TDB_DEQ_CONG`) and a conflict. -/
def computeUfTerms (f : Node) : M Unit := do
  if (← get).rd.ufTermsDone.contains ⟨f⟩ then return
  modifyRd fun rd => { rd with ufTermsDone := rd.ufTermsDone.insert ⟨f⟩ }
  let c ← read
  -- (the round gets the index and the domains when they are complete, so that
  -- they are updated in place)
  let mut trie : Trie := .empty
  let mut doms : Array (Std.HashSet Key) := #[]
  for n in ((← getSt).opTerms.get? ⟨f⟩).getD #[] do
    if !(← hasTermCurrent n) || !c.hasTerm n then continue
    if !(← isTermActive n) then continue
    let reps ← argReps n
    let (trie', a0) := trie.addOrGetTerm c.lt n reps.toList
    trie := trie'
    if a0 != n && c.areEqual a0 n then
      setTermInactive n
      continue
    if c.areDisequal a0 n then
      let antec := ((a0.getChildren.zip n.getChildren).filter fun (a, b) => a != b).map
        fun (a, b) => Node.eqNode a b
      let ante := if antec.size == 1 then antec[0]! else if antec.isEmpty then Node.mkTrue
        else Node.mkNode .AND antec
      let lem := Node.mkNode .IMPLIES #[ante, Node.eqNode a0 n]
      modifyRd fun rd => { rd with pending := rd.pending.push { id := "QUANTIFIERS_TDB_DEQ_CONG", lem },
                                   inConflict := true }
      break
    while doms.size < reps.size do doms := doms.push {}
    for h : i in [0:reps.size] do doms := doms.modify i (·.insert ⟨reps[i]'h.2.1⟩)
  let (trie', doms') := (trie, doms)
  unless trie'.data.isEmpty do
    modifyRd fun rd => { rd with funTrie := rd.funTrie.insert ⟨f⟩ trie' }
  unless doms'.isEmpty do
    modifyRd fun rd => { rd with relDom := rd.relDom.insert ⟨f⟩ doms' }

/-- `computeUfEqcTerms`: the index of the terms of `f` by their class, then
the representatives of their arguments. -/
def computeUfEqcTerms (f : Node) : M Trie := do
  if let some t := (← get).rd.eqcTrie.get? ⟨f⟩ then return t
  let c ← read
  let mut trie : Trie := .empty
  for n in ((← getSt).opTerms.get? ⟨f⟩).getD #[] do
    if (← hasTermCurrent n) && (← isTermActive n) then
      let reps ← argReps n
      let r := if c.hasTerm n then c.rep n else n
      trie := (trie.addOrGetTerm c.lt n (r :: reps.toList)).1
  modifyRd fun rd => { rd with eqcTrie := rd.eqcTrie.insert ⟨f⟩ trie }
  return trie

/-- `inRelevantDomain`. -/
def inRelevantDomain (f : Node) (i : Nat) (r : Node) : M Bool := do
  computeUfTerms f
  match (← get).rd.relDom.get? ⟨f⟩ with
  | some rd => return (rd[i]?.map (·.contains ⟨r⟩)).getD false
  | none => return false

/-- `getCongruentTerm` for the representatives `args`. -/
def getCongruentTerm (f : Node) (args : Array Node) : M (Option Node) := do
  computeUfTerms f
  match (← get).rd.funTrie.get? ⟨f⟩ with
  | some t => return t.existsTerm (← read).lt args.toList
  | none => return none

/-! ## Entailment checks (`EntailmentCheck`) -/

/-- A substitution of bound variables, and whether its terms are
representatives (`subsRep`). -/
abbrev Subs := Std.HashMap Key Node

mutual
  /-- `getEntailedTerm2`. -/
  partial def getEntailedTerm (n : Node) (subs : Subs) (subsRep : Bool) : M (Option Node) := do
    let c ← read
    if c.hasTerm n then return some n
    match n with
    | .boundVar .. =>
      match subs.get? ⟨n⟩ with
      | some t => if subsRep then return some t else getEntailedTerm t subs subsRep
      | none => return none
    | _ =>
      if n.getKind == .ITE then
        let cs := n.getChildren
        for i in [0, 1] do
          if ← isEntailed cs[0]! subs subsRep (i == 0) then
            return ← getEntailedTerm cs[if i == 0 then 1 else 2]! subs subsRep
        return none
      if let some f ← getMatchOperator n then
        let mut args := #[]
        for a in n.getChildren do
          let some t ← getEntailedTerm a subs subsRep | return none
          args := args.push (c.rep t)
        return ← getCongruentTerm f args
      return none

  /-- `isEntailed2`. -/
  partial def isEntailed (n : Node) (subs : Subs) (subsRep : Bool) (pol : Bool) : M Bool := do
    let c ← read
    let cs := n.getChildren
    match n.getKind with
    | .EQUAL =>
      if cs[0]!.typeHint != some .boolean then
        let n1 ← if cs[0]!.isConst then pure (some cs[0]!) else getEntailedTerm cs[0]! subs subsRep
        let some n1 := n1 | return false
        let n2 ← if cs[1]!.isConst then pure (some cs[1]!) else getEntailedTerm cs[1]! subs subsRep
        let some n2 := n2 | return false
        return if pol then c.areEqual n1 n2 else c.areDisequal n1 n2
      for i in [0, 1] do
        if ← isEntailed cs[0]! subs subsRep (i == 0) then
          return ← isEntailed cs[1]! subs subsRep (if i == 0 then pol else !pol)
      return false
    | .NOT => isEntailed cs[0]! subs subsRep !pol
    | .OR | .AND =>
      let simPol := (pol && n.getKind == .OR) || (!pol && n.getKind == .AND)
      for d in cs do
        if ← isEntailed d subs subsRep pol then
          if simPol then return true
        else if !simPol then return false
      return !simPol
    | .ITE =>
      for i in [0, 1] do
        if ← isEntailed cs[0]! subs subsRep (i == 0) then
          return ← isEntailed cs[if i == 0 then 1 else 2]! subs subsRep pol
      return false
    | .FORALL => if !pol then isEntailed cs[1]! subs subsRep pol else return false
    | .APPLY_UF =>
      match ← getEntailedTerm n subs subsRep with
      | some t =>
        let r := c.rep t
        return r.isConst && r == Node.mkBool pol
      | none => return false
    | _ =>
      match n with
      | .boundVar .. =>
        match ← getEntailedTerm n subs subsRep with
        | some t =>
          let r := c.rep t
          return r.isConst && r == Node.mkBool pol
        | none => return false
      | _ => return false
end

/-- `evaluateTerm2` (`useEntailmentTests` off): the value of `n` under the
substitution, modulo the equality engine; `none` if a subterm has none (with
`reqHasTerm`, a term the engine does not have). -/
partial def evaluateTerm (n : Node) (subs : Subs) (subsRep : Bool) (reqHasTerm : Bool) : M (Option Node) := do
  let visited ← modifyGet fun s => ((), s)
  let _ := visited
  let rec go (n : Node) (reqHasTerm : Bool) : StateT (Std.HashMap Key (Option Node)) M (Option Node) := do
    if let some r := (← get).get? ⟨n⟩ then return r
    let c ← read
    let mut ret : Option Node := some n
    let mut req := reqHasTerm
    let k := n.getKind
    if k == .FORALL then pure ()
    else if let .boundVar .. := n then
      if let some t := subs.get? ⟨n⟩ then ret := some (if subsRep then t else c.rep t)
    else if c.hasTerm n then
      ret := some (c.rep n)
      req := false
    else if let .app op cs := n then
      let mut args : Array Node := #[]
      let mut set := false
      for i in [0:cs.size] do
        let some a ← go cs[i]! req | ret := none; set := true; break
        if a == Node.mkTrue || a == Node.mkFalse then
          if (k == .AND && a == Node.mkFalse) || (k == .OR && a == Node.mkTrue) then
            ret := some a; set := true; req := false; break
          if k == .ITE && i == 0 then
            ret ← go cs[if a == Node.mkTrue then 1 else 2]! req
            set := true; req := false; break
        args := args.push a
      if !set then
        let f ← (getMatchOperator n : M _)
        let mut found := false
        if let some f := f then
          if let some nn ← (getCongruentTerm f args : M _) then
            ret := some (c.rep nn); found := true; req := false
        if !found then
          let t := Node.app op args
          let r ← modifyGetThe S fun ⟨st, rd⟩ =>
            let m := rd.rwCache
            let rd := { rd with rwCache := {} }
            let ⟨map, memo⟩ := st.rwc
            let st := { st with rwc := {} }
            let (r, m) := c.rewriteCached { m with map := memo } t
            let memo := m.map
            (r, ⟨{ st with rwc := ⟨map, memo⟩ }, { rd with rwCache := { m with map := {} } }⟩)
          ret := some (match r with
            | .app (.kind .EQUAL) #[a, b] => if c.areDisequal a b then Node.mkFalse else r
            | _ => r)
    if req then
      if let some r := ret then
        let rk := r.getKind
        if rk != .OR && rk != .AND && rk != .EQUAL && rk != .ITE && rk != .NOT && rk != .FORALL then
          if !c.hasTerm r then ret := none
    modify fun m => m.insert ⟨n⟩ ret
    return ret
  (go n reqHasTerm).run' {}

end Telos.Solver.Quantifiers
