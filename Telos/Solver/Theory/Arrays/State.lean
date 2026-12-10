import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.Key

/-!
# The state of the theory of arrays

The state of cvc5's `TheoryArrays` (`src/theory/arrays/theory_arrays.cpp`), its
`ArrayInfo` (`array_info.cpp`) and the equality engine of the arrays that may
become equal (`d_mayEqualEqualityEngine`), as data. Like the states of datatypes
and sets, it is a field of the central equality engine (`EqualityEngine.arrays`),
because the theory reacts to the engine's notifications while the engine
propagates (`eqNotifyNewClass`, `eqNotifyMerge`).

The parts on the SAT context are undone on backtracking, through a trail
(`Undo`) and the sizes saved at each push:
- the information of each class (`ArrayInfo::info_map`, a `CDHashMap` of
  `Info`s whose lists are `CDList`s and whose flags are `CDO`s): its indices
  (`indices`), the stores in it (`stores`), the stores of it (`in_stores`), and
  whether it is non-linear;
- the classes of arrays that may become equal (`d_mayEqualEqualityEngine`),
  a union-find whose links are undone; a term not in it is its own class;
- the queues of read-over-write lemmas (`d_RowQueue`) and of decision requests
  (`d_decisionRequests`), `CDQueue`s whose pops are undone too;
- the reads (`d_reads`, `d_constReadsList`, `d_constReads`), the shared arrays
  (`d_sharedArrays`) and whether there are other shared terms (`d_sharedTerms`).

The lemmas already sent (`d_RowAlreadyAdded`) are on the user context: never
undone. Constant arrays (`store_all`) are outside safe mode, so their parts of
cvc5's state (`d_constArr`, `d_defValues`) are not modelled, nor weak
equivalence (`--arrays-weak-equiv`, an expert option).
-/

namespace Telos.Solver.Arrays

/-- The information of a class of arrays (cvc5's `Info`). -/
structure Info where
  /-- The indices read from the class (`indices`). -/
  indices : Array Node := #[]
  /-- The stores in the class (`stores`). -/
  stores : Array Node := #[]
  /-- The stores whose array is in the class (`in_stores`). -/
  inStores : Array Node := #[]
  /-- `isNonLinear`. -/
  nonLinear : Bool := false
  deriving Inhabited

/-- A read-over-write lemma to consider (`RowLemmaType`): `(a, b, i, j)` for
`a = (store b i v)`, read at `j`. -/
abbrev Row := Node × Node × Node × Node

/-- The key of a lemma (`d_RowAlreadyAdded`). -/
def Row.key (r : Row) : Key × Key × Key × Key := (⟨r.1⟩, ⟨r.2.1⟩, ⟨r.2.2.1⟩, ⟨r.2.2.2⟩)

/-- Which list of an `Info`. -/
inductive Field where
  | indices | stores | inStores
  deriving Inhabited, BEq

/-- An entry of the trail. -/
inductive Undo where
  /-- The class got an `Info` (it had none). -/
  | infoNew (k : Key)
  /-- An element was pushed on a list of the class's `Info`. -/
  | infoPush (k : Key) (f : Field)
  /-- The class was set non-linear. -/
  | nonLinear (k : Key)
  /-- `t` was linked to another class of arrays that may become equal. -/
  | may (t : Key)
  /-- A read was pushed on the reads of a constant index (`d_constReads`). -/
  | constRead (k : Key)
  /-- `d_sharedTerms` was set. -/
  | sharedTerms
  deriving Inhabited

/-- The sizes saved at a push. -/
structure Saved where
  trail : Nat
  rowQueue : Nat
  rowHead : Nat
  decisions : Nat
  decHead : Nat
  reads : Nat
  constReadsList : Nat
  sharedArrays : Nat
  deriving Inhabited

structure State where
  /-- The theory is enabled. -/
  enabled : Bool := false
  /-- `--arrays-eager-index`: a decision on the equality of the indices of a
  lemma whose reads are missing (off for QF_AUFLIA, `SetDefaults`). -/
  eagerIndex : Bool := true
  /-- `--arrays-optimize-linear` (off when models are produced). -/
  optLinear : Bool := true
  /-- `d_infoMap`, by class representative. -/
  info : Std.HashMap Key Info := {}
  /-- The links of `d_mayEqualEqualityEngine`: a term to a term of its class. -/
  may : Std.HashMap Key Node := {}
  /-- `d_RowQueue`, and the index of its front. -/
  rowQueue : Array Row := #[]
  rowHead : Nat := 0
  /-- `d_RowAlreadyAdded` (user context). -/
  rowAdded : Std.HashSet (Key × Key × Key × Key) := {}
  /-- `d_decisionRequests`, and the index of its front: literals, preprocessed
  and with a SAT literal (`Valuation::ensureLiteral`). -/
  decisions : Array Node := #[]
  decHead : Nat := 0
  /-- The equalities of indices to make literals of, preferred `true`, and to
  request decisions on (left to the engine, which has the SAT solver:
  `ensureLiteral`, `preferPhase`). -/
  pendingDecisions : Array Node := #[]
  /-- `d_reads`, `d_constReadsList`, and `d_constReads` by constant index. -/
  reads : Array Node := #[]
  constReadsList : Array Node := #[]
  constReads : Std.HashMap Key (Array Node) := {}
  /-- `d_sharedArrays`, in order of insertion, and as a set. -/
  sharedArrays : Array Node := #[]
  sharedArraySet : Std.HashSet Key := {}
  /-- `d_sharedTerms`. -/
  sharedTerms : Bool := false
  /-- The internal facts asserted, with their inference and explanation, for the
  certificates. -/
  facts : Std.HashMap Key (List (String × Node)) := {}
  trail : Array Undo := #[]
  saved : Array Saved := #[]
  deriving Inhabited

namespace State

-- Each update takes the map and the trail out of the state first, so that they
-- are updated in place rather than copied.

/-- The `Info` of a class, if it has one. -/
def info? (s : State) (a : Node) : Option Info := s.info.get? ⟨a⟩

/-- The `Info` of a class, or an empty one. -/
def infoOf (s : State) (a : Node) : Info := (s.info? a).getD {}

/-- Make an `Info` for `a` if it has none. -/
def ensureInfo (s : State) (a : Node) : State :=
  if s.info.contains ⟨a⟩ then s else
  let m := s.info
  let tr := s.trail
  let s := { s with info := {}, trail := #[] }
  { s with info := m.insert ⟨a⟩ {}, trail := tr.push (.infoNew ⟨a⟩) }

/-- Push `x` on the list `f` of the class `a`. -/
def pushInfo (s : State) (a : Node) (f : Field) (x : Node) : State :=
  let s := s.ensureInfo a
  let m := s.info
  let tr := s.trail
  let s := { s with info := {}, trail := #[] }
  let i := m.getD ⟨a⟩ {}
  let m := m.erase ⟨a⟩
  let i := match f with
    | .indices => { i with indices := i.indices.push x }
    | .stores => { i with stores := i.stores.push x }
    | .inStores => { i with inStores := i.inStores.push x }
  { s with info := m.insert ⟨a⟩ i, trail := tr.push (.infoPush ⟨a⟩ f) }

/-- Push `x` on the list `f` of `a` unless it is there (`inList`). -/
def addTo (s : State) (a : Node) (f : Field) (x : Node) : State :=
  let i := s.infoOf a
  let l := match f with
    | .indices => i.indices
    | .stores => i.stores
    | .inStores => i.inStores
  if s.info.contains ⟨a⟩ && l.contains x then s else s.pushInfo a f x

/-- Set the class `a` non-linear. -/
def setNonLinear (s : State) (a : Node) : State :=
  let s := s.ensureInfo a
  let m := s.info
  let tr := s.trail
  let s := { s with info := {}, trail := #[] }
  let i := m.getD ⟨a⟩ {}
  let m := m.erase ⟨a⟩
  { s with info := m.insert ⟨a⟩ { i with nonLinear := true }, trail := tr.push (.nonLinear ⟨a⟩) }

/-- The class of `t` among the arrays that may become equal (its root). -/
partial def mayRep (s : State) (t : Node) : Node :=
  match s.may.get? ⟨t⟩ with
  | some u => s.mayRep u
  | none => t

/-- Merge the classes of `a` and `b` among the arrays that may become equal
(`d_mayEqualEqualityEngine.assertEquality`). -/
def mayMerge (s : State) (a b : Node) : State :=
  let ra := s.mayRep a
  let rb := s.mayRep b
  if ra == rb then s else
  let m := s.may
  let tr := s.trail
  let s := { s with may := {}, trail := #[] }
  { s with may := m.insert ⟨rb⟩ ra, trail := tr.push (.may ⟨rb⟩) }

/-- Push a read of the constant index `c` (`d_constReads[c]`). -/
def pushConstRead (s : State) (c r : Node) : State :=
  let m := s.constReads
  let tr := s.trail
  let s := { s with constReads := {}, trail := #[] }
  let l := m.getD ⟨c⟩ #[]
  let m := m.erase ⟨c⟩
  { s with constReads := m.insert ⟨c⟩ (l.push r), trail := tr.push (.constRead ⟨c⟩) }

def setSharedTerms (s : State) : State :=
  if s.sharedTerms then s else { s with sharedTerms := true, trail := s.trail.push .sharedTerms }

/-- A new level (nothing to save if the theory is off: `popTo` then does nothing). -/
def push (s : State) : State :=
  if !s.enabled then s else
  { s with saved := s.saved.push ⟨s.trail.size, s.rowQueue.size, s.rowHead, s.decisions.size, s.decHead,
    s.reads.size, s.constReadsList.size, s.sharedArrays.size⟩ }

/-- Undo back to the push of level `k`. -/
def popTo (s : State) (k : Nat) : State := Id.run do
  let some sv := s.saved[k]? | return s
  let mut info := s.info
  let mut may := s.may
  let mut constReads := s.constReads
  let mut shared := s.sharedTerms
  let trail := s.trail
  let s := { s with info := {}, may := {}, constReads := {}, trail := #[] }
  for i in [0:trail.size - sv.trail] do
    match trail[trail.size - 1 - i]! with
    | .infoNew k => info := info.erase k
    | .infoPush k f =>
      if let some inf := info.get? k then
        let inf := match f with
          | .indices => { inf with indices := inf.indices.pop }
          | .stores => { inf with stores := inf.stores.pop }
          | .inStores => { inf with inStores := inf.inStores.pop }
        info := info.insert k inf
    | .nonLinear k =>
      if let some inf := info.get? k then info := info.insert k { inf with nonLinear := false }
    | .may t => may := may.erase t
    | .constRead k =>
      if let some l := constReads.get? k then constReads := constReads.insert k l.pop
    | .sharedTerms => shared := false
  let shared' := s.sharedArrays.extract sv.sharedArrays s.sharedArrays.size
  let sharedSet := shared'.foldl (fun acc t => acc.erase ⟨t⟩) s.sharedArraySet
  return { s with info, may, constReads, sharedTerms := shared, trail := trail.shrink sv.trail,
                  rowQueue := s.rowQueue.shrink sv.rowQueue, rowHead := sv.rowHead,
                  decisions := s.decisions.shrink sv.decisions, decHead := sv.decHead,
                  reads := s.reads.shrink sv.reads, constReadsList := s.constReadsList.shrink sv.constReadsList,
                  sharedArrays := s.sharedArrays.shrink sv.sharedArrays, sharedArraySet := sharedSet,
                  saved := s.saved.shrink k }

end State

end Telos.Solver.Arrays
