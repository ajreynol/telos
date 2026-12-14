import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.Key

/-!
# The state of UF's `distinct` extension

The state of cvc5's `DistinctExtension` (`src/theory/uf/distinct_extension.h`),
as data. Like the states of the other theories, it is a field of the central
equality engine (`EqualityEngine.distinct`), because the extension reacts to the
engine's merges while the engine propagates (`eqNotifyMerge`).

For each class, the asserted `distinct`s that have a member in it, with that
member (`d_eqcToDistinct`, `d_eqcToDMem`, one array of pairs here): two classes
that share one are in conflict when they merge. As in cvc5, the arrays persist,
and the number of valid entries of each (`d_ndistinct`, a `CDHashMap`) is on the
SAT context: entries past it are overwritten. The `distinct`s asserted
(`d_posDistinct`, `d_negDistinct`), the index of the negated ones reduced
(`d_negDistinctIndex`) and the pending conflict (`d_pendingConflict`) are on the
SAT context too. Those parts are undone on backtracking: the counts through a
trail, the rest through the values saved at each push.
-/

namespace Telos.Solver.Uf.Distinct

/-- A pending conflict (`InferenceId::UF_DISTINCT_DEQ`): two members of a
`distinct` that are equal, and the `distinct`. -/
structure Conflict where
  a : Node
  b : Node
  distinct : Node
  deriving Inhabited

/-- What a push saves. -/
structure Saved where
  trail : Nat
  pos : Nat
  neg : Nat
  negIndex : Nat
  pending : Option Conflict
  deriving Inhabited

structure State where
  /-- `d_ndistinct`: the number of valid entries of `watch` for a class, by its
  representative (context dependent). -/
  count : Std.HashMap Key Nat := {}
  /-- `d_eqcToDistinct` and `d_eqcToDMem`: for a class, the asserted `distinct`s
  it has a member of, and that member (valid up to `count`). -/
  watch : Std.HashMap Key (Array (Node × Node)) := {}
  /-- `d_posDistinct`: the asserted `distinct`s. -/
  pos : Array Node := #[]
  /-- `d_negDistinct`: the asserted negations of `distinct`s. -/
  neg : Array Node := #[]
  /-- `d_negDistinctIndex`: those of `neg` before it are reduced (or satisfied). -/
  negIndex : Nat := 0
  /-- `d_pendingConflict`, found by a merge and reported at the next check. -/
  pending : Option Conflict := none
  /-- The last conflict reported, for its certificate. -/
  conflict : Option Conflict := none
  /-- The lemmas sent (`d_lemmasSent` of UF's inference manager, on the user
  context: not undone). -/
  lemmas : Std.HashSet Key := {}
  /-- The previous counts, in order. -/
  trail : Array (Key × Option Nat) := #[]
  saved : Array Saved := #[]
  deriving Inhabited

namespace State

-- Each update takes the maps and the trail out of the state first, so that they
-- are updated in place rather than copied.

/-- Set the count of a class. -/
def setCount (s : State) (r : Node) (n : Nat) : State :=
  let m := s.count
  let tr := s.trail
  let s := { s with count := {}, trail := #[] }
  let old := m.get? ⟨r⟩
  { s with count := m.insert ⟨r⟩ n, trail := tr.push (⟨r⟩, old) }

/-- Set the entries of a class. -/
def setWatch (s : State) (r : Node) (es : Array (Node × Node)) : State :=
  let m := s.watch
  let s := { s with watch := {} }
  { s with watch := m.insert ⟨r⟩ es }

/-- The entries of a class, taken out of the state (so that the caller updates
them in place), all of them, valid or not. -/
def takeWatch (s : State) (r : Node) : Array (Node × Node) × State :=
  let m := s.watch
  let s := { s with watch := {} }
  match m.get? ⟨r⟩ with
  | some es => (es, { s with watch := m.erase ⟨r⟩ })
  | none => (#[], { s with watch := m })

/-- A new level. -/
def push (s : State) : State :=
  { s with saved := s.saved.push ⟨s.trail.size, s.pos.size, s.neg.size, s.negIndex, s.pending⟩ }

/-- Undo back to the push of level `k`. -/
def popTo (s : State) (k : Nat) : State := Id.run do
  let some sv := s.saved[k]? | return s
  let mut count := s.count
  let trail := s.trail
  let s := { s with count := {}, trail := #[] }
  for i in [0:trail.size - sv.trail] do
    let some (k, old) := trail[trail.size - 1 - i]? | continue
    count := match old with
      | some v => count.insert k v
      | none => count.erase k
  return { s with count, trail := trail.shrink sv.trail, pos := s.pos.shrink sv.pos,
                  neg := s.neg.shrink sv.neg, negIndex := sv.negIndex, pending := sv.pending,
                  saved := s.saved.shrink k }

/-- `needsCheckLastEffort`: a negated `distinct` not yet reduced, or an asserted
`distinct`, whose values in the model must differ. -/
def needsLastCall (s : State) : Bool :=
  s.negIndex < s.neg.size || !s.pos.isEmpty

end State

end Telos.Solver.Uf.Distinct
