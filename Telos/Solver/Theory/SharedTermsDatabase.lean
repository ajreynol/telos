import Telos.Core.InPlace
import Telos.Solver.Theory.OutputChannel

/-!
# Shared terms

cvc5's `SharedTermsDatabase` (`src/theory/shared_terms_database.cpp`) and the
bookkeeping of `SharedTermsVisitor` (`src/theory/term_registration_visitor.cpp`):
which theories a term belongs to (`theoryBit`, `alreadyVisited`), the shared
terms of each atom (`addSharedTerm`), and the notifications of facts about
them (`preNotifySharedFact`).
-/

namespace Telos.Solver

/-- The theory that owns a type (`Theory::theoryOf(TypeNode)`). -/
def Config.typeTheory (c : Config) (T : TypeNode) : Theory :=
  Theory.ofTheoryId (Preprocess.typeTheoryOf c.usortArrays T)

/-- Whether a type is finite (`Env::isFiniteType`), for the types telos's
solvers handle. -/
def isFiniteType (T : TypeNode) : Bool := DType.isFiniteType T

/-- A set of theories is a number, with a bit for each. -/
def theoryBit : Theory → Nat
  | .THEORY_BUILTIN => 1
  | .THEORY_BOOL => 2
  | .THEORY_UF => 4
  | .THEORY_ARITH => 8
  | .THEORY_BV => 16
  | .THEORY_ARRAYS => 32
  | .THEORY_DATATYPES => 64
  | .THEORY_SETS => 128
  | .THEORY_STRINGS => 256
  | .THEORY_QUANTIFIERS => 512

def hasTheory (set : Nat) (T : Theory) : Bool := set &&& theoryBit T != 0

/-- The type of a term. `Node.typeHint` goes down a chain of `store`s, `select`s
or skolems each time, so the type kept in the node comes first for those. -/
def sharedType (n : Node) : Option TypeNode :=
  match n with
  | .app (.kind .STORE) _ | .app (.kind .SELECT) _ | .skolem .. =>
    n.checkedType.orElse fun _ => n.typeHint
  | _ => n.typeHint

/-- `isAlreadyVisited` of the preregistration visitor. -/
def isAlreadyVisited (c : Config) (visited : Nat) (cur parent : Node) : Bool :=
  let ct := c.theoryOf cur
  if !hasTheory visited ct then false
  else if cur == parent then true
  else
    let pt := c.theoryOf parent
    if !hasTheory visited pt then false
    else match sharedType cur with
      | some T => hasTheory visited (c.typeTheory T) || (ct == pt && !isFiniteType T)
      | none => ct == pt

/-- `PreRegisterVisitor::alreadyVisited`. -/
def alreadyVisited (cur parent : Node) : EngineM Bool := do
  match parent with
  | .app (.kind k) _ =>
    if (k == .FORALL || k == .EXISTS) && cur != parent then return true
  | _ => pure ()
  match (← get).preregVisited.get? ⟨cur⟩ with
  | none => return false
  | some v => return isAlreadyVisited (← read) v cur parent

/-- Set the theories `cur` was preregistered with (a context-dependent map). -/
def setVisited (cur : Node) (v : Nat) : EngineM Unit := do
  -- take the map and the log out of the state, so that they are updated in place
  let (pv, log) ← modifyGet fun s =>
    ((s.preregVisited, s.preregLog), { s with preregVisited := {}, preregLog := #[] })
  let old := pv.get? ⟨cur⟩
  let pv := pv.insert ⟨cur⟩ v
  let log := log.push (⟨cur⟩, old)
  modify fun s => { s with preregVisited := pv, preregLog := log }

/-- The children of a term, as cvc5 iterates them (without the operator). -/
def children : Node → Array Node
  | .app _ cs => cs
  | _ => #[]

/-- `SharedTermsDatabase::addSharedTerm`: `term` of `atom` is shared by the
theories `theories`. -/
def addSharedTerm (atom term : Node) (theories : Nat) : EngineM Unit := do
  let k : Key × Key := (⟨atom⟩, ⟨term⟩)
  match (← get).termIndex.get? k with
  | none =>
    modifyInPlace fun s =>
      let i := ((s.atomTerms.get? ⟨atom⟩).map (·.size)).getD 0
      { s with
        atomTerms := s.atomTerms.alter ⟨atom⟩ fun old => some ((old.getD #[]).push (term, theories)),
        termIndex := s.termIndex.insert k i,
        atomNotified := s.atomNotified.erase ⟨atom⟩,
        sharedLog := s.sharedLog.push (.atomTerms ⟨atom⟩) }
  | some i =>
    let old := ((((← get).atomTerms.get? ⟨atom⟩).bind (·[i]?)).map (·.2)).getD 0
    if theories ||| old == old then return
    modifyInPlace fun s => { s with
      atomTerms := s.atomTerms.alter ⟨atom⟩ (·.map (·.set! i (term, theories ||| old))),
      atomNotified := s.atomNotified.erase ⟨atom⟩,
      sharedLog := s.sharedLog.push (.termTheories ⟨atom⟩ i old) }

/-- `Theory::addSharedTerm` and `SharedTermsDatabase::markNotified`: the
theories `newly` are notified of the shared term `term`, after the theories
`old`. -/
def notifySharedTerm (term : Node) (newly : Nat) (old : Option Nat) : EngineM Unit := do
  let c ← read
  modifyInPlace fun s => { s with notified := s.notified.insert ⟨term⟩ (newly ||| old.getD 0),
                                  sharedLog := s.sharedLog.push (.notified ⟨term⟩ old) }
  -- the trigger terms still to add, for the tags in this order
  let mut tags : Array Nat := #[]
  -- `Theory::addSharedTerm`, of each theory: `notifySharedTerm` (arithmetic
  -- sets the term up), then the trigger term, for the theories with an
  -- equality engine
  for T in Theory.all do
    if !hasTheory newly T then continue
    let arith := T == .THEORY_ARITH && c.arithSolver
    if arith then
      modifyInPlace fun s => { s with arithShared := s.arithShared.push term }
      if (← get).arith.sharedNeedsSetup term then withArith (Arith.notifySharedTerm term)
    let sets := T == .THEORY_SETS && c.setsSolver
    if sets then modifyInPlace fun s => { s with setsShared := s.setsShared.push term }
    let strs := T == .THEORY_STRINGS && c.stringsSolver
    if strs then modifyInPlace fun s => { s with stringsShared := s.stringsShared.push term }
    let arrs := T == .THEORY_ARRAYS && c.arraysSolver
    if arrs then
      addTriggerTerms term tags
      tags := #[]
      withEE (Arrays.notifySharedTerm term)
    let bv := T == .THEORY_BV && c.theories.contains .THEORY_BV && (Bv.BitBlast.width? term).isSome
    if (T == .THEORY_UF || T == .THEORY_DATATYPES || arith || sets || strs || arrs || bv) then
      tags := tags.push T.tag
  -- `SharedTermsDatabase::markNotified`: the trigger terms again
  for T in Theory.all do
    if hasTheory newly T then tags := tags.push T.tag
  addTriggerTerms term tags
where
  /-- The trigger terms for the tags, in one call of the equality engine, but
  its notes are processed before the next tag. -/
  addTriggerTerms (term : Node) (tags : Array Nat) : EngineM Unit := do
    let mut i := 0
    while i < tags.size do
      i ← withEE (Uf.EE.addTriggerTermsFrom term tags i)

/-- `SharedSolver::preNotifySharedFact`: the theories sharing the terms of the
atom, not yet notified, are notified (`Theory::addSharedTerm`, which makes them
trigger terms of the central equality engine), and so is the shared terms
database (`markNotified`). -/
def preNotifySharedFact (atom : Node) : EngineM Unit := do
  -- (every one of them was, since the atom was last asserted)
  if (← get).atomNotified.contains ⟨atom⟩ then return
  let some terms := (← get).atomTerms.get? ⟨atom⟩ | return
  for (term, all) in terms do
    let old := (← get).notified.get? ⟨term⟩
    let newly := all ^^^ (all &&& old.getD 0)
    if newly != 0 then notifySharedTerm term newly old
  modifyInPlace fun s => { s with atomNotified := s.atomNotified.insert ⟨atom⟩,
                                  sharedLog := s.sharedLog.push (.atomNotified ⟨atom⟩) }

end Telos.Solver
