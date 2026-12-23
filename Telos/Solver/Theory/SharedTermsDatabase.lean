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
      | some T => if ct == pt && !isFiniteType T then true else hasTheory visited (c.typeTheory T)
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
  let s ← get
  match s.termTheories.get? k with
  | none =>
    modify fun s => { s with
      atomTerms := s.atomTerms.alter ⟨atom⟩ fun old => some ((old.getD #[]).push term),
      termTheories := s.termTheories.insert k theories,
      atomNotified := s.atomNotified.erase ⟨atom⟩,
      sharedLog := (s.sharedLog.push (.atomTerms ⟨atom⟩)).push (.termTheories k none) }
  | some old =>
    if theories ||| old == old then return
    modify fun s => { s with termTheories := s.termTheories.insert k (theories ||| old),
                             atomNotified := s.atomNotified.erase ⟨atom⟩,
                             sharedLog := s.sharedLog.push (.termTheories k (some old)) }

/-- `SharedSolver::preNotifySharedFact`: the theories sharing the terms of the
atom, not yet notified, are notified (`Theory::addSharedTerm`, which makes them
trigger terms of the central equality engine), and so is the shared terms
database (`markNotified`). -/
def preNotifySharedFact (atom : Node) : EngineM Unit := do
  -- (every one of them was, since the atom was last asserted)
  if (← get).atomNotified.contains ⟨atom⟩ then return
  let some terms := (← get).atomTerms.get? ⟨atom⟩ | return
  for term in terms do
    let s ← get
    let all := s.termTheories.getD (⟨atom⟩, ⟨term⟩) 0
    let old := s.notified.get? ⟨term⟩
    let newly := all ^^^ (all &&& old.getD 0)
    if newly == 0 then continue
    -- `Theory::addSharedTerm`, of each theory: `notifySharedTerm` (arithmetic
    -- sets the term up), then the trigger term, for the theories with an
    -- equality engine
    for T in Theory.all do
      if !hasTheory newly T then continue
      let arith := T == .THEORY_ARITH && (← read).arithSolver
      if arith then
        modify fun s => { s with arithShared := s.arithShared.push term }
        withArith (Arith.notifySharedTerm term)
      let sets := T == .THEORY_SETS && (← read).setsSolver
      if sets then modify fun s => { s with setsShared := s.setsShared.push term }
      let strs := T == .THEORY_STRINGS && (← read).stringsSolver
      if strs then modify fun s => { s with stringsShared := s.stringsShared.push term }
      let arrs := T == .THEORY_ARRAYS && (← read).arraysSolver
      if arrs then withEE (Arrays.notifySharedTerm term)
      let bv := T == .THEORY_BV && (← read).theories.contains .THEORY_BV &&
        (Bv.BitBlast.width? term).isSome
      if (T == .THEORY_UF || T == .THEORY_DATATYPES || arith || sets || strs || arrs || bv) then
        withEE (Uf.EE.addTriggerTerm term T.tag)
    -- `SharedTermsDatabase::markNotified`: the trigger terms again
    modify fun s => { s with notified := s.notified.insert ⟨term⟩ (newly ||| old.getD 0),
                             sharedLog := s.sharedLog.push (.notified ⟨term⟩ old) }
    for T in Theory.all do
      if hasTheory newly T then withEE (Uf.EE.addTriggerTerm term T.tag)
  modify fun s => { s with atomNotified := s.atomNotified.insert ⟨atom⟩,
                           sharedLog := s.sharedLog.push (.atomNotified ⟨atom⟩) }

/-- Add a registered atom to the roots of the explanations. -/
def addRoot (atom : Node) : EngineM Unit := do
  -- take the array and the map out of the state, so that they are updated in place
  let (atoms, paths) ← modifyGet fun s => ((s.atoms, s.atomPaths), { s with atoms := #[], atomPaths := {} })
  let atoms := atoms.push atom
  let paths := Uf.EE.subtermPaths atoms paths (atoms.size - 1)
  modify fun s => { s with atoms, atomPaths := paths }

/-- The context of the verified explanations. -/
def exCtx : EngineM Uf.EE.ExCtx := do
  let s ← get
  return { ee := s.ee, roots := s.atoms, paths := s.atomPaths }

end Telos.Solver
