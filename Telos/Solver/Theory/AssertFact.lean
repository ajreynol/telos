import Telos.Core.InPlace
import Telos.Solver.Theory.SharedTermsDatabase

/-!
# Asserting facts to the theories

cvc5's `TheoryEngine::assertFact` and `assertToTheory`: a literal the SAT
solver assigned goes to the theory of its atom, and, for shared terms, to the
theories that share them. Also the assignment of a literal and the push of a
decision level (`Context::push`).
-/

namespace Telos.Solver

/-- The record of a literal. -/
def LitInfo.of (c : Config) (lit : Node) : LitInfo :=
  let (atom, pol) := atomOf lit
  -- (with strings, telos's orientation of equalities follows cvc5's node ids
  -- closely enough to keep an equality and the flipped one apart, as cvc5 does)
  let flipped := if atom.getKind == .EQUAL && !c.stringsSolver then some (flipEq lit) else none
  { lit, atom, pol, owner := c.theoryOf atom, flipped }

/-- `Theory::assertFact`, via `TheoryEngine::assertFact`: the literal is given
to the theory of its atom. -/
partial def assertLit (l : LitInfo) (fromSat : Bool := true) (to : Option Theory := none) : EngineM Unit := do
  let lit := l.lit
  let atom := l.atom
  let pol := l.pol
  -- (a Boolean variable is only the SAT solver's; in conflict, nothing to do)
  if l.owner == .THEORY_BOOL || (← get).inConflict then return
  let c ← read
  let sharing := fromSat && c.sharing
  if sharing then preNotifySharedFact atom
  let isEq := atom.getKind == .EQUAL
  -- the literal is marked as asserted to the central equality engine's
  -- theories; a theory is not given it twice (`markPropagation`)
  let T := to.getD l.owner
  let key := markKey T lit
  if ← isMarked key then return
  if let some flipped := l.flipped then
    if ← isMarked { key with lit := flipped } then return
  markGiven key
  emit (.assert (← level) T lit)
  modifyInPlace fun s => { s with factsAsserted := true, used := addTheory s.used T }
  -- (whatever the theory: the term database reads the facts of all)
  markRelevant lit
  if T == .THEORY_UF then modifyInPlace fun s => { s with ufFacts := s.ufFacts.push lit }
  if T == .THEORY_DATATYPES then modifyInPlace fun s => { s with dtFacts := s.dtFacts.push lit }
  if T == .THEORY_SETS then modifyInPlace fun s => { s with setsFacts := s.setsFacts.push lit }
  if T == .THEORY_ARRAYS then modifyInPlace fun s => { s with arraysFacts := s.arraysFacts.push lit }
  if T == .THEORY_STRINGS then modifyInPlace fun s => { s with stringsFacts := s.stringsFacts.push lit }
  if T == .THEORY_ARITH then modifyInPlace fun s => { s with arithFacts := s.arithFacts.push lit }
  if T == .THEORY_QUANTIFIERS then modifyInPlace fun s => { s with quantFacts := s.quantFacts.push lit }
  if c.satMode && T == .THEORY_BV then queueBvAtom atom
  -- BV uses the equality engine in lazy bit-blasting. Equalities participate
  -- in congruence as well as in the bit-blasted constraints.
  if T == .THEORY_BV && isEq then
    withEE (do let _ ← Uf.EE.assertEquality atom pol lit)
  -- an equality goes to the shared solver too (`THEORY_BUILTIN`), unless its
  -- theory explains by the central equality engine (it is marked already):
  -- asserted to the equality engine now (`SharedTermsDatabase::assertShared`)
  if sharing && isEq && (T == .THEORY_ARITH || T == .THEORY_ARRAYS) then
    let k : MarkKey := ⟨lit, .central⟩
    if !(← isMarked k) then
      markGiven k
      withEE (do let _ ← Uf.EE.assertEquality atom pol lit)
  -- a literal of arrays that is not an equality (a read of Booleans), which
  -- arrays may assert to the central equality engine, is the SAT solver's for
  -- `THEORY_BUILTIN` too (its explanation is the literal itself)
  if sharing && !isEq && T == .THEORY_ARRAYS then
    let k : MarkKey := ⟨lit, .central⟩
    if !(← isMarked k) then markGiven k
  -- the atoms requested on this one (`d_atomRequests`): asserted to their
  -- theories, and to the shared solver (`THEORY_BUILTIN`)
  if sharing && isEq then
    for (trig, a, T') in (← get).atomRequests do
      if trig != atom then continue
      let toAssert := if pol then a else Node.notNode a
      assertLit (.of c toAssert) (fromSat := false) (to := some T')
      let k : MarkKey := ⟨toAssert, .central⟩
      if !(← isMarked k) && !(← get).inConflict then
        markGiven k
        withEE (do let _ ← Uf.EE.assertEquality a pol toAssert)

/-- `assertLit` of a literal that is not the SAT solver's. -/
def assertFact (lit : Node) (fromSat : Bool := true) (to : Option Theory := none) : EngineM Unit := do
  assertLit (.of (← read) lit) fromSat to

/-- The SAT solver assigns `lit` and asserts it. -/
def assign (lit : Node) : EngineM Unit := do
  let (atom, pol) := atomOf lit
  modifyInPlace fun s => { s with assignment := s.assignment.insert ⟨atom⟩ pol,
                                  assignTrail := s.assignTrail.push ⟨atom⟩,
                                  asserted := s.asserted.push lit }
  assertFact lit

/-! ## Context levels -/

instance : Inhabited Key := ⟨⟨default⟩⟩

/-- Enter a new SAT context level (`Context::push`). A theory that is off saves
nothing, so that `popTo` leaves it as it is (the equality engine's are skipped
by their own `push`). -/
def pushLevel : EngineM Unit := do
  let c ← read
  let arith := c.arithSolver
  let nl := c.nlSolver
  let quant := c.quantSolver
  modify fun s =>
    let sv : Saved := ⟨s.assignTrail.size, s.preregLog.size, s.ufFacts.size, s.ufHead,
      s.dtFacts.size, s.dtHead, s.setsFacts.size, s.setsHead, s.arraysFacts.size, s.arraysHead, s.stringsFacts.size, s.stringsHead, s.arithFacts.size, s.arithHead, s.factsAsserted, s.inConflict, s.theoryConflict, s.propagated.size, s.asserted.size,
      s.sharedLog.size, s.registerLog.size, s.skActive.size, s.ufFunctionTerms.size, s.arithShared.size,
      s.setsShared.size, s.stringsShared.size, s.atomRequests.size, s.stringsFmfIndex⟩
    { s with saved := s.saved.push sv, level := s.level + 1, ee := Uf.EE.push s.ee,
             arith := if arith then s.arith.push else s.arith,
             nl := if nl then s.nl.push else s.nl,
             quant := if quant then { s.quant with st := s.quant.st.push } else s.quant,
             quantSaved := s.quantSaved.push (s.quantFacts.size, s.quantHead) }

end Telos.Solver
