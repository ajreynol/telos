import Telos.Solver.Theory.Config
import Telos.Solver.Theory.Unknown
import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.Key
import Telos.Core.Node.Intern
import Telos.Core.Node.FastType
import Telos.Solver.Theory.Uf.EqualityEngine
import Telos.Solver.Theory.Uf.TheoryUf
import Telos.Solver.Theory.Uf.CardinalityExtension
import Telos.Solver.Theory.Uf.DistinctExtension
import Telos.Solver.Theory.Datatypes.TheoryDatatypes
import Telos.Solver.Theory.Sets.TheorySetsPrivate
import Telos.Solver.Theory.Arrays.TheoryArrays
import Telos.Solver.Theory.Strings.PostCheck
import Telos.Solver.Theory.Quantifiers.QuantifiersEngine
import Telos.Solver.Theory.EqBuild
import Telos.Solver.Theory.Uf.Explain
import Telos.Solver.Prop.CnfStream
import Telos.Solver.Prop.SatProof
import Telos.Solver.Theory.Arith.Linear.TheoryArithPrivate
import Telos.Solver.Theory.Arith.Nl.NonlinearExtension

/-!
# The theory engine's state

The state of cvc5's `TheoryEngine` and of what it owns, as one structure
(`State`): the SAT assignment of the engine's stand-in, the registration of
atoms and terms, the theories' fact queues, the shared terms, the central
equality engine and each theory's state, the CNF stream's state and the
bit-blaster's. `EngineM` is the engine's monad, over `Config`
(`Telos/Solver/Theory/Config.lean`). Also the engine's basic actions: spending
resources (`ResourceManager`), emitting theory events, and running the
equality engine.
-/

namespace Telos.Solver

/-- The answer to `check-sat`. -/
inductive Answer where
  | sat
  | unsat
  | unknown
  deriving DecidableEq, Repr, Inhabited

def Answer.name : Answer → String
  | .sat => "sat"
  | .unsat => "unsat"
  | .unknown => "unknown"

/-- The stand-in for the SAT solver: the value of each assigned atom. -/
abbrev Assignment := Std.HashMap Key Bool

/-- A conflict whose explanation is left to `run` (`Config.defer`). -/
inductive Pending where
  /-- A propagated literal that is false. -/
  | prop (lit : Node)
  /-- A merge of the constants `a` and `b` in the equality engine. -/
  | constants (a b : Node)
  /-- A conflict of the theory of datatypes (its event is already emitted). -/
  | dt (cf : Datatypes.Conflict)
  /-- A conflict or a lemma of linear arithmetic, with its certificate. -/
  | arith (cert : LinCert)
  /-- A lemma of linear arithmetic, certified from its literals
  (`Arith.clauseCert`) when a refutation uses it. -/
  | arithClause
  /-- A conflict of the theory of sets: its inference and the conflict sent. -/
  | sets (id : String) (conf : Node)
  /-- A conflict of the theory of strings: its inference and its premises
  before their explanation. -/
  | strings (id : String) (premises : Array Node)
  /-- A lemma of the quantifiers engine, rewritten at cvc5's node order (its
  instance's nodes numbered as the substitution makes them): not oriented
  again. A datatype split preserves the normal form of its original atom. -/
  | quant (splitOf ceGuard : Option Node)
  /-- The conflict `UF_DISTINCT_DEQ`: the members `a` and `b` of the asserted
  `distinct` `d` are equal. -/
  | distinct (a b d : Node)
  /-- The lemma `UF_DISTINCT_DEQ_MODEL`, `(not (and (= a b) d))`, for the
  members `a` and `b` of the asserted `distinct` `d`, equal in the model. -/
  | distinctModel (a b d : Node)
  deriving Inhabited

/-- The source of a formula given to the CNF stream (`Cnf.ClauseTag.src`), for
the certificate of a refutation. -/
inductive SatSource where
  /-- The input formula of this index. -/
  | input (i : Nat)
  /-- A theory lemma, as given to the CNF stream, with a proof of `(F, true)`
  (`Telos/Solver/Theory/Datatypes/LemmaProof.lean`), if any, made when a refutation uses it. -/
  | lemma (cert : Uf.EE.PCM (Option (Node × EqProof)))
  /-- The negation of a theory conflict, with its certificate, if any. -/
  | theory (cert : Option (Array Node × EqProof))
  /-- A conflict of linear arithmetic, or a lemma's clause, with its
  certificate, if any (`SatProof.Just.arith`), made when a refutation uses it. -/
  | arith (cert : Unit → Option (Array Node × LinCert))
  /-- The defining clauses of this BV atom's circuit output. -/
  | bv (i : Nat)
  /-- A clause that follows by unit propagation from these clauses, with their
  certificates (`stepClauses`). -/
  | derived (aux : Array (Array Node × Option SatProof.Just))
  deriving Inhabited

/-- The context-dependent state of the engine saved at a push (cvc5's `CDO`s
and `CDList`s: the theory engine's flags, the facts of the theories, the
propagated literals, the SAT assignment, the preregistration cache). -/
structure Saved where
  assignTrail : Nat
  preregLog : Nat
  ufFacts : Nat
  ufHead : Nat
  dtFacts : Nat
  dtHead : Nat
  setsFacts : Nat
  setsHead : Nat
  arraysFacts : Nat
  arraysHead : Nat
  stringsFacts : Nat
  stringsHead : Nat
  arithFacts : Nat
  arithHead : Nat
  factsAsserted : Bool
  inConflict : Bool
  theoryConflict : Bool
  propagated : Nat
  asserted : Nat
  sharedLog : Nat
  registerLog : Nat
  skActive : Nat
  ufFunctionTerms : Nat
  arithShared : Nat
  setsShared : Nat
  stringsShared : Nat
  atomRequests : Nat
  stringsFmfIndex : Nat
  deriving Inhabited

/-- The values of the nonlinear extension's model, in its order and by term
(theory combination asks for the value of one term at a time). -/
structure NlValues where
  values : Array (Node × Rat)
  byTerm : Std.HashMap Key Rat := values.foldl (fun h (n, q) => h.insert ⟨n⟩ q) {}

/-- The records of the literals given to theories (`markKey`). -/
inductive MarkRecord where
  /-- The theories that explain by the central equality engine share one. -/
  | central
  | arith
  | arrays
  /-- The theory of the type of an equality that it does not own received it. -/
  | ofType
  deriving DecidableEq, Inhabited

/-- A literal in one of the records. -/
structure MarkKey where
  lit : Node
  record : MarkRecord
  deriving Inhabited

instance : BEq MarkKey := ⟨fun a b => a.record == b.record && a.lit == b.lit⟩
instance : Hashable MarkKey := ⟨fun k => match k.record with
  | .central => k.lit.hash
  | .arith => k.lit.hash + 1
  | .arrays => k.lit.hash + 2
  | .ofType => k.lit.hash + 3⟩

/-- An undo entry of the shared terms database and the propagation marks (cvc5's
context-dependent maps). -/
inductive SharedUndo where
  /-- A shared term was added to those of the atom, the last. -/
  | atomTerms (atom : Key)
  | atomNotified (atom : Key)
  /-- The theories of the `i`-th shared term of the atom changed. -/
  | termTheories (atom : Key) (i old : Nat)
  | notified (t : Key) (old : Option Nat)
  | markedBuiltin (lit : MarkKey)
  | sharedArith (lit : Key)
  | propagator (lit : Key)
  | givenByArith (lit : Key)
  deriving Inhabited

/-- What the theory engine needs of a literal that it is given, made once for
each literal of the SAT solver. -/
structure LitInfo where
  lit : Node
  atom : Node
  pol : Bool
  /-- The theory that owns the atom. -/
  owner : Theory
  /-- An equality literal with its sides swapped, but none with strings: a
  theory that was given it is not given `lit` (`assertLit`). -/
  flipped : Option Node

structure State where
  /-- The one copy of each node of the formulas sent to the SAT solver
  (`internC`). -/
  nodes : Proof.InternState := {}
  /-- Solver resources spent, across all SAT levels and restarts. -/
  resourcesUsed : Nat := 0
  resourceOut : Bool := false
  /-- The SAT solver is searching (MiniSat's `minisat_busy`): the clauses of a
  lemma are queued, and its unit clauses are not assigned yet. -/
  satBusy : Bool := false
  events : Array Event := #[]
  /-- The linear arithmetic solver (`Telos/Solver/Theory/Arith/`). -/
  arith : Arith.State := {}
  /-- The nonlinear extension (`Telos/Solver/Theory/Arith/Nl/`). -/
  nl : Arith.Nl.NlState := {}
  /-- The theory and inference id of each lemma and conflict sent, and the
  label of each source of clauses (for the diagnosis of a certificate that
  does not check). -/
  lemmaIds : Std.HashMap Key String := {}
  srcLabels : Std.HashMap Nat String := {}
  /-- cvc5's `TheoryPreprocessor` for lemmas (`preprocessLemma`), for the whole
  run: its cache and the terms it purified. -/
  tpp : Preprocess.TppState := {}
  /-- The theory and id of the last `modelUnsound` event. -/
  modelUnsoundWhy : Option (String × String) := none
  /-- The model of arithmetic as the nonlinear extension repaired it, at its
  last full-effort check (`d_arithModelCache`). -/
  nlModel : Option NlValues := none
  /-- The SAT context level. -/
  level : Nat := 0
  assignment : Assignment := {}
  /-- The atoms registered with the SAT solver (context dependent, as a lemma's
  atoms are registered again after a backtrack), and their order. -/
  registered : Std.HashSet Key := {}
  /-- The atoms waiting to be preregistered (`d_preregisterQueue`), and whether
  one is being preregistered (`d_inPreregister`): an atom met while another is
  (the atom of a lemma sent then) is preregistered after it. -/
  preregQueue : Array Node := #[]
  inPrereg : Bool := false
  registerLog : Array Key := #[]
  /-- The theories each term was preregistered with, as a set of theory
  indices (`PreRegisterVisitor::d_visited`). -/
  preregVisited : Std.HashMap Key Nat := {}
  /-- Facts were asserted to a theory since the last round of checks
  (`TheoryEngine::d_factsAsserted`). -/
  factsAsserted : Bool := false
  /-- `TheoryEngine::d_inConflict`. -/
  inConflict : Bool := false
  /-- A theory reported a conflict (rather than propagating a false literal). -/
  theoryConflict : Bool := false
  /-- The literals propagated to the SAT solver since it last looked
  (`TheoryEngine::d_propagatedLiterals`). -/
  propagated : Array Node := #[]
  /-- The theories that were given a literal. -/
  used : Array Theory := #[]
  /-- The literals asserted, in order. -/
  asserted : Array Node := #[]
  /-- The explanations for which the verified one did not apply. -/
  unverifiedExplains : Nat := 0
  /-- The conflict left to `run`. -/
  pending : Option Pending := none
  /-- UF's facts, and how many it has processed. -/
  ufFacts : Array Node := #[]
  ufHead : Nat := 0
  /-- The facts of the theory of datatypes, and how many it has processed. -/
  dtFacts : Array Node := #[]
  dtHead : Nat := 0
  /-- The facts asserted to the theory of sets (`Theory::d_facts`), and the
  next to process. -/
  setsFacts : Array Node := #[]
  setsHead : Nat := 0
  /-- The facts asserted to the theory of arrays, and the next to process. -/
  arraysFacts : Array Node := #[]
  arraysHead : Nat := 0
  /-- The facts asserted to the theory of strings, and the next to process. -/
  stringsFacts : Array Node := #[]
  stringsHead : Nat := 0
  /-- The first string length bound not yet refuted in this SAT context. -/
  stringsFmfIndex : Nat := 0
  /-- The quantifiers engine (`Telos/Solver/Theory/Quantifiers/QuantifiersEngine.lean`), its facts
  and how many it processed, and their sizes saved at each push. -/
  quant : Quantifiers.Eng := {}
  quantFacts : Array Node := #[]
  quantHead : Nat := 0
  quantSaved : Array (Nat × Nat) := #[]
  /-- The level at which a theory set the model unsound (`TheoryEngine::d_modelUnsound`,
  context dependent): the answer is then `unknown`. -/
  modelUnsoundAt : Option Nat := none
  /-- The facts of arithmetic, and how many it has processed (context
  dependent). -/
  arithFacts : Array Node := #[]
  arithHead : Nat := 0
  /-- A theory sent a lemma, which `solve` cannot use (it has no SAT solver). -/
  lemmaSent : Bool := false
  /-- The shared terms database (`SharedTermsDatabase`): the shared terms of
  each atom with the theories that share them, the place of each term there, and
  the theories already notified of each term. -/
  atomTerms : Std.HashMap Key (Array (Node × Nat)) := {}
  termIndex : Std.HashMap (Key × Key) Nat := {}
  /-- The atoms whose shared terms were all notified (`preNotifySharedFact`). -/
  atomNotified : Std.HashSet Key := {}
  notified : Std.HashMap Key Nat := {}
  /-- The literals asserted to the theories (`d_propagationMap`, by target),
  each with its time: the number of literals asserted by then, it included
  (`d_propagationMapTimestamp`). -/
  markedBuiltin : Std.HashMap MarkKey Nat := {}
  /-- The literals the shared solver asserted to arithmetic: the equality
  engine explains them (`d_propagationMap` has them from `THEORY_BUILTIN`). -/
  sharedArith : Std.HashSet Key := {}
  /-- The literals propagated to the SAT solver (`d_propagationMap`): the
  theory that propagated each first, which explains it, and the time; `none` for
  one that was true already (`State.propagatedBy`). -/
  propagator : Std.HashMap Key (Option (Theory × Nat)) := {}
  /-- The equalities that arithmetic gave to the central equality engine before
  the SAT solver did, which arithmetic explains there, each with the time
  (`d_propagationMap`, from `THEORY_ARITH` to `THEORY_BUILTIN`). -/
  givenByArith : Std.HashMap Key Nat := {}
  /-- Arithmetic knows of the engine's conflict (its `TheoryState` is notified),
  and propagates nothing more. -/
  arithNotified : Bool := false
  sharedLog : Array SharedUndo := #[]
  /-- The lemmas sent, whose atoms are to be preregistered (`flushLemmas`). -/
  lemmaQueue : Array Node := #[]
  /-- In a replay: inside a call of `TheoryEngine::check`, and whether the last
  check was of the last theory of a round. -/
  inCheckCall : Bool := false
  lastWasLast : Bool := false
  /-- In a replay: the literals propagated in the last call of the checks, that
  the SAT solver is to assert, in order. -/
  pendingProps : Array Node := #[]
  ee : Uf.EE.EqualityEngine := default
  /-- What the equality engine reads that the configuration decides
  (`initSolvers`). -/
  eeFixed : Uf.EE.FixedCtx := { congruenceKinds := fun _ => false }
  /-- The atoms assigned, in order, for backtracking the assignment. -/
  assignTrail : Array Key := #[]
  /-- The previous values of the entries of `preregVisited` set, in order. -/
  preregLog : Array (Key × Option Nat) := #[]
  /-- The context-dependent state saved at each push: the `i`-th, when
  leaving level `i`. -/
  saved : Array Saved := #[]
  /-- The certificate of the conflict: its assumptions and a proof of
  `(true, false)` from them (`Telos/Solver/Theory/Uf/EqProof.lean`), or why there is
  none. -/
  cert : Except String (Array Node × EqProof) := .error "no conflict"
  -- with a SAT solver (`Config.satMode`):
  /-- Sorts registered for UF cardinality decisions, in discovery order. -/
  ufCardSorts : Array Nat := #[]
  /-- Positive cardinality guards read from the current SAT assignment. -/
  ufCardBounds : Array Uf.Cardinality.Bound := #[]
  /-- The CNF stream. -/
  cnf : Cnf.State := {}
  bvInputs : Bv.BitBlast.Inputs := {}
  bvCircuit : Bv.BitBlast.Circuit := {}
  bvAtoms : Array Node := #[]
  bvSeen : Std.HashSet Key := {}
  bvPending : Array Node := #[]
  /-- During theory combination, the SAT solver's assignment, and the values of
  bit-vector terms in it that were asked for (`TheoryBV::d_modelCache`). -/
  bvValues : Option (Array Minisat.LBool × Std.HashMap Key (Option MVal)) := none
  /-- The literals the SAT solver assigned, to be asserted at the next check
  (`TheoryProxy::d_queue`). -/
  satQueue : Array LitInfo := #[]
  /-- The records of the SAT solver's literals made so far, by `Lit.x`. -/
  litInfos : Array (Option LitInfo) := #[]
  /-- The theory atoms that got SAT literals, with the context level at which
  they were preregistered (`TheoryPreregistrar::d_sat_literals`). -/
  satLiterals : Array (Node × Nat) := #[]
  /-- The lemmas and conflicts (`true`, with a certificate) to give to the CNF
  stream. -/
  satLemmaQueue : Array (Node × Bool × Option Pending × Uf.EE.PCM (Option EqProof)) := #[]
  /-- Arithmetic requested a restart after its pending lemmas. -/
  arithRestart : Bool := false
  /-- The sources of the formulas given to the CNF stream. -/
  satSources : Array SatSource := #[]
  /-- The formulas given to the decision engine since it last took them (the
lemmas, as `TheoryProxy::notifyAssertion`), and the skolem definitions that
became active (its local assertions). -/
  decisionQueue : Array Node := #[]
  decisionLocalQueue : Array Node := #[]
  /-- The skolem definitions (`SkolemDefManager`): of each skolem, and those
  active (context dependent, in order). -/
  skDefs : Std.HashMap Key Node := {}
  skActive : Array Node := #[]
  skActiveSet : Std.HashSet Key := {}
  /-- UF's function applications (`d_functionsTerms`, context dependent), for
  its care graph. -/
  ufFunctionTerms : Array Node := #[]
  /-- The prefix of registered conversions checked for unsigned range lemmas.
  The lemmas survive SAT backtracking. -/
  ufRangeHead : Nat := 0
  /-- The conversions registered in this solve and the ones already expanded. -/
  ufConversions : Array Node := #[]
  ufConversionSeen : Std.HashSet Key := {}
  ufReduced : Std.HashSet Key := {}
  /-- Arithmetic's shared terms (its `TheoryState::getSharedTerms`, context
  dependent), in order. -/
  arithShared : Array Node := #[]
  /-- The shared terms of the theory of sets (`Theory::d_sharedTerms`). -/
  setsShared : Array Node := #[]
  /-- The shared terms of the theory of strings (`shared_terms_begin`). -/
  stringsShared : Array Node := #[]
  /-- The atoms requested for theories (`AtomRequests`, context dependent): when
the first, a literal of the SAT solver, is asserted, the second is asserted to
the theory too, with the polarity of the literal (`ensureLemmaAtoms`). -/
  atomRequests : Array (Node × Node × Theory) := #[]
  /-- The lemmas the builtin theory sent (the combination splits), rewritten
  (its inference manager's cache). -/
  builtinLemmas : Std.HashSet Key := {}
  /-- A skolem definition became active in the last check
  (`d_activatedSkDefs`). -/
  activatedSkDefs : Bool := false
  /-- The outputs of the linear solver left to `flushArithDeferred`. -/
  arithDeferred : Array Arith.Output := #[]
  /-- `TheoryEngine::d_outputChannelUsed` and `d_lemmasAdded`, since the last
  check. -/
  outputUsed : Bool := false
  lemmasAdded : Bool := false
  /-- Something the SAT solver cannot be given (a literal with no SAT
  literal): the answer is then `unknown`. -/
  satError : Option Unknown := none
  /-- The caches of the certificates (the rewrite cache, and the proofs of the
  internal facts of strings), kept for the whole run, as cvc5 keeps its
  rewriter's cache. -/
  pcache : Uf.EE.ProofCache := {}

/-- The theory that propagated a literal to the SAT solver, and the time. -/
def State.propagatedBy (s : State) (lit : Node) : Option (Theory × Nat) := (s.propagator.get? ⟨lit⟩).join

abbrev EngineM := ReaderT Config (StateM State)

/-- The one copy kept of `n`, for a formula on its way to the SAT solver. The
theories look terms up by node, in the equality engine, the term database and
the rewriter's caches. Lemmas are built anew, and a lookup by another copy of a
term than the one stored compares the two in full. -/
def internC (n : Node) : EngineM Node :=
  modifyGet fun s =>
    let nodes := s.nodes
    let s := { s with nodes := {} }
    let (n, nodes) := (Proof.intern n).run nodes
    (n, { s with nodes })

/-- Charge one SAT search iteration or one round of theory checking. -/
def spendResource : EngineM Bool := do
  let some limit := (← read).resourceLimit | return true
  if (← get).resourcesUsed ≥ limit then
    modify fun s => { s with resourceOut := true }
    return false
  modify fun s => { s with resourcesUsed := s.resourcesUsed + 1 }
  return true

/-- Run a computation with the engine's proof cache (taken out of the state
meanwhile, so that it is updated in place). -/
def withPCache {α : Type} (x : Uf.EE.PCM α) : EngineM α := modifyGet fun s =>
  let c := s.pcache
  let s := { s with pcache := {} }
  let (a, c) := x.run c
  (a, { s with pcache := c })

instance : MonadRwCache EngineM where
  modifyGetRw f := withPCache (MonadRwCache.modifyGetRw f)

/-- The order of node ids, with the nodes created so far during solving. -/
def engineOrder : EngineM NodeOrder :=
  return { (← read).order with fresh := (← get).ee.freshIds }

/-- Take the rewrite cache, to lend it to a theory's state. (Before anything that
keeps a copy of the engine's state, so that it is updated in place.) -/
def takeRwCache : EngineM RwCache := modifyGet fun s =>
  let ⟨rw, facts⟩ := s.pcache
  (rw, { s with pcache := { rw := {}, facts } })

/-- Give the rewrite cache back. -/
def putRwCache (rw : RwCache) : EngineM Unit :=
  let ⟨map, memo⟩ := rw
  modify fun s => { s with pcache := { s.pcache with rw := ⟨map, memo.bounded⟩ } }

/-- The rewrite of `t` in the engine's order of nodes (`engineOrder`). -/
def engineRewrite (t : Node) : EngineM Node := do
  rewriteAt t (← engineOrder) (← read).strictUserPatterns

def emit (e : Event) : EngineM Unit := do
  -- (the lemmas' and conflicts' theories and ids, to name those whose clauses
  -- lack a certificate, `SatSource` labels)
  match e with
  | .lemma _ T id lem => modify fun s => { s with lemmaIds := s.lemmaIds.insert ⟨lem⟩ s!"{T.name} {id}" }
  | .conflict _ T id exp => modify fun s => { s with lemmaIds := s.lemmaIds.insert ⟨exp⟩ s!"{T.name} {id} (conflict)" }
  | .modelUnsound _ T id => modify fun s => { s with modelUnsoundWhy := some (T.name, id) }
  | _ => pure ()
  if (← read).events then modify fun s => { s with events := s.events.push e }
  if (← read).traceEvents then dbgTrace (e.print {}) fun _ => pure ()

def level : EngineM Nat := do return (← get).level

/-- The atom and polarity of a literal. -/
def atomOf (lit : Node) : Node × Bool :=
  match lit with
  | .app (.kind .NOT) #[a] => (a, false)
  | _ => (lit, true)

/-- Whether an atom is a theory atom, given to a theory solver, rather than a
Boolean variable, which only the SAT solver sees. -/
def isTheoryAtom (c : Config) (atom : Node) : Bool :=
  c.theoryOf atom != .THEORY_BOOL

/-- What the equality engine reads that the configuration decides. -/
def fixedEeCtx (c : Config) : Uf.EE.FixedCtx :=
  let dt := c.dtSolver
  let sets := c.setsSolver
  let arrs := c.arraysSolver
  let strs := c.stringsSolver
  let bv := c.theories.contains .THEORY_BV
  let arith := c.arithSolver
  let base : Uf.EE.FixedCtx := {
    congruenceKinds := fun k => Uf.congruenceKind k || (arrs && Arrays.congruenceKind k) ||
      (dt && Datatypes.congruenceKind k) || (sets && Sets.congruenceKind k) ||
      (strs && Strings.congruenceKind k) || (bv && Bv.BitBlast.congruenceKind k)
    -- Arithmetic's `EqualitySolver::finishInit` registers NONLINEAR_MULT.
    congruenceTerm := fun t => arith && Arith.Nl.isNlMult t
    interpretedKinds := fun k => Uf.conversionKind k || (strs && Strings.interpretedKind k)
    cvc5Order := c.cvc5Order, declOrder := c.declOrder, order := c.order
    -- (what `processNotes` does with them)
    notesClasses := c.eeEvents || c.finiteModelFind || c.quantSolver
    notesMerges := c.eeEvents }
  -- UF gets merges from the central engine only with finite model finding
  -- (`TheoryUF::needsEqualityEngine`), which its `distinct` extension needs
  let ufMerges := c.finiteModelFind
  -- the theories' handlers, in the order of their ids
  let onNote := fun assignment n ee =>
    let ctx : Uf.EE.Ctx := { base with assignment }
    let ee := if ufMerges then Uf.Distinct.onNote n ee else ee
    let ee := if arrs then Arrays.onNote ctx n ee else ee
    let ee := if dt then Datatypes.onNote ctx n ee else ee
    let ee := if sets then Sets.onNote ctx n ee else ee
    if strs then Strings.onNote ctx n ee else ee
  if ufMerges || arrs || dt || sets || strs then { base with onNote } else base

/-- What the solvers' states keep of the configuration, before their first use:
the equality engine's fixed context, and arithmetic's options. -/
def initSolvers : EngineM Unit := do
  let c ← read
  modify fun s => { s with eeFixed := fixedEeCtx c, arith := { s.arith with opts := c.arith } }

/-- The equality engine's view of the engine. -/
def eeCtx : EngineM Uf.EE.Ctx := do
  let s ← get
  return { toFixedCtx := s.eeFixed, assignment := s.assignment }

/-- Take the equality engine out of the state for a call, with the rewrite cache
and the engine's conflict flag, which is context dependent, and so the source
of truth. -/
@[noinline] def State.lendEE (s : State) : Uf.EE.EqualityEngine × State :=
  let ee := s.ee
  let ⟨rwc, facts⟩ := s.pcache
  let conflict := s.inConflict
  let s := { s with ee := default, pcache := { rw := {}, facts } }
  ({ ee with notes := #[], teConflict := conflict, rwc }, s)

/-- Put it back after the call; its notes. -/
@[noinline] def State.takeBackEE (s : State) (ee : Uf.EE.EqualityEngine) : Array Uf.EE.Note × State :=
  let notes := ee.notes
  let ⟨map, memo⟩ := ee.rwc
  let ee := { ee with notes := #[], rwc := {} }
  (notes, { s with ee, pcache := { s.pcache with rw := ⟨map, memo.bounded⟩ } })

/-- Run an operation of the equality engine, and take its notes. -/
def runEE (x : Uf.EE.EEM α) : EngineM (α × Array Uf.EE.Note) := do
  let ctx ← eeCtx
  let ee ← modifyGet State.lendEE
  let (a, ee) := (x.run ctx).run ee
  let notes ← modifyGet (·.takeBackEE ee)
  return (a, notes)

end Telos.Solver
