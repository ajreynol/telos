import Telos.Solver.Theory.Arith.Nl.NlModel
import Telos.Solver.Util.Random

/-!
# The state of the nonlinear extension

What cvc5's `NonlinearExtension` (`src/theory/arith/nl/nonlinear_extension.cpp`)
and its `ExtState` (`ext/ext_state.cpp`) keep: the monomial and constraint
databases, the lemmas pending and waiting, the terms of `ExtTheory`, and their
contexts (`NlState.push`, `pop`). The lemmas carry what their certificates need
(`Info`, `Telos/Solver/Theory/Arith/Nl/LemmaProof.lean`).

The extension is a chain of modules, each importing the one before it; the
overview is in `Telos/Solver/Theory/Arith/Nl/NonlinearExtension.lean`.
-/

namespace Telos.Solver.Arith.Nl

/-! ## Lemmas -/

/-- What the certificate of a lemma needs (`Telos/Solver/Theory/Arith/Nl/LemmaProof.lean`). -/
inductive Info where
  | none
  /-- `(=> (= v 0) (= m 0))`: a factor `v` of `m` is zero. -/
  | zero (v m : Node)
  /-- `(=> antec (r m 0))`: `arith_mult_sign`. -/
  | sign (antec m : Node)
  /-- `(=> exp conc)` comparing magnitudes (`ArithNlCompareProofGenerator`). -/
  | compare
  /-- `arith_mult_tangent` with its arguments. -/
  | tangent (a b av bv : Node) (geq : Bool)
  /-- `arith_mult_pos` or `arith_mult_neg` with `mult` and the bound
  `simple`, which the lemma's explanation states up to rewriting. -/
  | bound (mult simple : Node) (pos : Bool)
  /-- The definition `(= k t)` of a factoring skolem. -/
  | factorDef
  /-- A factoring lemma, of a literal and the skolem of `sum`. -/
  | factor (lit k sum : Node)
  /-- Equal monomials by substitution and normalization. -/
  | flatten
  /-- `EXTT_SIMPLIFY`: a monomial simplified by substitution. -/
  | extt
  /-- `(or eq (not eq))`. -/
  | split (eq : Node)
  deriving Inhabited

structure Lemma where
  id : String
  lem : Node
  info : Info := .none
  deriving Inhabited

/-! ## State -/

/-- `ConstraintInfo`. -/
structure CInfo where
  rhs : Node
  coeff : Option Node
  type : Kind
  deriving Inhabited

/-- The relation kinds in cvc5's enumeration order (`EQUAL` first). -/
def kindRank : Kind → Nat
  | .EQUAL => 0 | .LT => 1 | .LEQ => 2 | .GT => 3 | .GEQ => 4 | .DISTINCT => 5 | _ => 6

/-- `joinKinds`. -/
partial def joinKinds (k1 k2 : Kind) : Option Kind :=
  if kindRank k2 < kindRank k1 then joinKinds k2 k1
  else if k1 == k2 then some k1
  else match k1, k2 with
    | .EQUAL, .LEQ | .EQUAL, .GEQ => some .EQUAL
    | .LT, .LEQ => some .LT
    | .LEQ, .GEQ => some .EQUAL
    | .GT, .GEQ => some .GT
    | _, _ => none

/-- `negateKind`. -/
def negateKind : Kind → Kind
  | .LT => .GEQ | .GT => .LEQ | .LEQ => .GT | .GEQ => .LT
  | .EQUAL => .DISTINCT | .DISTINCT => .EQUAL | k => k

/-- `reverseRelationKind`. -/
def reverseKind := ArithMult.reverseKind

/-- A bound: a key `(x, coeff, rhs)` of the maps `d_ci`, `d_ci_exp`,
`d_ci_max`, with its kind, explanation and maximality. -/
structure Bound where
  coeff : Option Node
  rhs : Node
  kind : Kind
  exp : Node
  max : Bool
  deriving Inhabited

/-- The context of a check, from the engine. -/
structure Ctx where
  order : NodeOrder := {}
  /-- The facts of arithmetic, in order (`facts_begin`). -/
  facts : Array Node := #[]
  /-- Arithmetic's shared terms. -/
  shared : Array Node := #[]
  /-- The representative of a term in the equality engine, if it has it. -/
  rep? : Node → Option Node := fun _ => none
  areEqual : Node → Node → Bool := fun a b => a == b
  /-- The classes of the equality engine (`EqClassesIterator`), each with its
  terms (`EqClassIterator`). -/
  classes : Unit → Array (Array Node) := fun _ => #[]
  /-- The logic is quantified (`nlRlvAssertBounds` and the initial sign lemmas
  are off). -/
  quantified : Bool := false
  /-- Pure integer arithmetic (tangent planes interleaved). -/
  pureInt : Bool := false
  /-- The theory of a term (`Env::theoryOf`) is arithmetic. -/
  isArithTheory : Node → Bool := fun _ => true
  /-- The lemmas sent so far, rewritten (the inference manager's cache). -/
  lemmasSent : Std.HashSet Key := {}
  deriving Inhabited

structure Mark where
  terms : Nat
  inactive : Nat
  deriving Inhabited

structure NlState where
  -- `ExtTheory`, in the SAT context: the terms in order of registration, and
  -- whether active; the ones made inactive, on a trail
  terms : Array Node := #[]
  active : Std.HashMap Key Bool := {}
  inactiveTrail : Array Node := #[]
  marks : Array Mark := #[]
  -- in the user context
  ciInactive : Std.HashSet Key := {}
  extLemmas : Std.HashSet Key := {}
  initRefine : Std.HashSet Key := {}
  -- for good
  mdb : MonomialDb := {}
  /-- The constraint database (`ConstraintDb`): the atoms registered, and
  their bounds by monomial (in node order) and maximal monomials. -/
  cRegistered : Std.HashSet Key := {}
  cInfo : Std.HashMap Key (Array (Node × CInfo)) := {}
  cMax : Std.HashMap Key (Array Node) := {}
  /-- The numbers of the terms created during solving: the engine's (`freshIds`),
  given and taken back by each call. -/
  fresh : FreshIds := {}
  /-- `d_tangent_val_bound`. -/
  tangentVal : Std.HashMap (Nat × Key × Key) Node := {}
  factorSkolems : Std.HashMap Key Node := {}
  /-- `d_mono_diff`. -/
  monoDiff : Std.HashMap (Key × Key) Node := {}
  checkCounter : Nat := 0
  /-- The solver's random numbers, given and taken back by each call. -/
  rng : MT := default
  -- of a check
  model : NlModel := {}
  ms : Array Node := #[]
  msVars : Array Node := #[]
  mterms : Array Node := #[]
  tplaneRefine : Std.HashSet Key := {}
  msProc : Std.HashSet Key := {}
  nconstFactor : Std.HashSet Key := {}
  orderVars : Std.HashMap Key Nat := {}
  /-- `d_ci` and its companions: the bounds of each term. -/
  ci : Std.HashMap Key (Array Bound) := {}
  /-- The comparison literals made (`setCompareLit`): their relation and
  sides. -/
  compareLits : Std.HashMap Key (Kind × Node × Node) := {}
  -- the inference manager
  pending : Array Lemma := #[]
  waiting : Array Lemma := #[]
  /-- Lemmas sent at once (`ExtTheory::sendLemma`). -/
  sent : Array Lemma := #[]
  /-- The model is incomplete (`setModelUnsound`). -/
  incomplete : Bool := false
  deriving Inhabited

abbrev NlM := ReaderT Ctx (StateM NlState)

/-- Number the subterms of `t` not numbered yet, as nodes created now. -/
def number (t : Node) : NlM Unit := do
  let o := (← read).order
  modify fun s =>
    let f := s.fresh
    let s := { s with fresh := {} }
    { s with fresh := o.numberFresh f t }

/-- Run `x` on the model, and number the products it built. -/
def liftModel (x : ModelM α) : NlM α := do
  let m ← modifyGet fun s => (s.model, { s with model := {} })
  let (a, m) := x.run m
  let products := m.products
  modify fun s => { s with model := { m with products := #[] } }
  for p in products do number p
  return a

/-- The node order, with the terms numbered in this call. -/
def currentOrder : NlM NodeOrder := return { (← read).order with fresh := (← get).fresh }

/-- The rewrite of `t`. Both are nodes created now, also if `t` is a part of an
inference that is not sent: the products that its rewrite creates have their
numbers from here on. -/
def rw (t : Node) : NlM Node := do
  number t
  let r ← liftModel (NlModel.rwAt t (← currentOrder))
  number r
  return r
def absValue (n : Node) : NlM Node := liftModel (NlModel.abstractValue n)
def concValue (n : Node) : NlM Node := liftModel (NlModel.concreteValue n)

/-- `nm->mkAnd`: `true`, the literal, or the conjunction. -/
def mkAnd (ls : Array Node) : Node :=
  if ls.isEmpty then Node.mkTrue else if ls.size == 1 then ls[0]! else Node.mkNode .AND ls

/-- `Node::negate`. -/
def negateLit : Node → Node
  | .app (.kind .NOT) #[a] => a
  | l => Node.notNode l

/-- `addPendingLemma`: unless it was sent before (the cache of rewritten
lemmas), as a pending or a waiting lemma. -/
def addPending (l : Lemma) (waiting : Bool := false) : NlM Unit := do
  let r ← rw l.lem
  if (← read).lemmasSent.contains ⟨r⟩ then return
  if waiting then modify fun s => { s with waiting := s.waiting.push l }
  else modify fun s => { s with pending := s.pending.push l }

def hasPending : NlM Bool := return !(← get).pending.isEmpty

/-! ## Context -/

namespace NlState

def push (s : NlState) : NlState :=
  { s with marks := s.marks.push ⟨s.terms.size, s.inactiveTrail.size⟩ }

def pop (s : NlState) : NlState := Id.run do
  let some m := s.marks.back? | return s
  let mut s := { s with marks := s.marks.pop }
  for i in [m.inactive:s.inactiveTrail.size] do
    s := { s with active := s.active.insert ⟨s.inactiveTrail[i]!⟩ true }
  for i in [m.terms:s.terms.size] do
    s := { s with active := s.active.erase ⟨s.terms[i]!⟩ }
  return { s with terms := s.terms.shrink m.terms, inactiveTrail := s.inactiveTrail.shrink m.inactive }

/-- `NonlinearExtension::preRegisterTerm`: a monomial is registered with the
extended theory (`ExtTheory::registerTerm`). -/
def preRegisterTerm (s : NlState) (n : Node) : NlState :=
  if !isNlMult n || s.active.contains ⟨n⟩ then s
  else { s with terms := s.terms.push n, active := s.active.insert ⟨n⟩ true }

/-- `hasNlTerms`. -/
def hasNlTerms (s : NlState) : Bool := !s.terms.isEmpty

/-- `ExtTheory::getActive`. -/
def getActive (s : NlState) : Array Node :=
  s.terms.filter fun t => s.active.get? ⟨t⟩ == some true && !s.ciInactive.contains ⟨t⟩

/-- `markInactive` (in the SAT context). -/
def markInactive (s : NlState) (t : Node) : NlState :=
  { s with active := s.active.insert ⟨t⟩ false, inactiveTrail := s.inactiveTrail.push t }

end NlState

end Telos.Solver.Arith.Nl
