import Telos.Core.InPlace
import Telos.Solver.Theory.Quantifiers.QuantConflictFind
import Telos.Solver.Theory.Quantifiers.Ematching.Trigger
import Telos.Solver.Theory.Quantifiers.AlphaEquivalence

/-!
# The quantifiers engine's state, and instantiation

The state of cvc5's quantifiers engine beyond the term database (the
information of conflict-based instantiation, the data of E-matching), what a
call of the engine gives back, and the instantiation manager
(`Instantiate::addInstantiation`): instantiations are skipped when the
instance is entailed (`inst-no-entail`) or recorded, and the lemma
`(=> q body)` is rewritten and sent once (the inference manager's cache).
-/

namespace Telos.Solver.Quantifiers

/-- The instantiator of a formula (`CegInstantiator`, `Telos/Solver/Theory/Quantifiers/Cegqi/InstStrategyCegqi.lean`), as
registered with its counterexample lemma: its number, its instantiation
constants, the variables to solve for, in order, the atoms of the lemma, and
whether it has nested quantifiers. -/
structure CegInst where
  id : Nat
  inputVars : Array Node := #[]
  vars : Array Node := #[]
  ceAtoms : Std.HashSet Key := {}
  nested : Bool := false
  deriving Inhabited

/-- Dynamic datatype splitting (user context). -/
structure DSplitState where
  candidates : Array (Node × Nat) := #[]
  owned : Std.HashSet Key := {}
  added : Std.HashSet Key := {}
  /-- Constructor field variables, indexed by the body and the variable split. -/
  vars : Std.HashMap (Key × Key) (Array Node) := {}
  nextVar : Nat := 0
  deriving Inhabited

/-- A domain restriction used by bounded instantiation. -/
inductive BoundDomain where
  | intRange (lower upper : Node)
  | setMembers (set : Node)
  | boolean

/-- The quantifiers engine's state. -/
structure Eng where
  st : State := {}
  /-- The information of each registered formula (`d_qinfo`, user context). -/
  qinfo : Std.HashMap Key QInfo := {}
  /-- `d_func_rel_dom`: the formulas whose propagating variables have each
  operator. -/
  funcRelDom : Std.HashMap Key (Array Node) := {}
  /-- E-matching (`Telos/Solver/Theory/Quantifiers/Ematching/Trigger.lean`). -/
  em : EmData := {}
  /-- Alpha-equivalence (`Telos/Solver/Theory/Quantifiers/AlphaEquivalence.lean`). -/
  alpha : AlphaDb := {}
  dsplit : DSplitState := {}
  /-- Counterexample-guided instantiation (`Telos/Solver/Theory/Quantifiers/Cegqi/InstStrategyCegqi.lean`, user context): the
  formulas it handles (`d_do_cbqi`), numbered; their instantiators, and those
  nested in each; the counterexample literals, in the order their decision
  strategies are registered; the Boolean constants whose values it reads, and
  the SAT solver's values of them. -/
  doCbqi : Std.HashMap Key Bool := {}
  cegIds : Std.HashMap Key Nat := {}
  cegQuants : Array Node := #[]
  cegInsts : Std.HashMap Key CegInst := {}
  cegChildren : Std.HashMap Key (Array Node) := {}
  ceLits : Array Node := #[]
  ceBools : Array Node := #[]
  /-- The variables of each bounded formula and their domains, in dependency order. -/
  bintBounds : Std.HashMap Key (Array (Node × BoundDomain)) := {}
  /-- Bounded integers (`BoundedIntegers`, user context): the ranges of the
  variables of the bounded formulas (`d_ranges`), each with its decision
  strategy (`IntRangeDecisionHeuristic`, `STRAT_QUANT_BOUND_INT_SIZE`), in the
  order of registration. -/
  bintRanges : Array Node := #[]
  ceVals : Std.HashMap Key Bool := {}
  /-- The round's: the inactive formulas (`isQuantifierActive`), the active
  innermost ones, and whether an instantiator found no instance. -/
  inactiveQuants : Std.HashSet Key := {}
  cegActive : Array Node := #[]
  cegIncomplete : Bool := false
  /-- The nodes made while solving, numbered (the equality engine's
  `freshIds`, given and taken back by each call). -/
  fresh : FreshIds := {}
  deriving Inhabited

/-- A trigger made (`-o trigger`): its formula, its terms, and its tag
(`simple`, `multi`, or none); or a formula with no trigger (`no-trigger`). -/
inductive TrigOut where
  | trigger (q : Node) (nodes : Array Node) (tag : String) (user : Bool := false)
  | noTrigger (q : Node)
  deriving Inhabited

/-- What a call of the engine gives back. -/
structure Out where
  lemmas : Array Lemma := #[]
  /-- The skolems created, in order. -/
  skolems : Array Node := #[]
  /-- The model is unsound (`setModelUnsound`, `QUANTIFIERS`). -/
  modelUnsound : Bool := false
  /-- Another check is asked for (`markUsed`). -/
  markUsed : Bool := false
  /-- With the number of lemmas before each. -/
  triggers : Array (Nat × TrigOut) := #[]
  deriving Inhabited

abbrev EM := StateT Eng (StateT Out (ReaderT Ctx Id))

@[inline] def ectx : EM Ctx := (read : ReaderT Ctx Id Ctx)

instance : MonadRwCache EM where
  modifyGetRw f := modifyGet fun e =>
    -- (the cache taken out first, so that it is updated in place)
    let st := e.st
    let e := { e with st := default }
    let c := st.rwc
    let st := { st with rwc := {} }
    let (a, c) := f c
    (a, { e with st := { st with rwc := c } })

/-- The rewrite of `t` in the current order of nodes. -/
def erw (t : Node) : EM Node := do
  let c ← ectx
  rewriteAt t c.orderNow c.strictUserPatterns

/-- Run an operation of the term database and the round's data. -/
@[inline] def runM (rd : Round) (x : M α) : EM (α × Round) := do
  let c ← ectx
  -- (the state taken out, so that `x` updates it in place)
  let st ← modifyGet fun e => (e.st, { e with st := default })
  let (a, s) := (x.run c).run { st, rd }
  modify fun e => { e with st := s.st }
  return (a, s.rd)

/-- Send a lemma, unless it was sent (up to rewriting: the lemmas are
rewritten). The cache starts with `true` (`TheoryInferenceManager`), so a
lemma that rewrites to `true` is not sent. -/
def emitLemma (l : Lemma) : EM Bool := do
  let e ← get
  if l.lem == Node.mkTrue || e.st.lemmaCache.contains ⟨l.lem⟩ then return false
  set { e with st := { e.st with lemmaCache := e.st.lemmaCache.insert ⟨l.lem⟩ } }
  modifyThe Out fun o => { o with lemmas := o.lemmas.push l }
  return true

/-- `Instantiate::addInstantiation`: false if the instance is entailed, recorded,
or its lemma was sent. -/
def addInstantiation (rd : Round) (q : Node) (terms : Array Node) (id : String) : EM (Bool × Round) := do
  -- (cvc5 looks for the recorded instance after the entailment check; the
  -- answer is the same, and E-matching finds most instances again each round)
  let key : Key := ⟨Node.mkNode .AND (#[q] ++ terms)⟩
  if (← get).st.insts.contains key then return (false, rd)
  let vs := quantVars q
  let subs : Subs := (vs.zip terms).foldl (fun m (v, t) => m.insert ⟨v⟩ t) {}
  -- (`inst-no-entail`)
  let (ent, rd) ← if (← ectx).instLastCallOnly then pure (false, rd)
    else runM rd (isEntailed (quantBody q) subs false true)
  if ent then return (false, rd)
  modifyInPlace fun e => { e with st := { e.st with insts := e.st.insts.insert key } }
  let body := substitute vs terms (quantBody q)
  let c ← ectx
  let lem₀ := Node.mkNode .IMPLIES #[q, body]
  -- the instance's nodes, made by the substitution, numbered (children first),
  -- then the lemma rewritten at that order
  -- (taken out of the state, so that it is updated in place)
  let fresh ← modifyGet fun e => (e.fresh, { e with fresh := {} })
  let fresh := c.order.numberFreshRewrite fresh lem₀
  modifyInPlace fun e => { e with fresh }
  let o := { c.order with fresh }
  let lem ← rewriteAt lem₀ o c.strictUserPatterns
  return (← emitLemma { id, lem, inst := some (q, terms, lem₀), order := some o }, rd)

/-- `QuantifiersEngine::reduceQuantifier`: `q` is alpha-equivalent to a formula
registered before, `q'`: the lemma `(= q' q)` (`QUANTIFIERS_REDUCE_ALPHA_EQ`),
and `q` is reduced. Once per formula (user context). -/
def reduceQuantifier (q : Node) : EM Bool := do
  if let some b := (← get).alpha.red.get? ⟨q⟩ then return b
  let c ← ectx
  let key := alphaKey c.lt (quantVars q) (quantBody q)
  let red ← match (← get).alpha.trie.get? key with
    | some q' =>
      if q' != q then
        let _ ← emitLemma { id := "QUANTIFIERS_REDUCE_ALPHA_EQ", lem := Node.eqNode q' q }
        pure true
      else pure false
    | none =>
      modifyInPlace fun e => { e with alpha := { e.alpha with trie := e.alpha.trie.insert key q } }
      pure false
  modifyInPlace fun e => { e with alpha := { e.alpha with red := e.alpha.red.insert ⟨q⟩ red } }
  return red

/-- `FirstOrderModel::markRelevant`. -/
def markRelevant (q : Node) : EM Unit :=
  modifyInPlace fun e =>
    if e.st.lastRlv == some q then e else
    { e with st := { e.st with rlvVec := (e.st.rlvVec.filter (· != q)).push q, lastRlv := some q } }

/-- The asserted formulas in the order of relevance (`reset_round`). -/
def allOrderedAsserted : EM (Array Node) := do
  let st := (← get).st
  if st.rlvVec.isEmpty then return st.asserted
  let mut rest := st.asserted
  let mut out := #[]
  for i in [0:st.rlvVec.size] do
    let q := st.rlvVec[st.rlvVec.size - 1 - i]!
    if rest.contains q then
      out := out.push q
      rest := rest.erase q
  return out ++ st.asserted.filter fun q => !out.contains q

/-- The asserted formulas, in the order of relevance, that are active and that
counterexample-guided instantiation does not own (`hasOwnership`). -/
def orderedAsserted : EM (Array Node) := do
  let en ← get
  return (← allOrderedAsserted).filter fun q =>
    !en.inactiveQuants.contains ⟨q⟩ && (en.doCbqi.get? ⟨q⟩) != some true &&
    !en.dsplit.owned.contains ⟨q⟩

end Telos.Solver.Quantifiers
