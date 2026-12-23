import Telos.Preprocess.Options
import Telos.Preprocess.Passes.TheoryPreprocess
import Telos.Solver.Theory.Event
import Telos.Solver.Theory.Arith.Linear.Basic
import Telos.Solver.Theory.Quantifiers.Mbqi
import Telos.Solver.Decision.JustificationStrategy

/-!
# The theory engine's configuration

What cvc5 decides before solving, from the logic and the options: the theories
it enables (`LogicInfo`, `SetDefaults::widenLogic`), each theory's options as
safe mode and the logic set them (`SetDefaults`), the decision heuristic, and
the theory that owns a term (`Theory::theoryOf`). `Config` holds them for the
engine (`EngineM`, `Telos/Solver/Theory/EngineState.lean`).
-/

namespace Telos.Solver

/-- The theories that cvc5 enables for a logic, after `SetDefaults::widenLogic`
(observed with `-o theory-events`: the theories whose `check` cvc5 calls),
among those of safe mode. For `ALL`, cvc5 also enables finite fields, floating
point, separation logic and bags, which telos does not model: their checks do
nothing on inputs that do not use them (an input that does is not read), and
`scripts/fuzz/solve.py` drops them from cvc5's traces. -/
def enabledTheories (logic : String) : Except String (List Theory) := do
  let l ← Preprocess.Logic.parse logic
  let l := l.widen
  -- strings enable `strings-exp`, which needs quantifiers, and UF
  let l := if l.strings then { l with quantified := true, uf := true } else l
  let on : Theory → Bool
    | .THEORY_BUILTIN | .THEORY_BOOL => true
    | .THEORY_UF => l.uf
    | .THEORY_ARITH => l.arith
    | .THEORY_BV => l.bv
    | .THEORY_ARRAYS => l.arrays
    | .THEORY_DATATYPES => l.datatypes
    | .THEORY_SETS => l.sets
    | .THEORY_STRINGS => l.strings
    | .THEORY_QUANTIFIERS => l.quantified
  return Theory.all.filter on

/-- The options of arrays that the logic decides (`SetDefaults`): whether
uninterpreted sorts belong to arrays (with arrays, in a logic that is
quantifier-free or has no UF), whether to split on indices eagerly (not with
UF and arithmetic, quantifier-free), and whether to optimize linear arrays (not
when models are produced). -/
def arraysOptionsOf (logic : String) (models : Bool) : Bool × Bool × Bool :=
  match Preprocess.Logic.parse logic with
  | .ok l =>
    let l := l.widen
    (l.arrays && (!l.quantified || !l.uf), !(!l.quantified && l.arrays && l.uf && l.arith), !models)
  | .error _ => (false, true, !models)

/-- The linear solver's options of a logic (`SetDefaults`). -/
def arithOptionsOf (logic : String) : Arith.Options :=
  match Preprocess.Logic.parse logic with
  | .ok l => let l := l.widen; Arith.Options.ofLogic l.pureArith l.quantified l.linear l.integers l.difference l.reals
  | .error _ => Arith.Options.ofLogic false true false true false

/-- The logic is pure arithmetic (after `widenLogic`). -/
def pureArithOf (logic : String) : Bool :=
  match Preprocess.Logic.parse logic with
  | .ok l => l.widen.pureArith
  | .error _ => false

/-- The logic enables only the bit-vector theory. -/
def pureBvOf (logic : String) : Bool :=
  match Preprocess.Logic.parse logic with
  | .ok l => let l := l.widen; l.bv && l.numTheories == 1
  | .error _ => false

/-- `SetDefaults::setDefaultDecisionMode`: justification for `ALL`,
quantifiers, strings, QF_LRA, the logics of bit-vectors with UF or arrays, and
QF_AUFLIA; stop-only for QF_LRA and QF_AUFLIA; internal (MiniSat's own
decisions) otherwise. QF_BV is internal: cvc5 gives it justification only
without `--bv-solver=bitblast-internal`, which safe mode sets. `--decision=MODE`
overrides it. -/
def decisionModeOf (logic : String) (user : Option String := none) : Decision.Mode :=
  match user with
  | some "internal" => .internal
  | some "justification" => .justification
  | some "stoponly" => .stopOnly
  | _ =>
    match Preprocess.Logic.parse logic with
    | .error _ => .internal
    | .ok l =>
      let all := l == Preprocess.Logic.all
      let l := l.widen
      let qfLra := !l.quantified && l.pureArith && l.linear && !l.difference && !l.integers
      let qfAuflia := !l.quantified && l.arrays && l.uf && l.arith
      let justification := all ||
        (!l.quantified && (l.arrays || l.uf) && l.bv) ||
        qfAuflia || qfLra || l.quantified || l.strings
      let stopOnly := !(all || l.strings) && (qfAuflia || qfLra)
      if !justification then .internal else if stopOnly then .stopOnly else .justification

/-- The configuration of the engine. -/
structure Config where
  /-- The enabled theories, in cvc5's order. -/
  theories : List Theory
  /-- cvc5's `theoryof-mode` is `term` (`PPOptions.termBased`). -/
  termBased : Bool := false
  /-- Uninterpreted sorts belong to arrays rather than UF
  (`Env::setUninterpretedSortOwner`, `arraysOptionsOf`). -/
  usortArrays : Bool := false
  /-- The theory of arrays' `--arrays-eager-index` and
  `--arrays-optimize-linear` (`arraysOptionsOf`). -/
  arraysEagerIndex : Bool := true
  arraysOptLinear : Bool := true
  /-- Also record the central equality engine's notifications
  (`-o theory-events-ee`). -/
  eeEvents : Bool := false
  /-- Print the triggers made (`-o trigger`). -/
  triggerEvents : Bool := false
  /-- Record the events (off when only the answer is wanted: `telos --solve`). -/
  events : Bool := true
  /-- Print each event to standard error as it happens (`--trace-events`). -/
  traceEvents : Bool := false
  /-- Leave the explanation of a conflict to `run`, which certifies it
  (`certifyV`), rather than explaining it when it happens. -/
  defer : Bool := false
  /-- Build the certificate of an `unsat` (`EqProof`), for the CPC proof. -/
  wantProof : Bool := false
  /-- Replaying a trace: the inputs, including the shared equalities asserted
  to the theories, come from it. -/
  replaying : Bool := false
  /-- Fidelity to cvc5 where it only decides the form of what is produced, not
  the reasoning: imitate cvc5's order of nodes (by id) to orient the equalities
  of shared terms and of lemma atoms, and rewrite lemma atoms as cvc5's
  preprocessing does. On for fuzzing and replay, where the events must be
  cvc5's; a fast mode may turn it off (the answers are certified either way). -/
  cvc5Order : Bool := true
  /-- A SAT solver drives the engine (`Telos/Solver/Prop/PropEngine.lean`): the atoms get
  their SAT literals from the CNF stream, which preregisters them; lemmas and
  conflicts become clauses. -/
  satMode : Bool := false
  /-- The linear solver's options that the logic decides. -/
  arith : Arith.Options := {}
  /-- The logic is pure arithmetic (`LogicInfo::isPure(THEORY_ARITH)`). -/
  pureArith : Bool := false
  pureBv : Bool := false
  /-- Override the default for `QuantConflictFind`. -/
  cbqi : Option Bool := none
  strictUserPatterns : Bool := false
  eagerArithBvConv : Bool := false
  /-- Enumerative instantiation (`--enum-inst`, `--full-saturate-quant`), by
  the sum of indices (`--enum-inst-sum`). -/
  enumInst : Bool := false
  enumInstSum : Bool := false
  quantDsplit : Preprocess.QuantDsplitMode := .conservative
  /-- An explicit `--cegqi` setting overrides the logic's default. -/
  cegqi : Option Bool := none
  /-- The string length decision strategy (`--strings-fmf`). -/
  stringsFmf : Bool := false
  /-- Finite uninterpreted-sort models and last-call instantiation. -/
  finiteModelFind : Bool := false
  /-- User quantifiers with bounded integer variables (`--fmf-bound`). -/
  fmfBound : Bool := false
  /-- The ground solver used for model-based instantiation. -/
  mbqi : Option (Quantifiers.Mbqi.Query → Quantifiers.Mbqi.Answer) := none
  /-- The SAT solver's decision mode. -/
  decision : Decision.Mode := .internal
  /-- Resources available to this pass (`none` is unlimited). -/
  resourceLimit : Option Nat := none
  /-- The declared constants, by their order of declaration (cvc5's node ids). -/
  declOrder : Std.HashMap String Nat := {}
  /-- cvc5's node ids, approximated (`NodeOrder`), for the rewriter. -/
  order : NodeOrder := {}

/-- A Boolean term skolem (`Env::isBooleanTermSkolem`): the purification
skolem of a Boolean term in a term position, which term formula removal
introduces. cvc5 treats these as theory atoms of UF. In a replayed trace
(`Telos/Frontend/Replay.lean`) the skolems are the symbols that cvc5 printed,
named `@purify_k`. -/
def isBooleanTermSkolem (t : Node) : Bool :=
  match t with
  | .skolem .PURIFY _ => t.typeHint == some .boolean
  | .var name .boolean => name.startsWith "@purify_"
  | _ => false

/-- The theory that owns a term (`Env::theoryOf`): Boolean term skolems belong
to UF. -/
def Config.theoryOf (c : Config) (t : Node) : Theory :=
  let T := Theory.ofTheoryId (Preprocess.ppTheoryOf c.termBased t c.usortArrays)
  if T == .THEORY_BOOL && isBooleanTermSkolem t then .THEORY_UF else T

/-- The theories are solved: they are among UF and datatypes, and the logic is
quantifier-free. -/
def Config.ufSolver (c : Config) : Bool :=
  c.theories.all ([.THEORY_BUILTIN, .THEORY_BOOL, .THEORY_UF, .THEORY_DATATYPES].contains ·)

/-- Theory combination is on (`LogicInfo::isSharingEnabled`): more than one
theory other than the builtin, Boolean and quantifier theories. -/
def Config.sharing (c : Config) : Bool :=
  several c.theories false
where
  /-- There are two such theories in the list, or one if `found`. -/
  several : List Theory → Bool → Bool
    | [], _ => false
    | .THEORY_BUILTIN :: ts, found | .THEORY_BOOL :: ts, found | .THEORY_QUANTIFIERS :: ts, found =>
      several ts found
    | _ :: ts, found => found || several ts true

/-- The linear arithmetic solver is on (`Telos/Solver/Theory/Arith/`): arithmetic
is enabled. -/
def Config.arithSolver (c : Config) : Bool := c.theories.contains .THEORY_ARITH

/-- The nonlinear extension is on (`Telos/Solver/Theory/Arith/Nl/`): arithmetic
is enabled in a nonlinear logic. -/
def Config.nlSolver (c : Config) : Bool := c.arithSolver && c.arith.nonlinear

/-- The theory of datatypes is enabled, and solved. -/
def Config.dtSolver (c : Config) : Bool := c.theories.contains .THEORY_DATATYPES

/-- The theory of sets is enabled, and solved (`Telos/Solver/Theory/Sets/TheorySetsPrivate.lean`). -/
def Config.setsSolver (c : Config) : Bool := c.theories.contains .THEORY_SETS

/-- The theory of arrays is enabled, and solved (`Telos/Solver/Theory/Arrays/TheoryArrays.lean`). -/
def Config.arraysSolver (c : Config) : Bool := c.theories.contains .THEORY_ARRAYS

/-- The theory of strings is enabled (`Telos/Solver/Theory/Strings/TheoryStrings.lean`, in
progress). -/
def Config.stringsSolver (c : Config) : Bool := c.theories.contains .THEORY_STRINGS

/-- The quantifiers engine is enabled, and solved (in part,
`Telos/Solver/Theory/Quantifiers/QuantifiersEngine.lean`). -/
def Config.quantSolver (c : Config) : Bool := c.theories.contains .THEORY_QUANTIFIERS

end Telos.Solver
