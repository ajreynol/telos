import Telos.Core.Node.Walk
import Telos.Solver.Theory.Model
import Telos.Frontend.PostAsserts
import Telos.Rewriter.EvalForm
import Telos.Frontend.ChoiceModel
import Telos.Solver.Theory.TheoryEngine
import Telos.Solver.Prop.PropEngine
import Telos.Solver.Theory.Uf.EqProofCpc

/-!
# `--theory-events`: solving conjunctions of literals

Preprocesses a benchmark as `--post-asserts` does, then gives the result to
the theory engine (`Telos/Solver/Theory/TheoryEngine.lean`) if it is a conjunction of
literals, and prints the engine's events as cvc5 prints them with
`-o theory-events` (`cvc5-theory-events.patch`), then the answer.

The literals are those of the preprocessed assertions, split at a top-level
`and`, as cvc5's CNF stream asserts the children of a top-level `and` as units.
The engine works on the skolems themselves; they are printed as
`--post-asserts` names them (`@purify_1`, …).

An `unsat` answer means that the input assertions are unsatisfiable
(`verification/TelosProofs/Solver/Solve.lean`): the engine's certificate
refutes the literals, which hold in every model of the preprocessed
assertions, which are equivalent to the input ones.

Anything else (a disjunction, an `ite`, a Boolean equality) has SAT structure,
which telos does not handle yet: the input is reported as unsupported.

With `preprocess := false` (`--no-preprocess`), the assertions are given to the
engine as they are: for testing the engine on inputs that are already
preprocessed, such as cvc5's `-o post-asserts` output, whose equalities cvc5
orients by node id. The engine assumes nothing about its input for soundness
(`docs/theory-engine-plan.md`, "Preprocessed inputs").
-/

namespace Telos.Frontend

open Solver

/-- Whether `n` is a Boolean connective that cvc5's CNF stream translates into
clauses, rather than an atom. -/
def isConnective : Node → Bool
  | .app (.kind k) cs =>
    match k with
    | .NOT | .AND | .OR | .IMPLIES | .XOR | .ITE => true
    | .EQUAL => cs[0]?.bind Node.typeHint == some .boolean
    | _ => false
  | _ => false

/-- A literal: an atom, or the negation of one. -/
def isLiteral (n : Node) : Bool :=
  match n with
  | .app (.kind .NOT) #[a] => !isConnective a
  | _ => !isConnective n

/-- The literals of a preprocessed assertion: `true` has none, a conjunction of
literals its conjuncts, a literal itself; `none` otherwise. (The rewriter
flattens nested conjunctions.) -/
def conjLiterals (n : Node) : Option (List Node) :=
  if n == Node.mkTrue then some []
  else match n with
    | .app (.kind .AND) cs =>
      if 2 ≤ cs.size && cs.all isLiteral then some cs.toList else none
    | _ => if isLiteral n then some [n] else none

/-- The engine's assertions from the pipeline's conjunction, omitting its
definitions slot. -/
def engineAssertionsOf (n : Node) : List Node :=
  match n with
  | .app (.kind .AND) cs => if 2 ≤ cs.size then cs.toList.dropLast else [.app (.kind .AND) cs]
  | n => [n]

/-- The assertions given to the engine, with preprocessing applied when requested. -/
def engineAssertions (as : List Node) (opts : Preprocess.PPOptions) (preprocess : Bool)
    (o : NodeOrder := {}) : List Node :=
  if as.isEmpty || !preprocess then as else
    engineAssertionsOf (Preprocess.preprocessCert as opts o).1

private def engineDefsOf {input : Node} (p : Preprocess.Pipeline input) : List (Node × Node) :=
  (Preprocess.Pipeline.defs p).filterMap fun
    | .app (.kind .EQUAL) #[x@(.var ..), t] => some (x, t)
    | _ => none

/-- The input assertions and the certified rewrite used to preprocess them. -/
structure PreprocessingProof where
  input : List Node
  rewrite : Rw (Preprocess.inputNode input)

/-- The outputs of preprocessing used by the engine, model validation and proof export. -/
structure PreparedAssertions where
  assertions : List Node
  order : NodeOrder
  definitions : List (Node × Node) := []
  conjunction : Option Node := none
  proof : Option PreprocessingProof := none

/-- Run preprocessing once. Keep its conjunction for model checking and its
rewrite certificate when proof output is enabled. -/
def prepareAssertions (as : List Node) (opts : Preprocess.PPOptions) (preprocess : Bool)
    (o : NodeOrder := {}) (keepProof : Bool := false) : PreparedAssertions :=
  if as.isEmpty || !preprocess then { assertions := as, order := o } else
    let (p, po) := Preprocess.preprocessCertWithOrder as opts o
    { assertions := engineAssertionsOf p.1, order := (po.update p).order, definitions := engineDefsOf p,
      conjunction := some p.1, proof := if keepProof then some ⟨as, p⟩ else none }

theorem prepareAssertions_assertions (as : List Node) (opts : Preprocess.PPOptions) (pp : Bool) (o : NodeOrder)
    (keepProof : Bool := false) :
    (prepareAssertions as opts pp o keepProof).assertions = engineAssertions as opts pp o := by
  unfold prepareAssertions engineAssertions
  split <;> rfl

/-- The assertions given to the engine (`engineAssertions`), and the order of
the engine: the nodes that preprocessing created come after the input's, in
the order the pipeline's certificate creates them (`PassOrder`). One run of
the preprocessor gives both. -/
def preprocessed (as : List Node) (opts : Preprocess.PPOptions) (preprocess : Bool)
    (o : NodeOrder := {}) : List Node × NodeOrder :=
  let pre := prepareAssertions as opts preprocess o
  (pre.assertions, pre.order)

theorem preprocessed_fst (as : List Node) (opts : Preprocess.PPOptions) (pp : Bool) (o : NodeOrder) :
    (preprocessed as opts pp o).1 = engineAssertions as opts pp o :=
  prepareAssertions_assertions as opts pp o

/-- The definitions of the variables that preprocessing solved (`x := t`), from
the pipeline's definitions slot. -/
def engineDefs (as : List Node) (opts : Preprocess.PPOptions) (preprocess : Bool)
    (o : NodeOrder := {}) : List (Node × Node) :=
  if as.isEmpty || !preprocess then [] else
    engineDefsOf (Preprocess.preprocessCert as opts o)

/-- The literals of the assertions, or the first that is not a conjunction of
literals. -/
def literalsOf (out : List Node) : Except Node (List Node) :=
  out.foldlM (fun acc a => match conjLiterals a with
    | some ls => .ok (acc ++ ls)
    | none => .error a) []

/-- A `distinct` atom: UF's `distinct` extension handles it, with the SAT
solver (`useSat`), which its lemmas need. -/
def isDistinct (l : Node) : Bool :=
  match (atomOf l).1 with
  | .app (.kind .DISTINCT) _ => true
  | _ => false

/-- The literals of the assertions `out` given to the engine, or why they are
not supported; `named` prints a node with its skolems named. (A `distinct`
among them goes to the SAT solver, `useSat`.) -/
def engineLiterals (named : Node → String) (out : List Node) : Except String (List Node) :=
  match literalsOf out with
  | .ok ls => .ok ls
  | .error a => .error s!"unsupported: the preprocessed assertion {named a} is not a conjunction of literals"

theorem engineLiterals_ok {named : Node → String} {out lits : List Node}
    (h : engineLiterals named out = .ok lits) : literalsOf out = .ok lits := by
  unfold engineLiterals at h
  split at h
  · rename_i ls hl
    simp only [Except.ok.injEq] at h; subst h; exact hl
  · simp at h

/-- The assertions go to the SAT solver (`Solver.runSat`): they are not a
conjunction of literals, or one is a `distinct`, `viaSat` asks for it, or
arithmetic, bit-vectors, sets, strings or an enabled quantifier strategy needs
it. -/
def useSat (cfg : Solver.Config) (out : List Node) (viaSat : Bool) : Bool :=
  viaSat || cfg.arithSolver || cfg.theories.contains .THEORY_BV || cfg.setsSolver || cfg.stringsSolver ||
    (cfg.quantSolver && (cfg.cegqi == some true || cfg.mbqi.isSome || cfg.fmfBound)) || cfg.finiteModelFind ||
    (match literalsOf out with
     | .ok ls => ls.any isDistinct
     | .error _ => true)

/-- cvc5's node ids, approximated, for the rewriter (`inputOrder`) when
imitating cvc5's order; else the structural order. -/
def orderFor (cvc5Order : Bool) (sc : Script) (as : List Node) : NodeOrder :=
  if cvc5Order then Profile.time "order" (fun _ => "input") fun _ => inputOrder sc as else {}

/-- Why the model does not satisfy the assertions: the first that is not true,
and its value. -/
def modelRejection (N : DtNames) (M : Solver.Model) (as : List Node) : Solver.Unknown :=
  -- Do not repeat witness search while reporting a failed model check.
  let blocked (a : Node) : Bool := (Proof.hasBound a).run' {}
  let eval (a : Node) := if blocked a then none else M.eval a
  -- (one with a quantifier only if the others are true)
  let fails (cs : List Node) : Option Node :=
    (cs.find? fun c => !blocked c && eval c != some (.bool true)).orElse fun _ => cs.find? blocked
  -- (into conjunctions: the first conjunct that is not true)
  let rec culprit (fuel : Nat) (a : Node) : Node :=
    match fuel, a with
    | fuel + 1, .app (.kind .AND) cs =>
      match fails cs.toList with
      | some c => culprit fuel c
      | none => a
    | _, _ => a
  let why := match fails as with
    | some a =>
      let a := culprit 1000 a
      let cv := eval a
      let v := match cv with
        | some (.bool false) => "false"
        | some _ => "a non-Boolean value"
        | none => "not evaluated"
      let isFalse := match cv with
        | some (.bool false) => true
        | _ => false
      -- the values of its constants
      let rec showV (v : Solver.MVal) : String := match v with
        | .bool b => toString b
        | .int k => toString k
        | .rat q => toString q
        | .bv w v _ => (Node.const (.bitVector w v)).toSmtLib
        | .uval s i => s!"@u{s}_{i}"
        | .fn fid .. => s!"@table{fid}"
        | .dtc D i =>
          let s := match D.val with | .datatype s _ => s | _ => "@Tuple"
          (N.cons (DtNames.baseName s) i).getD s!"{s}.c{i}"
        | .app f a => s!"({showV f} {showV a})"
        | .aconst _ d => s!"(const {showV d})"
        | .astore a i e => s!"(store {showV a} {showV i} {showV e})"
        | _ => "…"
      let vars := (a.vars.take 12).filterMap fun (x : Node) => match x with
        | .var name T => (M.const name T).map fun v => s!"{name}={showV v}"
        | _ => none
      -- (if not evaluated: its innermost subterm not evaluated, below no binder)
      let rec inner (fuel : Nat) (t : Node) : Node :=
        match fuel, t with
        | fuel + 1, .app op cs =>
          if op.getKind.isQuantifier then t else
          match cs.find? fun c => eval c == none with
          | some c => inner fuel c
          | none => t
        | _, _ => t
      let sub := if cv == none then
          let t := inner 1000 a
          if t == a then "" else s!" [at {(t.toSmtLibLet N).take 160}]"
        else ""
      (isFalse, s!": {(a.toSmtLibLet N).take 300} is {v}{sub} (with {", ".intercalate vars})")
    | none => if M.tablesOk && M.constsOk then (true, "")
      else (false, ": its tables or constants are ill-typed")
  let d := s!"the model does not satisfy the input{why.2}"
  if why.1 then .modelFalse d else .modelNotEvaluated d

/-- A term of the formulas that the engine does not reason about: it treats
it as an uninterpreted term, so a `sat` answer rests on the model check alone,
and a model it cannot evaluate is a gap of the solver, not a failure of its
certificate. This includes equality of regular expressions, tuple updates,
and conversions between integers and bit-vectors. -/
partial def unhandledTerm? (fs : List Node) : Option Node := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut work := fs.toArray
  while !work.isEmpty do
    let t := work.back!
    work := work.pop
    if seen.contains ⟨t⟩ then continue
    seen := seen.insert ⟨t⟩
    match t with
    | .app op cs =>
      let k := op.getKind
      if k == .TUPLE_UPDATE then return some t
      if k == .BITVECTOR_UBV_TO_INT || k == .BITVECTOR_SBV_TO_INT || k == .INT_TO_BITVECTOR then
        return some t
      if k == .EQUAL && (cs[0]?.bind Node.typeHint) == some .regExp then return some t
      work := work ++ cs
    | _ => pure ()
  return none

/-- Why a model that does not satisfy the input was found: a part of cvc5 that
a theory does not port, on which the `sat` rested (`restsOnModel`), a term the
engine does not reason about, or else a failure of the certificate. -/
def rejectionWhy (N : DtNames) (r : Solver.Result) (M : Solver.Model) (as out : List Node) : Solver.Unknown :=
  -- a string longer than the model builder writes down (`classValues`)
  let tooLong := r.arithModel.find? fun (n, q) => n.getKind == .STRING_LENGTH && q > 1000000
  match r.restsOnModel, unhandledTerm? (as ++ out), tooLong with
  | some w, _, _ => w
  | none, some t, _ => .notPorted s!"the engine treats {(t.toSmtLibLet N).take 120} as uninterpreted (not ported)"
  | none, none, some (n, q) =>
    .modelNotEvaluated s!"{(n.toSmtLibLet N).take 80} is {q}: a string too long to write down"
  | none, none, none => modelRejection N M as

/-- A `sat` whose model was rejected, for the reason `w`: `unknown`. -/
def rejectModel (r : Solver.Result) (w : Solver.Unknown) : Solver.Result :=
  { r with answer := .unknown, why := some w }

@[simp] theorem rejectModel_answer (r : Solver.Result) (w : Solver.Unknown) : (rejectModel r w).answer = .unknown := rfl

/-- The model is accepted for the assertions: it satisfies them, or (if it does
not evaluate them: quantifiers that the rewriter removes, operators that
preprocessing eliminates) what preprocessing makes of them, which is equivalent
to them (`preprocess_correct`). -/
def accepts (M : Solver.Model) (as : List Node) (opts : Preprocess.PPOptions) (preprocess : Bool)
    (o : NodeOrder) : Bool :=
  M.satisfies as || (preprocess && M.satisfies [(Preprocess.preprocessCert as opts o).1])

/-- The input as one assertion of the operators that the model evaluates
(`evalForm`). Preprocessing also removes the others, but it names terms by
skolems, whose values are those of the terms as they were in the input. -/
def evalAssertions (as : List Node) : List Node := [(evalForm (Preprocess.inputNode as)).1]

/-- The model satisfies the input's form for evaluation, which is equivalent to it. -/
def acceptsEvalForm (M : Solver.Model) (as : List Node) : Bool :=
  let as' := evalAssertions as
  M.satisfies as' || Solver.satisfiesMbqi M as'

/-- The model, if it is accepted for the input: it satisfies the input, or what
preprocessing or `evalForm` makes of it. A finite model that does not need its
finite sorts is read with infinite ones: only `satisfiesFinite` checks the
finite interpretation (`Model.finite`). -/
def acceptModel? (M : Solver.Model) (as : List Node) (pre : PreparedAssertions) : Option Solver.Model :=
  let I := { M with finite := false }
  if I.satisfies as then some I
  else if M.finite && M.satisfiesFinite as then some M
  else if (!M.finite && pre.conjunction.any fun p => I.satisfies [p]) || Solver.satisfiesMbqi I as ||
      acceptsEvalForm I as then some I
  else none

/-- The candidate model of an answer, with values for all that the script can ask
for: the declared symbols and the functions behind the terms of `get-value`
(division by zero, selectors on other constructors). So the model that is
checked is the one that is printed. -/
def answerModel (sc : Script) (r : Solver.Result) (as : List Node) (pre : PreparedAssertions)
    (finiteModelFind : Bool) : Solver.Model :=
  let syms := freeConsts as
  let M := if finiteModelFind then
      buildFiniteModel r.ee (classValues r.ee #[] true r.bvModel (some (relevantTerms r.asserted))) syms pre.definitions as r.asserted r.bvModel
    else
      buildModel r.ee (relevantTerms r.asserted) syms pre.definitions as r.arithModel r.asserted r.bvModel
  M.withDefaults sc.declared (auxiliaryFunctions sc.valueTerms)

/-- cvc5's `SmtDriver::verifyUnknownModel`: an `unknown` is `sat` if the
candidate model satisfies the input. Not attempted if the resources ran out, as in
cvc5, nor for an answer whose certificate failed. -/
def verifyUnknownModel (sc : Script) (r : Solver.Result) (as : List Node) (pre : PreparedAssertions)
    (finiteModelFind : Bool) : Solver.Result :=
  if r.answer != .unknown || r.why.any (fun w => w.isResourceOut || w.isCertFailure) then r else
  match acceptModel? (answerModel sc r as pre finiteModelFind) as pre with
  | some M => { r with answer := .sat, why := none, model := some M }
  | none => r

theorem verifyUnknownModel_unsat {sc : Script} {r : Solver.Result} {as : List Node} {pre : PreparedAssertions}
    {fmf : Bool} (h : (verifyUnknownModel sc r as pre fmf).answer = .unsat) : r.answer = .unsat := by
  unfold verifyUnknownModel at h
  split at h
  · exact h
  · split at h
    · cases h
    · exact h

/-- The rounds of the search for another model (`modelWithChoices`). -/
def choiceResourceLimit : Nat := 1000

/-- A model of the assertions that determines the choices of `set.choose`
(`choiceConstraints`), if the search finds one within its limit. It is a
candidate: the caller checks it on the input. -/
def modelWithChoices (sc : Script) (as : List Node) (opts : Preprocess.PPOptions) (preprocess : Bool) (order : NodeOrder)
    (cfg : Solver.Config) (finiteModelFind : Bool) : Option Solver.Model :=
  match choiceConstraints as with
  | [] => none
  | cs =>
    let as' := as ++ cs
    let pre := prepareAssertions as' opts preprocess order
    let limit := (cfg.resourceLimit.getD choiceResourceLimit).min choiceResourceLimit
    let r := Solver.runSat { cfg with
      order := pre.order, arith := { cfg.arith with order := pre.order }, resourceLimit := some limit,
      wantProof := false, events := false, eeEvents := false, traceEvents := false, triggerEvents := false } pre.assertions
    if r.answer == .sat then some (answerModel sc r as' pre finiteModelFind) else none

/-- Solve the assertions of `sc` and project the preprocessing outputs and the
engine's result. A conjunction of literals goes to the engine alone
(`Solver.run`), and to the SAT solver too if a theory sends a lemma; anything
else to the SAT solver and the engine (`Solver.runSat`), as do conjunctions
with `viaSat`. With `models`, arrays reason as cvc5's do with `produce-models`.
`used` is what an earlier attempt used of the resource limit. -/
def solveScriptOnce (sc : Script) (u : Preprocess.UserOptions) (eeEvents preprocess wantProof cvc5Order
      viaSat triggerEvents events models : Bool) (used : Nat := 0) :
    Except String (PreparedAssertions × Solver.Result) := do
  let theories ← enabledTheories (sc.logic.getD "ALL")
  let (usortArrays, arraysEagerIndex, arraysOptLinear) :=
    Solver.arraysOptionsOf (sc.logic.getD "ALL") models
  let (opts, as) ← ppInput sc u
  let order := orderFor cvc5Order sc as
  let pre := prepareAssertions as opts preprocess order wantProof
  let out := pre.assertions
  -- the order of the engine, with the nodes that preprocessing created
  let engOrder := pre.order
  let symbols := Thunk.mk fun _ => skolemSymbols sc.dtNames out
  let named (n : Node) : String := (substSkolems symbols.get n).toSmtLibLet sc.dtNames
  let cfg : Solver.Config := { theories, termBased := opts.termBased, eeEvents, triggerEvents, events, wantProof, cvc5Order,
                                usortArrays := usortArrays && !u.finiteModelFind,
                                arraysEagerIndex, arraysOptLinear,
                                traceEvents := u.traceEvents,
                                arith := { Solver.arithOptionsOf (sc.logic.getD "ALL") with order := engOrder },
                                order := engOrder,
                                pureArith := Solver.pureArithOf (sc.logic.getD "ALL"),
                                pureBv := Solver.pureBvOf (sc.logic.getD "ALL"),
                                enumInst := u.enumInst, enumInstSum := u.enumInstSum,
                                quantDsplit := u.quantDsplit,
                                cbqi := u.cbqi, strictUserPatterns := u.strictUserPatterns,
                                eagerArithBvConv := u.eagerArithBvConv,
                                cegqi := u.cegqi, stringsFmf := u.stringsFmf,
                                finiteModelFind := u.finiteModelFind,
                                fmfBound := u.fmfBound,
                                mbqi := Option.guard (fun _ => u.mbqi) checkMbqiQuery,
                                decision := Solver.decisionModeOf (sc.logic.getD "ALL") (u.decision <|> sc.decision),
                                resourceLimit := u.resourceLimit.map (· - used),
                                declOrder := (sc.symbols.flatMap (·.names)).zipIdx.foldl
                                  (fun m (x, i) => m.insert x i) {} }
  let r ← if useSat cfg out viaSat then pure (Solver.runSat cfg out) else do
    let lits ← engineLiterals named out
    let r := Solver.run cfg lits
    -- the engine alone stops at a lemma (`unknown`, with nothing uncertified):
    -- the SAT solver is then needed
    pure (if r.answer == .unknown && !(r.why.any fun w => w.isCertFailure || w.isResourceOut) then
      Solver.runSat { cfg with resourceLimit := cfg.resourceLimit.map (· - r.resourcesUsed) } out else r)
  -- a `sat` stands only if its model satisfies the input assertions
  let fmf := u.finiteModelFind
  let r := if r.answer != .sat then (if u.modelVerify then verifyUnknownModel sc r as pre fmf else r) else
    let M := answerModel sc r as pre fmf
    match (acceptModel? M as pre).orElse fun _ =>
        (modelWithChoices sc as opts preprocess order cfg fmf).bind (acceptModel? · as pre) with
    | some M' => { r with model := some M' }
    | none => rejectModel r (rejectionWhy sc.dtNames r M as out)
  return (pre, r)

/-- Whether arrays may reason otherwise when models are produced. -/
def hasArrays (as : List Node) : Bool :=
  as.any fun a => a.anySubterm fun t => t.getKind == .STORE || t.getKind == .SELECT

/-- `solveScriptOnce`, with cvc5's reasoning about arrays for `models`, or, if it
is not given, without `produce-models` first: that is much faster on some inputs
(it leaves out lemmas that only a model needs), and the model is checked anyway.
If it is rejected, once more with it. -/
def solveScriptPrepared (sc : Script) (u : Preprocess.UserOptions := {}) (eeEvents : Bool := false)
    (preprocess : Bool := true) (wantProof : Bool := false) (cvc5Order : Bool := true)
    (viaSat : Bool := false) (triggerEvents : Bool := false) (events : Bool := true)
    (models : Option Bool := none) : Except String (PreparedAssertions × Solver.Result) := do
  let once (models : Bool) (used : Nat) :=
    solveScriptOnce sc u eeEvents preprocess wantProof cvc5Order viaSat triggerEvents events models used
  let first ← once (models.getD false) 0
  if models.isNone && first.2.why.any (·.isCertFailure) && hasArrays first.1.assertions then
    once true first.2.resourcesUsed
  else return first

/-- Solve a script and return the assertions given to the engine with its result. -/
def solveScript (sc : Script) (u : Preprocess.UserOptions := {}) (eeEvents : Bool := false)
    (preprocess : Bool := true) (wantProof : Bool := false) (cvc5Order : Bool := true)
    (viaSat : Bool := false) (triggerEvents : Bool := false) (events : Bool := true)
    (models : Option Bool := none) : Except String (List Node × Solver.Result) := do
  let (pre, r) ← solveScriptPrepared sc u eeEvents preprocess wantProof cvc5Order viaSat triggerEvents events models
  return (pre.assertions, r)

/-- Why the answer is `unknown`, with its code (`[code] detail`): it was not
certified, or the solver did not decide it. -/
def unknownReason (r : Solver.Result) : Option String :=
  if r.answer != .unknown then none else
  match r.why with
  | some w => some s!"unknown {w.message}"
  | none => some "unknown [internal] no reason recorded"

/-- Solve the script and give only its answer (no events are recorded), and
why an answer was not certified, if it was not. -/
def solveAnswer (sc : Script) (u : Preprocess.UserOptions := {}) (viaSat : Bool := false) :
    Except String (Solver.Answer × Option String) := do
  sc.checkQueries
  let (_, r) ← solveScript sc u (viaSat := viaSat) (events := false)
  return (r.answer, unknownReason r)

/-- **The solver**: the answer of `telos --solve` on the script `sc`, with the
user's options `u` (and `viaSat`: the SAT solver even for a conjunction of
literals). The answer of `solveAnswer`, which also says why it is `unknown`. -/
def solve (sc : Script) (u : Preprocess.UserOptions := {}) (viaSat : Bool := false) :
    Except String Solver.Answer :=
  (solveAnswer sc u viaSat).map (·.1)

/-- Preprocess `sc`, solve the result if it is a conjunction of literals, and
print the events and the answer; also why an `unsat` of the engine was not
certified, if it was not (the answer is then `unknown`), and with `withProof`
the CPC refutation of the literals of a certified `unsat`
(`Telos/Solver/Theory/Uf/EqProofCpc.lean`), whose skolems are their CPC terms. Skolems
are printed as `--post-asserts` names them in the events. -/
def theoryEvents (sc : Script) (u : Preprocess.UserOptions := {}) (eeEvents : Bool := false)
    (preprocess : Bool := true) (withProof : Bool := false) (cvc5Order : Bool := true)
    (viaSat : Bool := false) (triggerEvents : Bool := false) :
    Except String (String × Option String × Option (Except String String)) := do
  sc.checkQueries
  -- (models as cvc5 makes them only with `produce-models`, which changes how
  -- arrays reason, `arraysOptionsOf`: telos makes one for every `sat`)
  let (out, r) ← solveScript sc u eeEvents preprocess withProof cvc5Order viaSat triggerEvents (models := some sc.produceModels)
  -- the skolems of the input, then those that lemmas introduced
  let σ := skolemSymbols sc.dtNames (out ++ r.events.toList.flatMap Event.nodes)
  let lines := (r.events.toList.map fun e => (e.map (substSkolems σ)).print sc.dtNames).filter (· != "")
  let proof := if !withProof then none else
    match r.cert with
    | some (A, p) => some (renderRefutation sc.names sc.decls A p)
    | none => none
  let note := match r.why with
    | some w => if r.answer == .unknown && w.code != "needs-sat" then some s!"unknown {w.message}" else none
    | none => if r.byCertificate then some "unsat by certificate (the verified explanation did not apply)" else none
  return ("\n".intercalate (lines ++ [r.answer.name]) ++ "\n", note, proof)

end Telos.Frontend
