import Telos.Frontend.Solve
import Telos.Frontend.Simplify
import Telos.Frontend.ModelPrint
import Telos.Frontend.FullProof

/-!
# Running a script, as cvc5 does

`telos FILE` runs the commands of the script in order and prints what cvc5
prints for each:
- `check-sat`: the answer (`sat`, `unsat` or `unknown`); with `--dump-models`,
  after `sat`, the model; with `--dump-proofs`, after `unsat`, the proof;
- `get-model`, `get-value`: the model, the values of terms (with model
  generation: `--produce-models`, `--dump-models` or `(set-option
  :produce-models true)`);
- `get-proof`: the CPC proof of the last `unsat` (with proof generation:
  `--produce-proofs`, `--dump-proofs` or `(set-option :produce-proofs true)`),
  from the input assertions to `false`, through preprocessing, the CNF
  translation, the theory lemmas and conflicts, and resolution
  (`Telos/Frontend/FullProof.lean`);
- `simplify`: the rewrite of the term (with `--proof`, its CPC proof);
- `echo`, `get-info` (`:reason-unknown`, `:name`, `:version`, `:authors`).

An error is printed as `(error "…")`, as cvc5 prints one, and the script goes
on; the exit status is then `1`. The script is solved once, at its first
`check-sat` (incremental scripts are not supported: no assertion follows a
`check-sat`). Why an answer is `unknown` is printed on standard error
(`Telos/Solver/Theory/Unknown.lean`).

The answers are verified: each `sat` and `unsat` that a script prints is
correct for its assertions (`Telos.Frontend.runScript_sat`, `runScript_unsat`).
So are the models and values that go with a `sat`, up to how they are written
(`runScript_model`). The rest of the output is not part of the theorems
(`TRUSTED.md`), as the proof, which Ethos checks.
-/

namespace Telos.Frontend

/-- The options of `telos FILE`. -/
structure RunOptions where
  pp : Preprocess.UserOptions := {}
  viaSat : Bool := false
  produceModels : Bool := false
  produceProofs : Bool := false
  dumpModels : Bool := false
  dumpProofs : Bool := false
  /-- `--proof`: the CPC proof of each `simplify`. -/
  simplifyProofs : Bool := false
  /-- `--proof-conclusions`: full proofs state the clauses' conclusions (for
  debugging: the checker then reports the first that differs). -/
  proofConclusions : Bool := false

/-- What telos prints for a command. The answers, models and values are told apart
from the rest, for the theorems about them (`runScript_unsat`, `runScript_sat`,
`runScript_model`). -/
inductive Response where
  /-- The answer of a `check-sat`. -/
  | answer (a : Solver.Answer)
  /-- The model `M`, and how it is printed. -/
  | model (M : Solver.Model) (text : String)
  /-- The values of terms, and how they are printed. -/
  | values (vs : List PrintedValue) (text : String)
  /-- A CPC proof. -/
  | proof (text : String)
  | error (e : String)
  /-- Anything else: a term, an `echo`. -/
  | text (s : String)
  deriving Inhabited

/-- The response as printed. -/
def Response.toString : Response → String
  | .answer a => a.name
  | .model _ s | .values _ s | .proof s | .text s => s
  | .error e => s!"(error \"{e.replace "\"" "\"\""}\")"

/-- What running a script printed: on standard output, on standard error, and
whether there was an error. -/
structure RunOutput where
  out : Array Response := #[]
  err : Array String := #[]
  failed : Bool := false
  /-- What the last answer came from, for `telos` to exit without freeing it. -/
  last : Option (PreparedAssertions × Solver.Result) := none

namespace RunOutput

def answer (o : RunOutput) (a : Solver.Answer) : RunOutput := { o with out := o.out.push (.answer a) }
/-- Print the model of `C`. -/
def model (o : RunOutput) (sc : Script) (C : PrintCtx) : RunOutput :=
  { o with out := o.out.push (.model C.M (printModel sc C)) }
/-- Print the values of terms in the model of `C`, or an error. -/
def values (o : RunOutput) (C : PrintCtx) (ts : List Query) : RunOutput :=
  match queryValues C ts with
  | .ok vs => { o with out := o.out.push (.values vs (printValues C vs)) }
  | .error e => { o with out := o.out.push (.error e), failed := true }
def proof (o : RunOutput) (s : String) : RunOutput := { o with out := o.out.push (.proof s) }
def text (o : RunOutput) (s : String) : RunOutput := { o with out := o.out.push (.text s) }
def error (o : RunOutput) (e : String) : RunOutput := { o with out := o.out.push (.error e), failed := true }
def note (o : RunOutput) (s : String) : RunOutput := { o with err := o.err.push s }

/-- Print a result, or an error. -/
def result (o : RunOutput) (print : RunOutput → String → RunOutput) : Except String String → RunOutput
  | .ok s => print o s
  | .error e => o.error e

end RunOutput

/-- The SMT-LIB value of `:reason-unknown`. -/
def reasonUnknown (r : Solver.Result) : String :=
  match r.why with
  | some (.intentional ..) | some (.notPorted _) | some (.unsupported _) => "incomplete"
  | some .resourceOut => "resourceout"
  | _ => "other"

/-- The state of a run: what it printed, the result `solve ()` of solving the
script, if it was needed yet, the result of the last `check-sat`, and its model for
printing (the declared symbols are prepared once, when first needed). (The result is
not a `Thunk`: that would mark all of it as shared between threads.) -/
structure RunState (solve : Unit → Except String (PreparedAssertions × Solver.Result)) where
  res : RunOutput := {}
  solved : Option { r // r = solve () } := none
  last : Option (PreparedAssertions × Solver.Result) := none
  view : Option (Thunk PrintCtx) := none

/-- Run a command. `solve` solves the script: once, at the first `check-sat`. -/
def runCommand (sc : Script) (o : RunOptions) (solve : Unit → Except String (PreparedAssertions × Solver.Result))
    (st : RunState solve) (c : Command) : RunState solve :=
  let res := st.res
  let getProof (pre : PreparedAssertions) (r : Solver.Result) : Except String String :=
    (fullProof sc o.pp pre.assertions r o.proofConclusions pre.proof).mapError (s!"no proof: {·}")
  match c with
  | .checkSat =>
    let solved := match st.solved with
      | some r => r
      | none => ⟨solve (), rfl⟩
    match solved.1 with
    | .error e => { res := res.error e, solved }
    | .ok (pre, r) =>
      let view := if o.produceModels && r.answer == .sat then
          r.model.map fun m => Thunk.mk fun _ => PrintCtx.of sc m
        else none
      let res := res.answer r.answer
      let res := match unknownReason r with
        | some w => res.note s!"telos: {w}"
        | none => res
      let res := if o.dumpModels && r.answer == .sat then
          match view with
          | some ctx => res.model sc ctx.get
          | none => res.error "no model"
        else res
      let res := if o.dumpProofs && r.answer == .unsat then res.result .proof (getProof pre r) else res
      { res, solved, last := some (pre, r), view }
  | .getModel =>
    if !o.produceModels then
      { st with res := res.error "cannot get model unless model generation is enabled (try --produce-models)" }
    else match st.view with
      | some ctx => { st with res := res.model sc ctx.get }
      | none => { st with res := res.error "cannot get model unless after a SAT response" }
  | .getValue ts =>
    if !o.produceModels then
      { st with res := res.error "cannot get value unless model generation is enabled (try --produce-models)" }
    else match st.view with
      | some ctx => { st with res := res.values ctx.get ts }
      | none => { st with res := res.error "cannot get value unless after a SAT response" }
  | .getProof =>
    if !o.produceProofs then
      { st with res := res.error "cannot get proof unless proofs are enabled (try --produce-proofs)" }
    else match st.last with
      | some (pre, r) =>
        if r.answer == .unsat then { st with res := res.result .proof (getProof pre r) }
        else { st with res := res.error "cannot get proof unless immediately preceded by UNSAT response" }
      | none => { st with res := res.error "cannot get proof unless immediately preceded by UNSAT response" }
  | .simplify q =>
    let r := simplify sc q o.simplifyProofs o.pp.strictUserPatterns
    let res := res.result .text (r.output.mapError (s!"{·}: {q.source}"))
    match r.proof with
    | some (.ok text) => { st with res := res.proof text.trimAsciiEnd.toString }
    | some (.error e) =>
      { st with res := { res.note s!"telos: no proof for {q.source}: {e}" with failed := true } }
    | none => { st with res }
  | .echo s => { st with res := res.text s }
  | .getInfo key =>
    let info : Except String String := match key with
      | ":reason-unknown" =>
        match st.last with
        | some (_, r) =>
          if r.answer == .unknown then .ok s!"(:reason-unknown {reasonUnknown r})"
          else .error "Can't get-info :reason-unknown when the last result wasn't unknown!"
        | none => .error "Can't get-info :reason-unknown when the last result wasn't unknown!"
      | ":name" => .ok "(:name \"telos\")"
      | ":authors" => .ok "(:authors \"the telos authors\")"
      | ":version" => .ok "(:version \"0.1\")"
      | k => .error s!"unsupported get-info key {k}"
    { st with res := res.result .text info }
  | .checkSatAssuming src | .unsupported src => { st with res := res.error s!"unsupported command: {src}" }

/-- **Run a script**, as cvc5 runs one. -/
def runScript (sc : Script) (o : RunOptions) : RunOutput :=
  let o := { o with
    produceModels := o.produceModels || o.dumpModels || sc.produceModels
    produceProofs := o.produceProofs || o.dumpProofs || sc.produceProofs }
  let solve := fun _ =>
    solveScriptPrepared sc o.pp (wantProof := o.produceProofs) (viaSat := o.viaSat) (events := false)
  let st := sc.commands.foldl (runCommand sc o solve) {}
  { st.res with last := st.last }

end Telos.Frontend
