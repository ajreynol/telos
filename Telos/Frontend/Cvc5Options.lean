import Telos.Frontend.Cvc5OptionsGen
import Telos.Preprocess.Options

/-!
# cvc5's options on telos's command line

telos reads the options cvc5 accepts in safe mode (`--safe-mode=safe`), on the
command line and in `set-option`, with cvc5's syntax (`--key=value`,
`--key value`, `--no-key`, aliases, short options), and allows one regular
option as safe mode does (`SolverEngine::setOption`). The options are cvc5's
(`Cvc5OptionsGen.lean`, generated from cvc5's option definitions).

No option is silently ignored. telos

- implements it (`apply`);
- won't support it (`wontSupport`, with the reason): any use is an error; or
- may support it some day: all the others. Setting cvc5's default is accepted,
  as that is what telos does, and any other value is an error.

`docs/cvc5-options.txt` lists them (`Help.lean`).
-/

namespace Telos.Frontend.Cvc5Opt

/-- An option as set: its key and its value (`true`/`false` for a Boolean, a
mode's name, a number, a string). -/
structure Setting where
  key : String
  value : String
  deriving Inhabited, Repr, BEq

def find? (name : String) : Option Spec :=
  table.find? fun s => s.key == name || s.aliases.contains name

def findShort? (c : Char) : Option Spec := table.find? (·.short == some c)

/-- The error for a name that safe mode refuses. -/
def checkRefused (name : String) : Except String Unit :=
  if refused.contains name then .error s!"cvc5 does not allow the option {name} in safe mode" else .ok ()

/-- The value `v` of the option `s`, checked as cvc5 checks it. -/
def normalize (s : Spec) (v : String) : Except String String :=
  match s.type with
  | .bool =>
    if v == "true" || v == "1" || v == "yes" then .ok "true"
    else if v == "false" || v == "0" || v == "no" then .ok "false"
    else .error s!"Argument '{v}' for bool option {s.key} is not a bool constant"
  | .int lo hi =>
    match v.toInt? with
    | none => .error s!"Argument '{v}' for option {s.key} is not an integer"
    | some n =>
      if lo.any (n < ·) || hi.any (n > ·) then
        .error s!"Argument '{v}' for option {s.key} is out of range"
      else .ok (toString n)
  | .real | .string => .ok v
  | .mode vs =>
    if vs.contains v then .ok v else .error s!"unknown option for --{s.key}: `{v}'.  The values are {", ".intercalate vs}."

/-- The output tags of `-o` that telos's own command line handles. -/
def telosOutputTags : List String := ["pre-asserts", "post-asserts", "theory-events", "theory-events-ee", "trigger"]

/-- The cvc5 options of a command line, in order, and the other arguments
(telos's own options and the input file). -/
partial def parseCli (args : List String) : Except String (Array Setting × List String) :=
  go args #[] []
where
  go : List String → Array Setting → List String → Except String (Array Setting × List String)
  | [], ss, rest => .ok (ss, rest.reverse)
  | "-o" :: t :: more, ss, rest =>
    if telosOutputTags.contains t then go more ss (t :: "-o" :: rest)
    else match findShort? 'o' with
      | some s => do go more (ss.push { key := s.key, value := ← normalize s t }) rest
      | none => go more ss (t :: "-o" :: rest)
  | a :: more, ss, rest =>
    if a.startsWith "--" then
      let body := (a.drop 2).toString
      let (name, val?) := match body.splitOn "=" with
        | [n] => (n, none)
        | n :: vs => (n, some ("=".intercalate vs))
        | [] => (body, none)
      do
      checkRefused name
      if name.startsWith "no-" then checkRefused (name.drop 3).toString
      match find? name with
      | some s =>
        match s.type, val? with
        | .bool, none => go more (ss.push { key := s.key, value := "true" }) rest
        | _, some v => do go more (ss.push { key := s.key, value := ← normalize s v }) rest
        | _, none =>
          match more with
          | v :: more' => do go more' (ss.push { key := s.key, value := ← normalize s v }) rest
          | [] => .error s!"option --{name} requires an argument"
      | none =>
        match (if name.startsWith "no-" then find? (name.drop 3).toString else none), val? with
        | some s, none =>
          if s.type == .bool && s.alternate then go more (ss.push { key := s.key, value := "false" }) rest
          else go more ss (a :: rest)
        | _, _ => go more ss (a :: rest)
    else if a.length == 2 && a.startsWith "-" && a != "--" then
      match findShort? ((a.toList.drop 1).headD ' ') with
      | some s =>
        if s.type == .bool then go more (ss.push { key := s.key, value := "true" }) rest
        else match more with
          | v :: more' => do go more' (ss.push { key := s.key, value := ← normalize s v }) rest
          | [] => .error s!"option {a} requires an argument"
      | none => go more ss (a :: rest)
    else if a.length > 2 && a.startsWith "-" && !a.startsWith "--" then
      -- grouped Boolean short options, as getopt reads them (`-qm`)
      let specs := (a.toList.drop 1).map findShort?
      if specs.all (·.any (·.type == .bool)) then
        go more (specs.foldl (fun ss s? => match s? with
          | some s => ss.push { key := s.key, value := "true" }
          | none => ss) ss) rest
      else go more ss (a :: rest)
    else go more ss (a :: rest)

/-- The options telos won't support, by reason. The other options that `apply`
does not implement are ones it may support some day. -/
def wontSupport : List (String × List String) := [
  ("telos has one SAT solver and one equality engine, and strings are always fully enabled",
    ["sat-solver", "bv-sat-solver", "prop-proof-mode", "ee-mode", "strings-exp"]),
  ("telos certifies every answer, so there is no check to turn on or off",
    ["check-models", "debug-check-models", "check-model-subsolver", "check-proofs",
     "proof-check", "check-unsat-cores", "check-synth-sol", "check-interpolants", "check-abducts"]),
  ("telos's proofs have one form",
    ["proof-chain-m-res", "opt-res-reconstruction-size", "proof-print-reference",
     "proof-print-conclusion"]),
  ("telos reads and writes only SMT-LIB 2.6, with one parser",
    ["lang", "output-lang", "strict-parsing", "fresh-declarations"]),
  ("telos has its own diagnostics and help (telos --help)",
    ["verbosity", "verbose", "stats", "stats-all", "stats-internal", "stats-every-query",
     "show-config", "copyright", "help-regular", "help-option-categories", "interactive", "early-exit",
     "parse-only", "preprocess-only"]),
  ("SyGuS, abduction and interpolation are out of scope",
    ["sygus", "sygus-out", "sygus-simple-sym-break", "sygus-rewriter", "sygus-sym-break-pbe", "sygus-fair",
     "sygus-abort-size", "sygus-si", "sygus-si-rcons", "sygus-si-abort", "sygus-unif-pi",
     "sygus-repair-const", "sygus-core-connective", "sygus-repair-const-timeout", "sygus-enum",
     "sygus-min-grammar", "sygus-add-const-grammar", "sygus-grammar-cons", "sygus-inv-templ", "sygus-pbe",
     "sygus-eval-unfold", "sygus-stream", "cegis-sample", "sygus-verify-timeout",
     "sygus-expr-miner-check-timeout", "produce-abducts", "produce-interpolants", "interpolants-mode"]),
  ("safe mode has no cylindrical algebraic coverings",
    ["nl-cov-linear-model"])]

/-- Why telos won't support the option, if it won't. -/
def wontSupport? (key : String) : Option String :=
  (wontSupport.find? (·.2.contains key)).map (·.1)

/-- Check the options as set in order (the command line's, then the script's):
none that telos won't support, and safe mode's one regular option. -/
def checkSettings (ss : Array Setting) : Except String Unit := do
  let mut regular : Option Setting := none
  for st in ss do
    let some s := find? st.key | continue
    if let some why := wontSupport? s.key then
      throw s!"telos does not support the option {s.key}: {why}"
    if s.regular then
      match regular with
      | none => regular := some st
      | some r => throw s!"cannot set two regular options ({r.key} and {s.key}) in safe mode."

/-- What the options set give telos's run. -/
structure Applied where
  pp : Preprocess.UserOptions := {}
  produceModels : Option Bool := none
  produceProofs : Option Bool := none
  dumpModels : Option Bool := none
  modelVerify : Option Bool := none
  dumpProofs : Option Bool := none
  /-- `-q`: print no warnings. -/
  quiet : Bool := false
  deriving Repr

/-- Apply the implemented options. The others may only be set to cvc5's
default, which is what telos does. -/
def apply (ss : Array Setting) (a : Applied := {}) : Except String Applied := do
  let mut a := a
  for st in ss do
    let some s := find? st.key | continue
    let b := st.value == "true"
    let unimplemented : Except String Applied :=
      .error s!"telos does not implement the option --{s.key}={st.value}"
    a ← match s.key with
      | "decision" => pure { a with pp := { a.pp with decision := some st.value } }
      | "simplification" => pure { a with pp := { a.pp with simplification := some (st.value != "none") } }
      | "arith-rewrite-equalities" => pure { a with pp := { a.pp with arithRewriteEq := some b } }
      | "static-learning" => pure { a with pp := { a.pp with staticLearning := some b } }
      | "arith-static-learning" => pure { a with pp := { a.pp with arithStaticLearning := some b } }
      | "repeat-simp" => pure { a with pp := { a.pp with repeatSimp := some b } }
      | "eager-arith-bv-conv" => pure { a with pp := { a.pp with eagerArithBvConv := b } }
      | "enum-inst" | "full-saturate-quant" => pure { a with pp := { a.pp with enumInst := b } }
      | "enum-inst-sum" => pure { a with pp := { a.pp with enumInstSum := b } }
      | "quant-dsplit" =>
        let mode := match st.value with
          | "none" => Preprocess.QuantDsplitMode.disabled
          | "agg" => .aggressive
          | _ => .conservative
        pure { a with pp := { a.pp with quantDsplit := mode } }
      | "cbqi" => pure { a with pp := { a.pp with cbqi := some b } }
      | "user-pat" => match st.value with
        | "strict" => pure { a with pp := { a.pp with strictUserPatterns := true } }
        | "trust" => pure { a with pp := { a.pp with strictUserPatterns := false } }
        | _ => unimplemented
      | "cegqi" => pure { a with pp := { a.pp with cegqi := some b } }
      | "strings-fmf" => pure { a with pp := { a.pp with stringsFmf := b } }
      | "finite-model-find" => pure { a with pp := { a.pp with finiteModelFind := b } }
      | "fmf-bound" => pure { a with pp := { a.pp with fmfBound := b } }
      | "mbqi" => pure { a with pp := { a.pp with mbqi := b } }
      | "rlimit" => match st.value.toNat? with
        | some n => pure { a with pp := { a.pp with rlimit := n } }
        | none => .error s!"invalid resource limit: {st.value}"
      | "rlimit-per" => match st.value.toNat? with
        | some n => pure { a with pp := { a.pp with rlimitPer := n } }
        | none => .error s!"invalid per-query resource limit: {st.value}"
      | "produce-models" => pure { a with produceModels := some b }
      | "produce-proofs" => pure { a with produceProofs := some b }
      | "dump-models" => pure { a with dumpModels := some b }
      | "model-verify" => pure { a with modelVerify := some b }
      | "quiet" => pure { a with quiet := b }
      | "dump-proofs" => pure { a with dumpProofs := some b }
      -- (cvc5's default, but telos takes one query)
      | "incremental" => unimplemented
      | _ => if st.value == s.default then pure a else unimplemented
  return a

end Telos.Frontend.Cvc5Opt
