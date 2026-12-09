import Telos.Frontend.Cvc5OptionsGen
import Telos.Preprocess.Options

/-!
# cvc5's options on telos's command line

telos accepts the options cvc5 accepts in safe mode (`--safe-mode=safe`), on
the command line and in `set-option`, with cvc5's syntax (`--key=value`,
`--key value`, `--no-key`, aliases, short options) and its rules for safe mode
(`SolverEngine::setOption`): no trace messages, no expert option, no regular
option that does not support proofs (`no_support`), and at most one regular
option (on the command line and in `set-option` together). The options are
cvc5's (`Cvc5OptionsGen.lean`, generated from cvc5's option definitions).

`apply` handles implemented options and accepts cvc5's default settings.
`sat-solver` and `strings-exp` are compatibility no-ops. Other settings
produce an error that names the option.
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
    if vs.contains v then .ok v else .error s!"unknown option for --{s.key}: `{v}'.  Try --{s.key}=help."

/-- The output tags of `-o` that telos's own command line handles. -/
def telosOutputTags : List String := ["post-asserts", "theory-events", "theory-events-ee", "trigger"]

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

/-- `SolverEngine::setOption`'s rules for safe mode, over the options as set
in order (the command line's, then the script's). -/
def checkSafe (ss : Array Setting) : Except String Unit := do
  let mut regular : Option Setting := none
  for st in ss do
    let some s := find? st.key | continue
    if s.key == "trace" then throw "cannot use trace messages in safe mode"
    if s.key == "safe-mode" then
      if st.value != "safe" then throw s!"telos runs in safe mode only (--safe-mode={st.value})"
      continue
    if s.key == "strings-exp" then continue  -- compatibility no-op
    match s.category with
    | .expert =>
      let hint := if st.value == s.default then
          s!" The value for {s.key} is already its current value ({st.value}). Omitting this option may avoid this exception."
        else ""
      throw s!"expert option {s.key} cannot be set in safe mode.{hint}"
    | .regular =>
      -- Current cvc5 marks both passes as having no proof support.
      let noSupport := if s.key == "bv-to-bool" || s.key == "bool-to-bv" then ["proofs"] else s.noSupport
      if !noSupport.isEmpty then
        throw s!"cannot set option {s.key} in safe mode, as this option does not support {", ".intercalate noSupport}"
      match regular with
      | none => regular := some st
      | some r => throw s!"cannot set two regular options ({r.key} and {s.key}) in safe mode."
    | _ => pure ()

/-- What the options set give telos's run. -/
structure Applied where
  pp : Preprocess.UserOptions := {}
  produceModels : Option Bool := none
  produceProofs : Option Bool := none
  dumpModels : Option Bool := none
  dumpProofs : Option Bool := none
  deriving Repr

/-- The languages of the input and output telos reads and writes. -/
def smtLangs : List String := ["auto", "smt2", "smt2.6", "smt", "smtlib", "smtlib2", "smtlib2.6", "smt-lib", "smt-lib-2", "smt-lib-2.6"]

/-- Apply the implemented options, accept the compatibility no-ops and cvc5's
default settings, and report an error for other settings. -/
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
      | "dump-proofs" => pure { a with dumpProofs := some b }
      -- (telos checks the certificate of every answer: its models and proofs)
      | "check-models" | "check-proofs" => pure a
      -- (telos prints no diagnostics, at any verbosity)
      | "quiet" | "verbose" | "verbosity" => pure a
      | "lang" | "output-lang" => if smtLangs.contains st.value then pure a else unimplemented
      | "safe-mode" => pure a
      | "sat-solver" | "strings-exp" => pure a
      -- (telos's engine is cvc5's with the central equality engine, its target
      -- configuration, `docs/theory-engine-plan.md`; the answers are the same
      -- with the distributed one, cvc5's default)
      | "ee-mode" => pure a
      | _ => if st.value == s.default then pure a else unimplemented
  return a

end Telos.Frontend.Cvc5Opt
