import Telos

/-!
# `telos`: an SMT solver, rewriter and preprocessor, proven correct with respect to a specification

`telos [OPTIONS] FILE`; `telos --help` lists the options.

Reads an SMT-LIB script (`-` for standard input) and runs its commands in
order, printing what cvc5 prints (`Telos/Frontend/Run.lean`): the answer of
`check-sat`; the model of `get-model` and the values of `get-value` (with
`--produce-models`, or `(set-option :produce-models true)`); the CPC proof of
`get-proof`, from the input assertions to `false` (with `--produce-proofs`, or
`(set-option :produce-proofs true)`); the rewrite of `(simplify t)`. With
`--dump-models` (`--dump-proofs`), the model (the proof) is printed after each
`sat` (`unsat`), as cvc5 does; with `--proof-conclusions`, the full proof
states the conclusion of each clause, as telos has it (for debugging: the
checker then reports the first that differs). `-o pre-asserts`, `-o post-asserts` and
`-o theory-events` are `--pre-asserts`, `--post-asserts` and `--theory-events`.

For `(simplify t)`, telos prints the rewrite of `t`, as cvc5 does. With `--proof`,
each result is followed by a CPC proof of `(= t result)` in Eunoia syntax; with
`--proof-dir DIR`, the proof of the `i`-th query is written to `DIR/proof-i.cpc`
instead. A proof is a refutation of `(not (= t result))`, in parentheses as
cvc5's `get-proof` prints it; without the outer parentheses it is a Eunoia
file, which Ethos and the `kairos` executable check.

With `--check-proof`, run the standalone `kairos` checker on each proof before
printing or writing it. This applies to all proof output, including `get-proof`.
Build the pinned checker with `scripts/build-kairos.sh` or put `kairos` on PATH.

With `--profile`, a table of where the time went is printed to standard error;
with `--profile-after SECS` also, that table so far after `SECS` seconds, for a
run that does not end. Both need a profiling build (`scripts/build-profile.sh`).

Every result is equivalent to its input (`Telos.rewrite_correct`), with or
without proofs.

With `--pre-asserts`, telos prints the assertions of the script as it reads them,
as cvc5 does with `-o pre-asserts` (with definitions expanded).

With `--post-asserts`, `FILE` is a benchmark (declarations, assertions and
`check-sat`), and telos prints its assertions after preprocessing, as cvc5 does
with `-o post-asserts` (`Telos/Frontend/PostAsserts.lean`). Their conjunction is
equivalent, with the definitions of the variables solved by non-clausal
simplification, to that of the input assertions (`Telos.preprocess_correct`).
The preprocessing options are cvc5's, with cvc5's defaults for the script's
logic (`Telos/Preprocess/Options.lean`): `--simplification=none|batch`,
`--[no-]arith-rewrite-equalities`, `--[no-]static-learning` and
`--[no-]arith-static-learning`. With `--proof`, the
output is followed by a CPC proof that the conjunction of the input assertions
(and `true`, twice) equals that of the output assertions and definitions, with
skolems as their CPC terms; with `--proof-dir DIR`, it is written to
`DIR/proof.cpc`. Shared terms are `define`d once.
The output is the same with or without a proof
(`postAssertsFull_output`; for `simplify`, `simplify_output`).

With `--theory-events`, `FILE` is a benchmark whose preprocessed assertions are
a conjunction of literals. telos solves it with its theory engine and prints
the events at the interface of the theory solvers, as cvc5 prints them with
`-o theory-events` (`cvc5-theory-events.patch`), then the answer
(`Telos/Frontend/Solve.lean`). Other inputs are reported as unsupported. With
`--theory-events-ee`, also the central equality engine's notifications, as
cvc5's `-o theory-events-ee`. With `--trigger`, also the triggers E-matching
makes, as cvc5's `-o trigger`. With `--no-preprocess`, the assertions are given
to the engine as they are (for testing it on cvc5's own preprocessed
assertions). With `--trace-events` (with `--solve` too), each event is also printed to
standard error as it happens, for a run that does not end. With
`--no-cvc5-order`, the engine does not imitate cvc5's order of
nodes, which only decides the form of what it produces (the orientation of
equalities), so its events may differ from cvc5's. An `unsat` answer is certified: the input assertions are
unsatisfiable (`Telos.solveScript_unsat_correct`); with `--proof` (or `--proof-dir
DIR`, writing `DIR/proof.cpc`), its CPC refutation of the literals follows.

With `--replay TRACE`, `FILE` is cvc5's preprocessed form of a benchmark
(`-o post-asserts`) and `TRACE` cvc5's theory events on it (`-o
theory-events`): telos gives its theories the trace's inputs (registrations,
assertions, checks, backtracking, requests for explanations) and prints its
events (`Telos/Frontend/Replay.lean`), for comparison with the trace.
-/

open Telos Telos.Frontend

structure Options where
  proof : Bool := false
  proofDir : Option String := none
  checkProof : Bool := false
  file : Option String := none
  profile : Bool := false
  profileAfter : Option Nat := none
  preAsserts : Bool := false
  postAsserts : Bool := false
  theoryEvents : Bool := false
  theoryEventsEE : Bool := false
  triggers : Bool := false
  solve : Bool := false
  noPreprocess : Bool := false
  /-- Do not imitate cvc5's order of nodes (`Solver.Config.cvc5Order`). -/
  noCvc5Order : Bool := false
  replay : Option String := none
  /-- Solve a DIMACS file with the SAT solver alone. -/
  dimacs : Bool := false
  /-- Solve with the SAT solver even a conjunction of literals. -/
  viaSat : Bool := false
  pp : Preprocess.UserOptions := {}
  dumpModels : Bool := false
  dumpProofs : Bool := false
  /-- `-q`: print no warnings. -/
  quiet : Bool := false
  produceModels : Bool := false
  produceProofs : Bool := false
  proofConclusions : Bool := false

/-- One of telos's own options. `parseArgs` and `--help` both read this table. -/
structure OwnOption where
  name : String
  /-- What the help calls the option's argument, if it takes one. -/
  arg : Option String := none
  help : String
  /-- The run's options with this one set, given its argument (or `""`). -/
  set : String → Options → Except String Options

private def flag (name help : String) (set : Options → Options) : OwnOption :=
  { name, help, set := fun _ o => .ok (set o) }

/-- telos's own options, by heading. The options it shares with cvc5 are in
`Telos/Frontend/Cvc5Options.lean`. -/
def ownOptions : List (String × List OwnOption) := [
  ("Modes (the default runs the script's commands)", [
    flag "--solve" "print only the answer, whatever the script's commands"
      fun o => { o with solve := true },
    flag "--pre-asserts" "print the assertions as read, before preprocessing (also -o pre-asserts)"
      fun o => { o with preAsserts := true },
    flag "--post-asserts" "print the assertions after preprocessing (also -o post-asserts)"
      fun o => { o with postAsserts := true },
    flag "--theory-events" "solve, printing the theory solvers' events (also -o theory-events)"
      fun o => { o with theoryEvents := true },
    { name := "--replay", arg := some "TRACE"
      help := "drive the theory solvers with cvc5's theory events on the preprocessed FILE"
      set := fun t o => .ok { o with replay := some t } },
    flag "--dimacs" "solve a DIMACS file with the SAT solver alone"
      fun o => { o with dimacs := true }]),
  ("Proofs", [
    flag "--proof" "print a CPC proof of each simplify, or of --post-asserts or --theory-events"
      fun o => { o with proof := true },
    { name := "--proof-dir", arg := some "DIR"
      help := "write those proofs to files in DIR instead"
      set := fun d o => .ok { o with proofDir := some d } },
    flag "--check-proof" "check each proof with the kairos executable before printing or writing it"
      fun o => { o with checkProof := true },
    flag "--proof-conclusions" "state the conclusion of each clause in full proofs"
      fun o => { o with proofConclusions := true }]),
  ("Debugging", [
    flag "--theory-events-ee" "with --theory-events or --replay, also print the equality engine's events (also -o theory-events-ee)"
      fun o => { o with theoryEventsEE := true },
    flag "--trigger" "with --theory-events, also print the triggers of E-matching (also -o trigger)"
      fun o => { o with triggers := true },
    flag "--no-preprocess" "with --theory-events, do not preprocess the assertions"
      fun o => { o with noPreprocess := true },
    flag "--no-cvc5-order" "with --theory-events, do not imitate cvc5's order of nodes"
      fun o => { o with noCvc5Order := true },
    flag "--via-sat" "use the SAT solver even for a conjunction of literals"
      fun o => { o with viaSat := true },
    flag "--trace-events" "print each theory event to standard error as it happens"
      fun o => { o with pp := { o.pp with traceEvents := true } },
    flag "--profile" "print where the time went (needs scripts/build-profile.sh)"
      fun o => { o with profile := true },
    { name := "--profile-after", arg := some "SECS"
      help := "--profile, and also print the profile so far after SECS seconds"
      set := fun n o => match n.toNat? with
        | some k => .ok { o with profile := true, profileAfter := some k }
        | none => .error s!"--profile-after: not a number of seconds: {n}" }])]

/-- Read the arguments that are not cvc5's: telos's own options and the file. -/
partial def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "-o" :: tag :: rest, o =>
    if Cvc5Opt.telosOutputTags.contains tag then parseArgs (s!"--{tag}" :: rest) o
    else .error s!"unknown output tag {tag}"
  | a :: rest, o =>
    match (ownOptions.flatMap (·.2)).find? (·.name == a) with
    | some s => match s.arg, rest with
      | none, _ => do parseArgs rest (← s.set "" o)
      | some _, v :: rest => do parseArgs rest (← s.set v o)
      | some arg, [] => .error s!"{a} needs an argument ({arg})"
    | none =>
      if a.startsWith "-" && a != "-" then .error s!"unknown option {a}"
      else if o.file.isSome then .error "only one input file is accepted"
      else parseArgs rest { o with file := some a }

def usage : String := "usage: telos [OPTIONS] FILE\nTry 'telos --help' for the options."

def help (_ : Unit) : String :=
  let own := ownOptions.map fun (title, os) =>
    Help.group title (os.map fun s => (s.name ++ (s.arg.map (" " ++ ·)).getD "", s.help))
  "usage: telos [OPTIONS] FILE\n\n" ++
  "Runs the SMT-LIB script FILE ('-' for standard input).\n\n" ++
  Help.group "Help" [
    ("--help, -h", "print this message"),
    ("--help-cvc5", "list cvc5's safe-mode options and whether telos supports them")] ++
  "\n" ++ "\n".intercalate own ++ "\n" ++ Help.cvc5Supported ()

/-- The cvc5 options of the command line and of the script's `set-option`s
checked (`Cvc5Opt.checkSettings`) and applied to the options of the run. -/
def applyCvc5Options (cli : Array Cvc5Opt.Setting) (sc : Script) (o : Options) : Except String Options := do
  let mut all := cli
  for (k, v) in sc.options do
    Cvc5Opt.checkRefused k
    let some s := Cvc5Opt.find? k | continue  -- `main` answers `unsupported`
    all := all.push { key := s.key, value := ← Cvc5Opt.normalize s v }
  Cvc5Opt.checkSettings all
  let a ← Cvc5Opt.apply all { pp := o.pp }
  let produceModels := a.produceModels.getD o.produceModels
  let dumpModels := a.dumpModels.getD o.dumpModels
  return { o with pp := { a.pp with modelVerify := a.modelVerify.getD true && (produceModels || dumpModels) },
                  produceModels,
                  produceProofs := a.produceProofs.getD o.produceProofs,
                  dumpModels,
                  dumpProofs := a.dumpProofs.getD o.dumpProofs,
                  quiet := a.quiet }

/-- Prefer the pinned checker when running from the Lake build tree. -/
private def kairosCommand : IO String := do
  if let some lake := (← IO.appDir).parent.bind (·.parent) then
    if lake.fileName == some ".lake" then
      let exe := lake / "kairos" / "bin" / "kairos"
      if ← exe.pathExists then return exe.toString
  return "kairos"

/-- Check the exact commands inside the SMT-LIB response in a separate process.
Only the standalone checker's complete, successful verdict allows export. -/
private def checkPrintedProof (text : String) : IO Bool := do
  let proof := text.trimAsciiEnd
  unless proof.startsWith "(\n" && proof.endsWith "\n)" do
    IO.eprintln "telos: --check-proof: malformed proof response"
    return false
  let cmd ← kairosCommand
  try
    IO.FS.withTempFile fun h path => do
      h.putStr ((proof.drop 2).dropEnd 1).toString
      h.flush
      (← IO.getStdout).flush
      let r ← IO.Process.output { cmd, args := #[path.toString] }
      if r.exitCode == 0 && r.stdout.trimAscii == "correct" then return true
      if r.exitCode == 255 then
        IO.eprintln s!"telos: --check-proof: cannot run {cmd} (scripts/build-kairos.sh)"
      else
        IO.eprintln s!"telos: --check-proof: {cmd} returned {r.exitCode} ({r.stdout.trimAscii})"
      IO.eprint r.stderr
      return false
  catch e =>
    IO.eprintln s!"telos: --check-proof: cannot check with {cmd} (scripts/build-kairos.sh): {e}"
    return false

private def writeProof (opts : Options) (text : String) : IO Bool := do
  if opts.checkProof then
    unless ← checkPrintedProof text do return false
  match opts.proofDir with
  | some d => IO.FS.createDirAll d; IO.FS.writeFile s!"{d}/proof.cpc" text
  | none => IO.print text
  return true

/-- End the process, with status 1 if there was an error. The last line, which is
not reached, uses `r`: so `r` is not freed before the exit, which would take a while
for a large state. -/
private def exitWith (r : RunOutput) : IO UInt32 := do
  let () ← IO.Process.exit (if r.failed then 1 else 0)
  return r.out.size.toUInt32

def main (args : List String) : IO UInt32 := do
  -- cvc5's options (`Cvc5Options.lean`), then telos's own
  let (cvc5Opts, args) ← match Cvc5Opt.parseCli args with
    | .ok r => pure r
    | .error e => IO.eprintln s!"telos: option: {e}"; return 2
  if cvc5Opts.any (·.key == "help") then IO.print (help ()); return 0
  if args.contains "--help-cvc5" then IO.print (Help.cvc5Report ()); return 0
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"telos: {e}\n{usage}"; return 2
  let some file := opts.file | IO.eprintln usage; return 2
  let input ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
  if opts.profile && !Profile.available then
    IO.eprintln "telos: --profile needs a profiling build (scripts/build-profile.sh)"
    return 2
  if opts.profile then Profile.enable
  if let some k := opts.profileAfter then
    let _ ← IO.asTask (prio := .dedicated) do
      IO.sleep (k * 1000).toUInt32
      Profile.report
  if opts.dimacs then
    match Solver.Minisat.solveDimacs input with
    | .ok out => IO.println out; return 0
    | .error e => IO.eprintln s!"telos: {e}"; return 1
  let sc ← match ← Profile.measure "frontend" "parse script" fun _ => readScript input (cvc5Output := opts.noPreprocess) with
    | .ok sc => pure sc
    | .error e => IO.eprintln s!"telos: {e}"; return 1
  let opts ← match applyCvc5Options cvc5Opts sc opts with
    | .ok o => pure o
    | .error e => IO.eprintln s!"telos: option: {e}"; return 1
  unless opts.quiet do
    for w in sc.warnings do IO.eprintln s!"telos: warning: {w}"
  -- SMT-LIB's answer to an option the solver does not have, as cvc5's
  for (k, _) in sc.options do
    if (Cvc5Opt.find? k).isNone then IO.println "unsupported"
  if let some t := opts.replay then
    let trace ← IO.FS.readFile t
    match replayScript input trace opts.theoryEventsEE with
    | .ok (out, unverified) =>
      IO.print out
      if unverified > 0 then IO.eprintln s!"telos: {unverified} explanations not by the verified explanation"
      if opts.profile then Profile.report
      return 0
    | .error e => IO.eprintln s!"telos: {e}"; return 1
  if opts.theoryEvents then
    let withProof := opts.proof || opts.proofDir.isSome
    match theoryEvents sc opts.pp opts.theoryEventsEE (!opts.noPreprocess) withProof (!opts.noCvc5Order) opts.viaSat opts.triggers with
    | .ok (out, unc, proof) =>
      IO.print out
      if let some e := unc then IO.eprintln s!"telos: {e}"
      match proof with
      | some (.ok text) =>
        unless ← writeProof opts text do return 1
      | some (.error e) => IO.eprintln s!"telos: no proof: {e}"; return 1
      | none => pure ()
      if opts.profile then Profile.report
      return 0
    | .error e => IO.eprintln s!"telos: {e}"; return 1
  -- running the script, as cvc5 does
  if opts.preAsserts then
    match preAsserts sc with
    | .ok out => IO.print out; return 0
    | .error e => IO.eprintln s!"telos: {e}"; return 1
  if !opts.solve && !opts.postAsserts && opts.proofDir.isNone then
    let ro : RunOptions := {
      pp := opts.pp
      viaSat := opts.viaSat
      produceModels := opts.produceModels
      produceProofs := opts.produceProofs
      dumpModels := opts.dumpModels
      dumpProofs := opts.dumpProofs
      simplifyProofs := opts.proof
      proofConclusions := opts.proofConclusions }
    let r := runScript sc ro
    for c in r.out do
      if let .proof text := c then
        if opts.checkProof then
          unless ← checkPrintedProof text do return 1
      IO.println c.toString
    for l in r.err do IO.eprintln l
    if opts.profile then Profile.report
    return ← exitWith r
  -- solving, the answer only (whatever the commands): with `--solve`
  if opts.solve then
    match solveAnswer sc opts.pp opts.viaSat with
    | .ok (a, unc) =>
      if let some e := unc then IO.eprintln s!"telos: {e}"
      IO.println a.name
      if opts.profile then Profile.report
      return 0
    | .error e => IO.eprintln s!"telos: {e}"; return 1
  if opts.postAsserts then
    let withProof := opts.proof || opts.proofDir.isSome
    let r := postAssertsFull sc opts.pp withProof
    let out ← Profile.measure "total" "preprocess" fun _ => r.output
    match out with
    | .ok out => IO.print out
    | .error e => IO.eprintln s!"telos: {e}"; return 1
    let mut status : UInt32 := 0
    match ← Profile.measure "total" "proof" fun _ => r.proof with
    | some (.ok text) =>
      unless ← writeProof opts text do return 1
    | some (.error e) => IO.eprintln s!"telos: no proof: {e}"; status := 1
    | none => pure ()
    if opts.profile then Profile.report
    return status
  if let some d := opts.proofDir then IO.FS.createDirAll d
  let mut status : UInt32 := 0
  for (q, i) in sc.queries.zipIdx do
    let r ← Profile.measure "total" "simplify" fun _ =>
      simplify sc q (opts.proof || opts.proofDir.isSome) opts.pp.strictUserPatterns
    match r.output with
    | .ok out => IO.println out
    | .error e =>
      IO.println s!"(error \"{e}: {q.source}\")"
      status := 1
    match r.proof with
    | some (.ok text) =>
      if opts.checkProof then
        unless ← checkPrintedProof text do return 1
      match opts.proofDir with
      | some d => IO.FS.writeFile s!"{d}/proof-{i}.cpc" text
      | none => IO.print text
    | some (.error e) =>
      IO.eprintln s!"telos: no proof for {q.source}: {e}"
      status := 1
    | none => pure ()
  if opts.profile then Profile.report
  return status
