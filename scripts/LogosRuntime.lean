import Lean
import Lean.Compiler.LCNF.PhaseExt

/-!
Backend for logos-runtime.py. Read Lean's saved base LCNF (after proof erasure
and early simplification/specialization), so elaborated names, implicit instances, partial
applications and private/generated helpers are visible. No theorem bodies,
types or constructor allocations are counted. Library code that Lean
specialized while compiling a Logos module is reported under its library
module, and the Logos functions its body calls are reported as the caller's
(`via`). This tool is not solver code.

It also reports calls, constructors and matches that use Logos terms and
types in Telos code. A use of only a rule or operator identifier is marked
separately so the audit can distinguish proof syntax from term construction.
-/

open Lean Compiler.LCNF

private def isLogos (m : Name) : Bool :=
  m == `Cpc || (`Cpc).isPrefixOf m || m == `Logos || (`Logos).isPrefixOf m

private def relevant (m : Name) : Bool :=
  m == `Telos || m == `Main || (`Telos).isPrefixOf m || isLogos m

private def owner (env : Environment) (owners : Std.HashMap Name Name) (n : Name) : Name :=
  match owners[n]? with
  | some m => m
  | none => match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous

private partial def calls (code : Code .pure) : Array (Name × Nat) := Id.run do
  match code with
  | .let d k =>
    let rest := calls k
    match d.value with
    | .const n _ args _ => return #[(n, args.size)] ++ rest
    | _ => return rest
  | .fun d k _ | .jp d k => return calls d.value ++ calls k
  | .cases c =>
    let mut result := #[]
    for alt in c.alts do
      match alt with
      | .alt _ _ body _ | .default body => result := result ++ calls body
    return result
  | .jmp .. | .return .. | .unreach .. => return #[]

private partial def sourceLine (env : Environment) (m n : Name) : Nat :=
  if n.isAnonymous then 0
  else
    let sameModule := (env.getModuleIdxFor? n).any fun i => env.header.moduleNames[i.toNat]! == m
    match declRangeExt.find? env n with
    | some r => if sameModule then r.selectionRange.pos.line else sourceLine env m n.getPrefix
    | none => sourceLine env m n.getPrefix

private def callerLine (env : Environment) (m n : Name) : Nat :=
  -- A specialization's name starts with its original library helper. Locate
  -- the specializing caller instead, never a line in an unrelated source file.
  let base := ((n.toString.splitOn "._at_.").getLast!).toName
  let line := sourceLine env m base
  if line == 0 then sourceLine env m n else line

/-- The function a specialization `f._at_.g.spec_i` was made from: `f`. -/
private def specBase? (n : Name) : Option Name :=
  let cs := n.components
  match cs.findIdx? (· == `_at_) with
  | some i@(_ + 1) => some ((cs.take i).foldl (fun acc c => match c with
      | .str _ s => .str acc s
      | .num _ k => .num acc k
      | .anonymous => acc) .anonymous)
  | _ => none

/-- The module of library code that Lean specialized while compiling a Logos
module, such as `Std.DHashMap.Internal.Raw₀.insert._at_.Logos.Parser.State.initial.spec_0`.
Lean names the copy after the Logos function that needed it, and reuses it for
any later caller with the same instance arguments (a map with `String` keys),
so the copy belongs to a Logos module without being Logos code. -/
private def libraryModule? (env : Environment) (owners : Std.HashMap Name Name)
    (n : Name) : Option Name := do
  let base ← specBase? n
  let m ← (env.getModuleIdxFor? base).map fun i => env.header.moduleNames[i.toNat]!
  if relevant m || !isLogos (owner env owners n) then none else some m

/-- The Logos functions the body of a library specialization calls, through
any further library specializations it calls. -/
private partial def logosInside (env : Environment) (owners : Std.HashMap Name Name)
    (n : Name) (seen : Std.HashSet Name := {}) : Std.HashSet Name × List (Name × Nat) := Id.run do
  let some d := getDeclCore? env baseExt n | return (seen, [])
  let .code body := d.value | return (seen, [])
  let mut seen := seen.insert n
  let mut out := []
  for (callee, argc) in calls body do
    if seen.contains callee then continue
    if (libraryModule? env owners callee).isSome then
      let (seen', inner) := logosInside env owners callee seen
      seen := seen'
      out := out ++ inner
    else if relevant (owner env owners callee) && !(env.find? callee matches some (.ctorInfo _)) then
      seen := seen.insert callee
      out := out ++ [(callee, argc)]
  return (seen, out)

/-- The functions and constructors called, and the types matched on, in `code`. -/
private partial def uses (code : Code .pure) : Array (Name ⊕ Name) := Id.run do
  match code with
  | .let d k =>
    let rest := uses k
    match d.value with
    | .const n _ _ _ => return #[.inl n] ++ rest
    | _ => return rest
  | .fun d k _ | .jp d k => return uses d.value ++ uses k
  | .cases c =>
    let mut result := #[.inr c.typeName]
    for alt in c.alts do
      match alt with
      | .alt _ _ body _ | .default body => result := result ++ uses body
    return result
  | .jmp .. | .return .. | .unreach .. => return #[]

private def isTermType (env : Environment) (c : Name) : Bool :=
  c.getRoot ∈ [`Eo, `Smtm, `SmtEval] && (env.find? c matches some (.inductInfo _))

private def isIdentifier (c : Name) : Bool :=
  c ∈ [`Eo.CRule, `Eo.UserOp, `Eo.UserOp1, `Eo.UserOp2, `Eo.UserOp3]

private def isNodeType (c : Name) : Bool :=
  c ∈ [`Telos.Node, `Telos.TypeNode, `Telos.Const, `Telos.DtDecl, `Telos.Dt, `Telos.DtCons]

private partial def argsAndResult (e : Expr) (acc : Array Expr := #[]) : Array Expr × Expr :=
  match e with
  | .forallE _ d b _ => argsAndResult b (acc.push d)
  | e => (acc, e)

/-- How a function of type `ty` uses Logos terms, if it does: it translates
nodes to terms, reads terms back into nodes, or works on terms. -/
private def termUse (env : Environment) (ty : Expr) : Option String :=
  let terms (e : Expr) := e.getUsedConstants.any (isTermType env)
  let nodes (e : Expr) := e.getUsedConstants.any isNodeType
  let types := ty.getUsedConstants.filter (isTermType env)
  if types.isEmpty then none else
  if types.all isIdentifier then some "identifier" else
  let (args, res) := argsAndResult ty
  if args.any nodes && terms res && !args.any terms then some "translate"
  else if args.any terms && nodes res && !terms res then some "read back"
  else some "on terms"

-- Loading compiler extensions requires Lean's initializer hook. This unsafe
-- entry point is confined to this audit tool; it does not enter Telos's TCB.
unsafe def main (args : List String) : IO Unit := do
  -- Lake puts dependencies first on LEAN_PATH. Once Cpc/logos has been
  -- built, its Main.olean would shadow the executable under audit.
  let (libs, args) ← match args with
    | "--main-dir" :: dir :: rest => do
      let lib := System.FilePath.mk dir
      unless ← (lib / "Main.olean").pathExists do
        throw <| IO.userError s!"missing Main.olean in {dir}"
      pure ([lib], rest)
    | _ => pure ([], args)
  initSearchPath (← findSysroot) libs
  enableInitializersExecution
  let imports := args.toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules imports {} (loadExts := true)
  let mut owners : Std.HashMap Name Name := {}
  let mut decls : Array (Name × Decl .pure) := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    for d in baseExt.getModuleEntries env i do
      owners := owners.insert d.name m
      if relevant m then decls := decls.push (m, d)
  let stdout ← IO.getStdout
  let formOf (callee : Name) (argc : Nat) : String :=
    let arity := (getDeclCore? env baseExt callee).map (·.params.size)
    if argc == 0 then "value/function reference"
    else if arity.any (argc < ·) then "partial application" else "application"
  for (m, d) in decls do
    let .code body := d.value | continue
    let row (target callee : Name) (form : String) (extra : List (String × Json)) :=
      Json.mkObj ([
        ("module", toJson m.toString), ("caller", toJson d.name.toString),
        ("line", toJson (callerLine env m d.name)),
        ("target_module", toJson target.toString), ("callee", toJson callee.toString),
        ("form", toJson form)] ++ extra)
    for (callee, argc) in calls body do
      let target := owner env owners callee
      -- Also flag a call back into the independent checker if it is reimported.
      if !relevant target && target != `TelosTests.Check.FastCheck then continue
      if let some (.ctorInfo _) := env.find? callee then continue
      if let some lib := libraryModule? env owners callee then
        -- Library code, reported under its own module (`specialized_in` says
        -- where Lean put it); the Logos functions it calls are the caller's.
        stdout.putStrLn (row lib callee (formOf callee argc)
          [("specialized_in", toJson target.toString)]).compress
        for (inner, innerArgc) in (logosInside env owners callee).2 do
          stdout.putStrLn (row (owner env owners inner) inner (formOf inner innerArgc)
            [("via", toJson callee.toString)]).compress
      else
        stdout.putStrLn (row target callee (formOf callee argc) []).compress
    -- uses of Logos terms in telos's code
    unless m == `Main || (`Telos).isPrefixOf m do continue
    for u in uses body do
      let some (callee, kind) := (match u with
        | .inl n => (env.find? n).bind (fun ci => termUse env ci.type) |>.map (n, ·)
        | .inr t => if isTermType env t then
            some (t, if isIdentifier t then "identifier" else "match") else none) | continue
      stdout.putStrLn (Json.mkObj [
        ("module", toJson m.toString), ("caller", toJson d.name.toString),
        ("line", toJson (callerLine env m d.name)), ("callee", toJson callee.toString),
        ("term_use", toJson kind)]).compress
