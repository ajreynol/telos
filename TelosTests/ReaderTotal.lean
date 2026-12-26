import Lean
import Telos

/-! Lean can prove nothing about a `partial` function, or about an instance derived
for a nested type, which is one. The reader of scripts uses none, so that theorems
can be about how a script is read (`TRUSTED.md`). -/

open Lean

/-- The opaque constants of telos that `root` depends on, but for hashes: which
hash a map uses changes no result. -/
private def opaqueIn (env : Environment) (root : Name) : Array Name := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := .insert {} root
  let mut bad := #[]
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    let used := match env.find? c with
      | some (.defnInfo d) => d.value.getUsedConstants
      | _ => #[]
    if (env.find? c).any (· matches .opaqueInfo _) && ((`Telos).isPrefixOf (privateToUserName c)) &&
        !(c.components.any (·.toString.startsWith "instHashable")) then bad := bad.push c
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        todo := todo.push u
  return bad

run_cmd
  let env ← getEnv
  for root in [``Telos.Frontend.readScript, ``Telos.Frontend.inputAssertions] do
    unless env.contains root do throwError "no {root}"
    let bad := opaqueIn env root
    unless bad.isEmpty do throwError "{root} uses partial functions: {bad}"

-- (the check finds such functions: the printer of models has some)
run_cmd
  if (opaqueIn (← getEnv) ``Telos.Frontend.runScript).isEmpty then throwError "nothing is found"
