import Telos

/-! cvc5's options (`Telos/Frontend/Cvc5Options.lean`): none is silently ignored. -/

open Telos.Frontend Telos.Frontend.Cvc5Opt

/-- The options of a command line, checked and applied. -/
private def run (args : List String) : Except String Applied := do
  let (ss, _) ← parseCli args
  checkSettings ss
  apply ss

private def fails (args : List String) : Bool := !(run args).isOk

-- Every option accepted with a value other than its default changes the run.
#guard table.all Help.hasEffect

-- The options telos won't support are safe-mode options, listed once, and not implemented.
#guard
  let keys := wontSupport.flatMap (·.2)
  keys.eraseDups.length == keys.length &&
    keys.all fun k => table.any fun s => s.key == k && !Help.implemented s

-- They are refused whatever the value, their default included.
#guard fails ["--sat-solver=minisat"] && fails ["--sat-solver=cadical"]
#guard fails ["--check-models"] && fails ["--no-check-models"] && fails ["--strings-exp"]

-- `-q` silences warnings, and may be repeated.
#guard (run ["-q", "--quiet"]).toOption.any (·.quiet) && (run []).toOption.any (!·.quiet) && fails ["-v"]

-- One that may be supported can be set to its default, except where telos does otherwise.
#guard !fails ["--nl-ext=full"] && fails ["--nl-ext=light"] && fails ["--incremental"]

-- Options outside safe mode, and two regular ones.
#guard fails ["--safe-mode=safe"] && fails ["--no-dio-solver"] && fails ["--mbqi", "--cegqi"]
