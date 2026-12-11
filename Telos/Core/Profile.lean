/-!
# Profiling probes, which do nothing here

`Profile.time cat key f` is `f ()`: it marks code that a profiling build times,
under the entry `(cat, key ())`. Reading the clock in pure code takes code that
Lean does not check, so telos has none of it (`TRUSTED.md`). `scripts/build-profile.sh` builds telos with
`profiling/Profile.lean`, which times the probes, in place of this file; the two
declare the same functions.
-/

namespace Telos.Profile

/-- Whether this build times the probes (`--profile`). -/
def available : Bool := false

def enable : IO Unit := pure ()

/-- `f ()`; timed under `(cat, key ())` in a profiling build. -/
@[inline] def time {α : Type} (_cat : String) (_key : Unit → String) (f : Unit → α) : α := f ()

/-- `f ()`; timed under `(cat, key)` in a profiling build. -/
@[inline] def measure {α : Type} (_cat _key : String) (f : Unit → α) : IO α := return f ()

/-- Print the times to standard error, in a profiling build. -/
def report : IO Unit := pure ()

end Telos.Profile
