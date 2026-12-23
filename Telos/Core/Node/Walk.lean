import Std.Data.HashSet
import Telos.Core.Node.Key

/-!
# Searching a term

A term is a DAG in memory: a plain recursion visits a shared subterm once for each
path to it, of which there can be exponentially many.
-/

namespace Telos.Node

/-- Whether `p` holds of a subterm of `n`, each visited once. The search does
not go below those that satisfy `stop`. -/
def anySubterm (n : Node) (p : Node → Bool) (stop : Node → Bool := fun _ => false) : Bool := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut work := #[n]
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    if seen.contains ⟨cur⟩ then continue
    seen := seen.insert ⟨cur⟩
    if p cur then return true
    if stop cur then continue
    match cur with
    | .app _ cs | .skolem _ cs => work := work ++ cs
    | _ => pure ()
  return false

end Telos.Node
