import Std.Data.HashMap
import Telos.Core.Node.Key

/-!
# Walks that visit each shared subterm once

The parser shares the terms of `let`s, so an input is a DAG whose unfolding as
a tree can be exponentially larger. A walk by plain recursion unfolds it; these
walks remember the result of each subterm they have visited (by `Key`: its
stored hash, then equality, immediate for a subterm that is shared).
-/

namespace Telos

namespace Node

/-- `n` rebuilt bottom up: each application `.app op cs` becomes `f op cs'` for
its children rebuilt `cs'`; other nodes are kept. The results are interned:
equal results are the same in memory. -/
partial def rebuild (f : Op → Array Node → Node) (n : Node) : Node :=
  (go n).run' ({}, {})
where
  /-- With the results by node, and the results themselves. -/
  go (n : Node) : StateM (Std.HashMap Key Node × Std.HashMap Key Node) Node := do
    match n with
    | .app op cs =>
      if let some r := (← get).1[(⟨n⟩ : Key)]? then return r
      let r := f op (← cs.mapM go)
      let r := match (← get).2[(⟨r⟩ : Key)]? with
        | some r' => r'
        | none => r
      modify fun (m, i) => (m.insert ⟨n⟩ r, i.insert ⟨r⟩ r)
      return r
    | n => return n

end Node

end Telos
