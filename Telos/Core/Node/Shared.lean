import Std.Data.HashMap
import Telos.Core.Node.Key

/-!
# Walks that visit each shared subterm once

The parser shares the terms of `let`s, so an input is a DAG whose unfolding as
a tree can be exponentially larger. A walk by plain recursion unfolds it; these
walks remember, by address, the result of each subterm they have visited, at
run time (`implemented_by`). Their logical definitions are the plain recursions.
The addresses are valid during one walk: its root keeps its subterms alive.
-/

namespace Telos

namespace Node

/-- `n` rebuilt bottom up: each application `.app op cs` becomes `f op cs'` for
its children rebuilt `cs'`; other nodes are kept. At run time the results are
also interned: equal results are the same in memory. -/
partial def rebuild (f : Op → Array Node → Node) (n : Node) : Node :=
  match n with
  | .app op cs => f op (cs.map (rebuild f))
  | n => n

private unsafe def addrImpl (n : Node) : USize := ptrAddrUnsafe n

/-- The address of a node in memory, for caches that retain the original node. -/
@[implemented_by addrImpl] opaque addr (n : Node) : USize

unsafe def rebuildImpl (f : Op → Array Node → Node) (n : Node) : Node :=
  (go n).run' ({}, {})
where
  go (n : Node) : StateM (Std.HashMap USize Node × Std.HashMap Key Node) Node := do
    match n with
    | .app op cs =>
      let k := n.addr
      if let some r := (← get).1[k]? then return r
      let r := f op (← cs.mapM go)
      let r := match (← get).2[(⟨r⟩ : Key)]? with
        | some r' => r'
        | none => r
      modify fun (m, i) => (m.insert k r, i.insert ⟨r⟩ r)
      return r
    | n => return n

attribute [implemented_by rebuildImpl] rebuild

end Node

end Telos
