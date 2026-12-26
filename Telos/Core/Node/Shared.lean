import Std.Data.HashMap
import Std.Data.HashSet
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

/-- The variables (free and bound) and skolems occurring in a node, each once,
in order of first occurrence. A skolem's cache values are included: its meaning
depends on them. Each distinct subterm is visited once (a node is a DAG, and
skolems nest the terms they purify). -/
partial def vars (n : Node) : List Node := (go n ({}, #[])).2.toList
where
  go (n : Node) (st : Std.HashSet Node × Array Node) : Std.HashSet Node × Array Node :=
    match n with
    | .const _ => st
    | .app _ cs =>
      if cs.isEmpty then visitOp n st else
      if st.1.contains n then st else visitOp n (st.1.insert n, st.2)
    | _ =>
      if st.1.contains n then st else
      let st := (st.1.insert n, st.2.push n)
      match n with
      | .skolem _ cs => cs.foldl (fun st c => go c st) st
      | _ => st
  visitOp (n : Node) (st : Std.HashSet Node × Array Node) : Std.HashSet Node × Array Node :=
    match n with
    | .app op cs =>
      let st := match op with
        | .node _ f => go f st
        | _ => st
      cs.foldl (fun st c => go c st) st
    | _ => st

/-- `n` rebuilt bottom up: each application `.app op cs` becomes `f op cs'` for
its children rebuilt `cs'`; other nodes are kept. The results are interned:
equal results are the same in memory. -/
def rebuild (f : Op → Array Node → Node) (n : Node) : Node :=
  (go n).run' ({}, {})
where
  /-- With the results by node, and the results themselves. -/
  go (n : Node) : StateM (Std.HashMap Key Node × Std.HashMap Key Node) Node := do
    match n with
    | .app op cs =>
      if let some r := (← get).1[(⟨n⟩ : Key)]? then return r
      let r := f op (← cs.attach.mapM fun ⟨c, _⟩ => go c)
      let r := match (← get).2[(⟨r⟩ : Key)]? with
        | some r' => r'
        | none => r
      modify fun (m, i) => (m.insert ⟨n⟩ r, i.insert ⟨r⟩ r)
      return r
    | n => return n
  termination_by sizeOf n
  decreasing_by simp_wf; have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; omega

end Node

end Telos
