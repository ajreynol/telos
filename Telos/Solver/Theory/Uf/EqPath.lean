import Std.Data.HashMap
import Telos.Solver.Theory.Uf.EqualityEngine
import Telos.Solver.Theory.Uf.EqProof

/-!
# Paths to the subterms of the assumptions

A congruence step needs well-typed terms: those that are subterms of an
assumption, below operators whose children are well typed when they are
(`subtermPaths`). The verified explanation
(`Telos/Solver/Theory/Uf/Explain.lean`) and the builder of certificates
(`Telos/Solver/Theory/EqBuild.lean`) use them.
It has no cvc5 counterpart: cvc5's proofs are typed when they are built.
-/

namespace Telos.Solver.Uf.EE

/-- Paths to the subterms of the assumptions, below operators whose children
are well typed when they are (`EqProof.follow`): a traversal of each
assumption as a DAG, the first path found to each subterm. -/
def subtermPaths (A : Array Node) (m : Std.HashMap Key SubPath := {}) (start : Nat := 0) :
    Std.HashMap Key SubPath := Id.run do
  let mut m := m
  for h : i in [start:A.size] do
    -- (node, reversed path)
    let mut stack : Array (Node × List Nat) := #[(A[i], [])]
    while h' : stack.size > 0 do
      let (t, rp) := stack[stack.size - 1]
      stack := stack.pop
      if m.contains ⟨t⟩ then continue
      m := m.insert ⟨t⟩ { root := i, path := rp.reverse }
      if let .app op cs := t then
        if op.childrenTypedOfParent then
          for j in [0:cs.size] do
            stack := stack.push (cs[j]!, j :: rp)
  return m

end Telos.Solver.Uf.EE
