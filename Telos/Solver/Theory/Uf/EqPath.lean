import Std.Data.HashMap
import Telos.Solver.Theory.Uf.EqualityEngine
import Telos.Solver.Theory.Uf.EqProof

/-!
# Paths in the equality graph

What an explanation follows: the path between two nodes in the equality
engine's graph (`findPath`), by the breadth-first search of cvc5's
`EqualityEngine::getExplanation` (`src/theory/uf/equality_engine.cpp`), and paths
to the subterms of the assumptions (`subtermPaths`). The verified explanation
(`Telos/Solver/Theory/Uf/Explain.lean`) and the builder of certificates
(`Telos/Solver/Theory/EqBuild.lean`) use them.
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

/-- The edges of a path from `t₁` to `t₂` in the equality graph, in order, as
(source, target, edge), by the breadth-first search of `getExplanation`. -/
def findPath (ee : EqualityEngine) (t₁ t₂ : Nat) : Option (Array (Nat × Nat × Edge)) := Id.run do
  let mut queue : Array (Nat × Option Nat × Nat) := #[(t₁, none, 0)]
  let mut idx := 0
  while idx < queue.size do
    let (cur, curEdge, _) := queue[idx]!
    let mut e := ee.graph[cur]!
    while h : e.isSome do
      let eid := e.get h
      let edge := ee.edges[eid]!
      let backward := match curEdge with
        | some ce => (eid ||| 1) == (ce ||| 1)
        | none => false
      if !backward then
        if edge.node == t₂ then
          let mut out : Array (Nat × Nat × Edge) := #[(cur, t₂, edge)]
          let mut ci := idx
          let mut fuel := queue.size
          while fuel > 0 do
            fuel := fuel - 1
            let (n, reach, prev) := queue[ci]!
            match reach with
            | some r =>
              out := out.push ((queue[prev]!).1, n, ee.edges[r]!)
              ci := prev
            | none => break
          return some out.reverse
        queue := queue.push (edge.node, some eid, idx)
      e := edge.next
    idx := idx + 1
  return none

end Telos.Solver.Uf.EE
