import Telos.Solver.Theory.Uf.Lookup
import Telos.Solver.Theory.Uf.EqualityEngine

/-! The equality engine's table of applications (`Lookup`) and the paths of its
graph (`findPath`), against simple models of them, with backtracking. -/

open Telos Telos.Solver.Uf.EE

/-- A pseudo-random sequence. -/
private def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- Insertions and removals of the newest entries, compared with a list of the
entries after each step. The classes are few, so that keys are looked up often
and share slots, and the table grows several times. -/
private def lookupAgrees (steps : Nat) : Bool := Id.run do
  let types := #[AppType.equality, .uninterpreted, .interpreted, .prefixUninterpreted, .prefixInterpreted]
  let mut l : Lookup := {}
  let mut m : Array (Nat × Nat) := #[]
  let mut x := 7
  let mut largest := 0
  for i in [0:steps] do
    x := next x
    let r := x / 65536
    if r % 40 == 0 then
      let n := m.size - m.size * (r % 7) / 30
      l := l.shrink n
      m := m.shrink n
    else
      let k := Lookup.key types[r % 5]! (r / 5 % 23) (next x / 65536 % 29)
      let found := (m.find? (·.1 == k)).map (·.2)
      if l.find k != (found.map (· + 1)).getD 0 then return false
      if found.isNone then
        l := l.insert k i
        m := m.push (k, i)
    if l.log.size != m.size then return false
    largest := max largest m.size
  return largest > 200 && m.all fun (k, v) => l.find k == v + 1

#guard lookupAgrees 3000

/-- Random edges between `n` nodes, those that join two classes added to the
graph, with backtracking. After each step the path between two nodes is a path
of the graph, and there is one exactly if they are in the same class. -/
private def pathsAgree (n steps : Nat) : Bool := Id.run do
  let ctx : Ctx := { congruenceKinds := fun _ => false, value := fun _ => none }
  let node (i : Nat) : Node := .var s!"x{i}" (.sort 0)
  let mut ee := (((Array.range n).forM fun i => addTerm (node i)).run ctx |>.run (init ctx)).2
  let id (ee : EqualityEngine) (i : Nat) : Nat := ee.nodeIds.getD ⟨node i⟩ 0
  let mut levels : Array EqualityEngine := #[]
  let mut x := 11
  for _ in [0:steps] do
    x := next x
    let a := x / 65536 % n
    x := next x
    let b := x / 65536 % n
    x := next x
    let r := x / 65536 % 8
    if r == 0 && levels.size > 0 then
      let k := levels.size - 1 - x / 1048576 % min 3 levels.size
      ee := popTo ee k
      -- the classes are those of the level
      for i in [0:n] do
        for j in [0:n] do
          if (find ee (id ee i) == find ee (id ee j)) !=
            (find levels[k]! (id ee i) == find levels[k]! (id ee j)) then return false
      levels := levels.shrink k
    else if r < 3 then
      levels := levels.push ee
      ee := push ee
    else
      ee := ((assertEquality (Node.eqNode (node a) (node b)) true (Node.eqNode (node a) (node b))).run ctx |>.run ee).2
    let i := id ee a
    let j := id ee b
    match findPath ee i j with
    | none => if find ee i == find ee j then return false
    | some p =>
      if find ee i != find ee j then return false
      let mut cur := i
      for (u, v, e) in p do
        let some (s, t) := (match e.reason with
          | .app (.kind .EQUAL) #[s, t] => some (ee.nodeIds.getD ⟨s⟩ 0, ee.nodeIds.getD ⟨t⟩ 0)
          | _ => none) | return false
        if u != cur || !((s, t) == (u, v) || (t, s) == (u, v)) then return false
        cur := v
      if cur != j || p.size ≥ n then return false
  return true

#guard pathsAgree 12 1500
