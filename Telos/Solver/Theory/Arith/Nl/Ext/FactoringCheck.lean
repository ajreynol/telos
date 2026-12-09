import Telos.Solver.Theory.Arith.Nl.Ext.TangentPlaneCheck

/-!
# Factoring

cvc5's `FactoringCheck` (`src/theory/arith/nl/ext/factoring_check.cpp`,
`ARITH_NL_FACTOR`): for an asserted literal over a sum, false in the model, whose
monomials share a factor, the literal with that factor taken out, and a skolem
for the sum of what remains (`factorSkolem`).
-/

namespace Telos.Solver.Arith.Nl

/-! ## Factoring (`FactoringCheck`) -/

def realOne : Node := .const (.rational 1)

/-- `getFactorSkolem`: the purification skolem of `n`, with its definition
the first time. -/
def factorSkolem (n : Node) : NlM Node := do
  if let some k := (← get).factorSkolems.get? ⟨n⟩ then return k
  let k := Node.mkPurifySkolem n
  addPending { id := "ARITH_NL_FACTOR", lem := Node.eqNode k n, info := .factorDef }
  modify fun s => { s with factorSkolems := s.factorSkolems.insert ⟨n⟩ k }
  return k

def checkFactoring (asserts falseAsserts : Array Node) : NlM Unit := do
  let o := (← read).order
  for lit in asserts do
    let (pol, atom) := match lit with
      | .app (.kind .NOT) #[a] => (false, a)
      | a => (true, a)
    let _ ← concValue lit
    if !falseAsserts.contains lit then continue
    let some msum := MSum.getMonomialSumLit o atom | continue
    -- factor ↦ the monomials it divides, divided, and the originals; in node order
    let mut f2m : Array (Node × Array Node × Array Node) := #[]
    for (k, c) in msum do
      let some m := k | continue
      if !isNlMult m then continue
      let cs := m.getChildren
      let mut processed : Std.HashSet Key := {}
      for i in [0:cs.size] do
        let f := cs[i]!
        if processed.contains ⟨f⟩ then continue
        processed := processed.insert ⟨f⟩
        -- (the constants of the type of the monomial: cvc5's mixed `1.0` and
        -- coefficient, which telos's typing does not allow)
        let mut children := cs.set! i (oneOf m)
        if let some c := c then children := children.push (mkConstOf m (MSum.coeffVal (some c)))
        let v ← rw (Node.mkNode .MULT children)
        match f2m.findIdx? (·.1 == f) with
        | some j => f2m := f2m.modify j fun (f, vs, os) => (f, vs.push v, os.push m)
        | none =>
          let j := (f2m.findIdx? fun (g, _, _) => o.lt f g).getD f2m.size
          f2m := f2m.insertIdx! j (f, #[v], #[m])
    for (x, vs, os) in f2m do
      let mut vs := vs
      let mut os := os
      if vs.size == 1 then
        if let some c := MSum.get? msum (some x) then
          vs := vs.push (mkConstOf x (MSum.coeffVal c))
          os := os.push x
      if vs.size ≤ 1 then continue
      let sum ← rw (Node.mkNode .ADD vs)
      let sum := match sum with
        | .app (.kind .TO_REAL) #[s] => s
        | s => s
      let kf ← factorSkolem sum
      let mut poly : Array Node := #[Node.mkNode .MULT #[x, kf]]
      for (k, c) in msum do
        let m := k.getD (oneOf x)
        if !(k.isSome && os.contains m) then poly := poly.push (MSum.mkCoeffTerm c m)
      let polyn := if poly.size == 1 then poly[0]! else Node.mkNode .ADD poly
      let concLit ← rw (Node.mkNode atom.getKind #[polyn, zeroOf polyn])
      let concLit := if pol then concLit else negateLit concLit
      let flem := Node.mkNode .OR #[concLit, negateLit lit]
      addPending { id := "ARITH_NL_FACTOR", lem := flem, info := .factor lit kf sum }

end Telos.Solver.Arith.Nl
