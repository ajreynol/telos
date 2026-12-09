import Telos.Solver.Theory.Arith.Nl.Ext.MonomialBoundsCheck

/-!
# Tangent planes

cvc5's `TangentPlaneCheck` (`src/theory/arith/nl/ext/tangent_plane_check.cpp`,
`ARITH_NL_TANGENT_PLANE`): for a product of two terms whose value is wrong in
the model, the tangent planes at the model's point (`arith_mult_tangent`).
-/

namespace Telos.Solver.Arith.Nl

/-! ## Tangent planes (`TangentPlaneCheck`) -/

def checkTangentPlanes (asWaiting : Bool) : NlM Unit := do
  let o := (← read).order
  let st ← get
  for k in [st.msVars.size:st.mterms.size] do
    let t := (← get).mterms[k]!
    if !(← get).tplaneRefine.contains ⟨t⟩ then continue
    let some cs := (← get).mdb.children t | continue
    let mut dproc : Std.HashSet (Key × Key) := {}
    for tc in cs do
      if tc == oneOf tc then continue
      let some tcDiff := (← get).mdb.containsDiffNl? tc t | continue
      let (a, b) := if o.lt tc tcDiff then (tc, tcDiff) else (tcDiff, tc)
      if dproc.contains (⟨a⟩, ⟨b⟩) then continue
      dproc := dproc.insert (⟨a⟩, ⟨b⟩)
      let avc ← absValue a
      let bvc ← absValue b
      let mut pts0 := #[avc]
      let mut pts1 := #[bvc]
      let tv := (← get).tangentVal
      let prev := tv.contains (0, ⟨a⟩, ⟨b⟩)
      for p in [0:4] do
        let cur := if p ≤ 1 then avc else bvc
        if prev then
          let ptv := (tv.get? (p, ⟨a⟩, ⟨b⟩)).get!
          if cur != ptv then
            let ext ← rw (Node.mkNode (if p == 1 || p == 3 then .GT else .LT) #[cur, ptv])
            if ext == Node.mkTrue then
              for q in [0:2] do
                let other := (tv.get? ((if p ≤ 1 then 2 + q else q), ⟨a⟩, ⟨b⟩)).get!
                if p ≤ 1 then
                  pts0 := pts0.push cur
                  pts1 := pts1.push other
                else
                  pts1 := pts1.push cur
                  pts0 := pts0.push other
        else modify fun s => { s with tangentVal := s.tangentVal.insert (p, ⟨a⟩, ⟨b⟩) cur }
      for p in [0:pts0.size] do
        let av := pts0[p]!
        let bv := pts1[p]!
        let tplane := Node.mkNode .SUB #[Node.mkNode .ADD #[Node.mkNode .MULT #[bv, a], Node.mkNode .MULT #[av, b]],
          Node.mkNode .MULT #[av, bv]]
        for d in [0:2] do
          let b1 := Node.mkNode (if d == 0 then .GEQ else .LEQ) #[b, bv]
          let b2 := Node.mkNode (if d == 0 then .LEQ else .GEQ) #[b, bv]
          let t2 := Node.mkNode .MULT #[a, b]
          let lhs := Node.mkNode (if d == 0 then .LEQ else .GEQ) #[t2, tplane]
          let or1 := Node.mkNode .AND #[Node.mkNode .LEQ #[a, av], b1]
          let or2 := Node.mkNode .AND #[Node.mkNode .GEQ #[a, av], b2]
          let tlem := Node.eqNode lhs (Node.mkNode .OR #[or1, or2])
          addPending { id := "ARITH_NL_TANGENT_PLANE", lem := tlem, info := .tangent a b av bv (d == 1) } asWaiting

end Telos.Solver.Arith.Nl
