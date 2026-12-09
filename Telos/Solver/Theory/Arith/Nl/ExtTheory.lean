import Telos.Solver.Theory.Arith.Nl.Ext.ExtState

/-!
# Simplifying extended terms (`nl-ext-rewrites`)

cvc5's `ExtTheory::doInferences` (`src/theory/ext_theory.cpp`), as the nonlinear
extension runs it: a monomial whose factors are constants in the equality
engine is simplified by substituting them, and the lemma `EXTT_SIMPLIFY` relates
the two; a term so reduced is inactive.
-/

namespace Telos.Solver.Arith.Nl

/-! ## `ExtTheory::doInferences` (`nl-ext-rewrites`) -/

/-- `collectVars`: the leaves of `n` (constants excluded), in cvc5's order. -/
def collectVars (n : Node) : Array Node := Id.run do
  let mut vars := #[]
  let mut visited : Std.HashSet Key := {}
  let mut work := #[n]
  while !work.isEmpty do
    let cur := work.back!
    work := work.pop
    if cur.isConst || visited.contains ⟨cur⟩ then continue
    visited := visited.insert ⟨cur⟩
    if cur.getNumChildren > 0 then work := work ++ cur.getChildren
    else vars := vars.push cur
  return vars

/-- Substitute in `n` (everywhere). -/
partial def substitute (σ : Std.HashMap Key Node) (n : Node) : Node :=
  match σ.get? ⟨n⟩ with
  | some t => t
  | none => match n with
    | .app op cs => .app op (cs.map (substitute σ))
    | n => n

/-- `NlExtTheoryCallback::isExtfReduced`: `sr` (the simplified `t`) is reduced,
with the explanation, minimized for a zero. -/
def isExtfReduced (sr t : Node) (exp : Array Node) : Option (Array Node) :=
  if valOf sr != some 0 then
    if !isNlMult sr then some exp else none
  else Id.run do
    let vars := t.getChildren
    for e in exp do
      let eqs := match e with
        | .app (.kind .EQUAL) #[a, _] => if isArithTerm a then #[e] else #[]
        | .app (.kind .AND) es => es.filter fun e => match e with
          | .app (.kind .EQUAL) #[a, _] => isArithTerm a
          | _ => false
        | _ => #[]
      for eq in eqs do
        let cs := eq.getChildren
        for r in [0, 1] do
          if valOf cs[r]! == some 0 && vars.contains cs[1 - r]! then return some #[eq]
    return some exp

/-- `ExtTheory::doInferences(0)`: the lemmas `exp ⇒ t = sr` for the active
monomials that the constants of the equality engine simplify, sent at once
(`sent`), the monomials made inactive. -/
def extDoInferences : NlM Unit := do
  let terms := (← get).getActive
  if terms.isEmpty then return
  let ctx ← read
  -- the variables of all terms, and their substitution
  let mut vars : Array Node := #[]
  let mut infos : Array (Array Node) := #[]
  for t in terms do
    let vs := collectVars t
    infos := infos.push vs
    for v in vs do if !vars.contains v then vars := vars.push v
  let mut σ : Std.HashMap Key Node := {}
  let mut expc : Std.HashMap Key Node := {}
  let mut useSubs := false
  for v in vars do
    match ctx.rep? v with
    | some r => if r.isConst then
        σ := σ.insert ⟨v⟩ r
        expc := expc.insert ⟨v⟩ (Node.eqNode v r)
        useSubs := true
    | none => pure ()
  if !useSubs then return
  for h : i in [0:terms.size] do
    let t := terms[i]
    let ns := substitute σ t
    if ns == t then continue
    let mut expn : Array Node := #[]
    for v in infos[i]! do
      if let some e := expc.get? ⟨v⟩ then
        if !expn.contains e then expn := expn.push e
    let sr ← rw ns
    if let some exp := isExtfReduced sr t expn then
      modify fun s => s.markInactive t
      let eq := Node.eqNode t sr
      let lem := if exp.isEmpty then eq else Node.mkNode .IMPLIES #[mkAnd exp, eq]
      if !(← get).extLemmas.contains ⟨lem⟩ then
        modify fun s => { s with extLemmas := s.extLemmas.insert ⟨lem⟩,
                                 sent := s.sent.push { id := "EXTT_SIMPLIFY", lem, info := .extt } }

end Telos.Solver.Arith.Nl
