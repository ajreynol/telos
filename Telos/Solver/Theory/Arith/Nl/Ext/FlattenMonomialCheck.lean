import Telos.Solver.Theory.Arith.Nl.Ext.FactoringCheck

/-!
# Flattening monomials

cvc5's `FlattenMonomialCheck` (`src/theory/arith/nl/ext/flatten_monomial_check.cpp`,
`ARITH_NL_FLATTEN_MON`): monomials that are equal modulo the equality engine's
substitution of their factors are equal.
-/

namespace Telos.Solver.Arith.Nl

/-! ## Flattening (`FlattenMonomialCheck`) -/

/-- `addToFlattenMonMap`. -/
def addToFlattenMap (ns n : Node) (ff : Array (Node × Node)) (repEq : Std.HashMap Key Node) :
    NlM (Array (Node × Node)) := do
  let o := (← read).order
  match ff.find? (·.1 == ns) with
  | none =>
    let i := (ff.findIdx? fun (k, _) => o.lt ns k).getD ff.size
    return ff.insertIdx! i (ns, n)
  | some (_, on) =>
    let ctx ← read
    if ctx.areEqual n on then return ff
    let mut toProcess := #[n, on]
    let mut processed : Std.HashSet Key := {}
    let mut exp : Array Node := #[]
    let mut i := 0
    while i < toProcess.size do
      let v := toProcess[i]!
      i := i + 1
      if processed.contains ⟨v⟩ then continue
      processed := processed.insert ⟨v⟩
      if isNlMult v then
        toProcess := toProcess ++ v.getChildren
        continue
      let vr := (ctx.rep? v).getD v
      if let some r := repEq.get? ⟨vr⟩ then
        if r != v then
          exp := exp.push (Node.eqNode v r)
          toProcess := toProcess.push r
    let conc := Node.eqNode on n
    addPending { id := "ARITH_NL_FLATTEN_MON", lem := Node.mkNode .IMPLIES #[mkAnd exp, conc], info := .flatten }
    return ff

def checkFlatten (mvec : Array Node) : NlM Unit := do
  let ctx ← read
  let o := ctx.order
  let mut as : ArithSubs := {}
  let mut repsProcessed : Std.HashMap Key Node := {}
  let mut ff : Array (Node × Node) := #[]
  for cls in ctx.classes () do
    let some vr := cls[0]? | continue
    if !isArithTerm vr then continue
    let mut base : Array Node := #[]
    let mut nlTerms : Array Node := #[]
    let mut oneT : Option Node := none
    let mut firstBase : Option Node := none
    for n in cls do
      if isNlMult n then nlTerms := nlTerms.push n
      else if n.isConst then
        if valOf n == some 1 then oneT := some n
      else if mvec.contains n then
        if !base.contains n then base := base.push n
        if firstBase.isNone then firstBase := some n
    let mut rep : Option Node := none
    if let some on := oneT then
      rep := some on
      nlTerms := #[]
    let (sh, g) := shuffle nlTerms (← get).rng
    modify fun s => { s with rng := g }
    for n in sh do
      let ns ← rw (as.apply n)
      let fs := if isNlMult ns then ns.getChildren else #[ns]
      if !(fs.any base.contains) then rep := some ns
      ff ← addToFlattenMap ns n ff repsProcessed
    if base.isEmpty then continue
    if rep.isNone then
      if base.size == 1 then continue
      rep := firstBase
    let some r := rep | continue
    let mut tmp : ArithSubs := {}
    for b in base do
      if b != r then tmp := tmp.add b r
    as := { vars := as.vars ++ tmp.vars, subs := as.subs.map tmp.apply ++ tmp.subs }
    repsProcessed := repsProcessed.insert ⟨vr⟩ r
    let mut newEntries : Array (Node × Node) := #[]
    let mut old : Array Node := #[]
    for (k, v) in ff do
      let fnew := tmp.apply k
      if fnew != k then
        newEntries := (newEntries.filter (·.1 != fnew)).push (← rw fnew, v)
        old := old.push k
    ff := ff.filter fun (k, _) => !old.contains k
    let newSorted := newEntries.toList.mergeSort fun (a, _) (b, _) => !o.lt b a
    for (k, v) in newSorted do ff ← addToFlattenMap k v ff repsProcessed

end Telos.Solver.Arith.Nl
