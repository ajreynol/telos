import Telos.Solver.Theory.Strings.CoreSolver
import Telos.Solver.Theory.Strings.Reduce
import Telos.Preprocess.Theory.StringsStaticRewrite

/-!
# The extended functions of the theory of strings

cvc5's `ExtfSolver` (`src/theory/strings/extf_solver.cpp`): the evaluation of
the extended terms under the current substitution (`checkExtfEval`) and their
reductions (`checkExtfReductions`). Also cvc5's `CodePointSolver`
(`code_point_solver.cpp`): the injectivity of `str.to_code` (`checkCodes`).
-/

namespace Telos.Solver.Strings

open Uf.EE

/-! ## Extended functions (`ExtfSolver`), stage 2 in part

The evaluation of the active extended terms under the current substitution
(`checkExtfEval`): the constants of the classes of their arguments (effort 0)
or their normal forms (effort 1). A term that then rewrites to a constant is
inferred equal to it (`STRINGS_EXTF`, `STRINGS_EXTF_N`), stated of its
symbolic definition (its constants replaced by their proxy variables) when it
has one, and marked inactive; a predicate equal to a constant that rewrites to
another literal infers it (`STRINGS_EXTF_D`); two terms with the same rewrite
are equal (`STRINGS_EXTF_REW_SAME`); a term equal to a constant gives the
inferences of `str.contains` with components (`STRINGS_CTN_DECOMPOSE`) and by
transitivity (`STRINGS_CTN_TRANS`), and those of the equality with the constant
by the extended rewriter (`STRINGS_EXTF_EQ_REW`; on integers, the identity). -/

/-- `CoreSolver::getNormalString`: the concatenation of the normal form of `x`,
its explanation added to `exp`. -/
partial def getNormalString (x : Node) (exp : Array Node) : EEM (Node × Array Node) := do
  if x.isConst then return (x, exp)
  let xr ← rep x
  match (← chk).normalForms.get? ⟨xr⟩ with
  | some nf =>
    let ret ← mkNConcat nf.nf nf.base
    return (ret, addToExplanation x nf.base (exp ++ nf.exp))
  | none =>
    if let .app (.kind .STRING_CONCAT) cs := x then
      let mut exp := exp
      let mut vs : Array Node := #[]
      for c in cs do
        let (v, e) ← getNormalString c exp
        exp := e
        vs := vs.push v
      return (← mkNConcat vs x, exp)
    return (x, exp)

/-- `BaseSolver::explainBestContentEqc`. -/
def explainBestContentEqc (n eqc : Node) (exp : Array Node) : EEM (Option Node × Array Node) := do
  match ← baseInfo? eqc with
  | some bei =>
    let exp := match bei.exp with | some e => flattenAnd e exp | none => exp
    let exp := match bei.base with | some b => addToExplanation n b exp | none => exp
    return (bei.bestContent, exp)
  | none => return (none, exp)

/-- `ExtfSolver::getCurrentSubstitutionFor` (efforts below 3). -/
def currentSubstitution (effort : Nat) (n : Node) (exp : Array Node) : EEM (Node × Array Node) := do
  let nr ← rep n
  if effort ≥ 1 && isStringLike n then
    let some nf := (← chk).normalForms.get? ⟨nr⟩ | return (n, exp)
    if let .app (.kind .STRING_CONCAT) cs := n then
      if n != nf.base then
        let mut exp := exp
        let mut vec : Array Node := #[]
        for c in cs do
          let cr ← rep c
          let nfc ← normalForm cr
          let (nsc, e) ← getNormalString nfc.base exp
          exp := addToExplanation c nfc.base e
          vec := vec.push nsc
        return (← mkNConcat vec n, exp)
    let (ns, exp) ← getNormalString nf.base exp
    return (ns, addToExplanation n nf.base exp)
  let (c, cexp) ← explainBestContentEqc n nr #[]
  let mut c := c
  let mut cexp := cexp
  if c.isSome then
    if let .app (.kind .STRING_CONCAT) cs := n then
      cexp := #[]
      let mut vec : Array Node := #[]
      for nc in cs do
        let ncr ← rep nc
        let (cc, e) ← explainBestContentEqc nc ncr cexp
        cexp := e
        vec := vec.push (cc.getD nc)
      c := some (← mkNConcat vec n)
  match c with
  | some cc => return (cc, exp ++ cexp)
  | none => return (n, exp)

/-- `TermRegistry::getSymbolicDefinition`: the term with its leaves replaced by
their proxy variables (the equalities added to `exp`); none if a leaf has none.
The children of a regular expression are kept. -/
partial def symbolicDefinition (n : Node) (exp : Array Node) : EEM (Option Node × Array Node) := do
  let leaf := match n with
    | .app _ cs => cs.isEmpty
    | _ => true
  if leaf then
    let some pn := (← st).proxyVar.get? ⟨n⟩ | return (none, exp)
    let eq ← rw (Node.eqNode n pn)
    return (some pn, if exp.contains eq then exp else exp.push eq)
  let .app op cs := n | return (none, exp)
  let mut exp := exp
  let mut out : Array Node := #[]
  for c in cs do
    if n.typeHint == some .regExp then out := out.push c
    else
      let (s, e) ← symbolicDefinition c exp
      exp := e
      let some s := s | return (none, exp)
      out := out.push s
  return (some (.app op out), exp)

/-- `InferenceManager::sendInternalInference`. -/
partial def sendInternalInference (exp : Array Node) (conc : Node) (id : String) : EEM Bool := do
  match conc with
  | .app (.kind .AND) cs =>
    let mut ret := true
    for c in cs do ret := (← sendInternalInference exp c id) && ret
    return ret
  | .app (.kind .NOT) #[.app (.kind .OR) cs] =>
    let mut ret := true
    for c in cs do ret := (← sendInternalInference exp (negLit c) id) && ret
    return ret
  | _ =>
  let (lit, pol) := match conc with
    | .app (.kind .NOT) #[a] => (a, false)
    | a => (a, true)
  if let .app (.kind .EQUAL) #[a, b] := lit then
    for x in [a, b] do
      if !x.isConst && !(← hasTerm x) then return false
    if ← (if pol then areEq a b else areDiseq a b) then return true
  else if lit.isConst then
    if lit == Node.mkTrue then return true
  else if !(← hasTerm lit) then return false
  else if ← areEq lit (Node.mkBool pol) then return true
  let _ ← sendInference exp conc id
  return true

/-- The information of an extended term in one evaluation (`ExtfInfoTmp`). -/
structure ExtfInfo where
  const : Option Node := none
  exp : Array Node := #[]
  initExp : Array Node := #[]
  deriving Inhabited

/-- A `str.contains` recorded in an evaluation (`d_ctn`, `d_ctnFrom`): the
string it holds (or not) of, its polarity, the one contained and the term it
comes from. -/
structure CtnInfo where
  of : Node
  pol : Bool
  ctn : Node
  frm : Node
  deriving Inhabited

/-- `ExtfSolver::checkExtfInference`, after its first part: the inferences from
`n`, of the rewrite `nr`, being equal to the constant `c`, with the information
`info` (with its explanation completed, which is kept), given the others' and
the `str.contains` recorded. -/
def checkExtfInference (n nr c : Node) (info : ExtfInfo) (infos : Std.HashMap Key ExtfInfo)
    (ctns : Array CtnInfo) : EEM (ExtfInfo × Array CtnInfo) := do
  let exp ← if n.typeHint == some .boolean then
      pure (info.exp.push (if c == Node.mkTrue then n else Node.notNode n))
    else do
      let (_, e) ← explainConstantEqc n (← rep n) info.exp
      pure e
  let info := { info with exp }
  if let .app (.kind .STRING_CONTAINS) #[x, y] := nr then
    let pol := c == Node.mkTrue
    let split := if pol then y else x
    if let .app (.kind .STRING_CONCAT) cs := split then
      if (← st).extfInferCache.contains ⟨nr⟩ then return (info, ctns)
      modifyStrings fun s => s.addExtfInfer nr
      for nc in cs do
        let atom := Node.mkNode .STRING_CONTAINS (if pol then #[x, nc] else #[nc, y])
        let conc ← rw (if pol then atom else Node.notNode atom)
        if ← hasTerm conc then
          if ← areEq conc Node.mkFalse then
            let _ ← sendInference (info.exp.push (negLit conc)) Node.mkFalse "STRINGS_CTN_DECOMPOSE"
            return (info, ctns)
          else if extfKind conc.getKind then modifyStrings fun s => s.markInactive conc
      return (info, ctns)
    if ctns.any fun t => t.of == x && t.pol == pol && t.ctn == y then return (info, ctns)
    -- transitivity: what holds `t`, and does not hold `r`, shows `t` does not
    for t in ctns do
      if t.of != x || t.pol == pol then continue
      let orig := Node.mkNode .STRING_CONTAINS (if pol then #[y, t.ctn] else #[t.ctn, y])
      let r ← rw orig
      if r != orig then continue
      if ← areEq orig Node.mkFalse then continue
      let fromExp := if t.frm == n then info.exp else ((infos.get? ⟨t.frm⟩).getD {}).exp
      let _ ← sendInference (info.exp ++ fromExp) (Node.notNode orig) "STRINGS_CTN_TRANS"
    return (info, ctns.push { of := x, pol, ctn := y, frm := n })
  -- the equality with the constant, by the extended rewriter
  let eqr ← rw (Node.eqNode nr c)
  if let .app (.kind .EQUAL) #[a, _] := eqr then
    if a.typeHint == some .string then
      let ext ← match (← st).eqExt.get? ⟨eqr⟩ with
        | some ext => pure ext
        | none => do
          let ext := (Preprocess.strEqualityExt eqr).map (·.1) |>.filter (· != eqr)
          modifyStrings fun s =>
            let m := s.eqExt
            let s := { s with eqExt := {} }
            { s with eqExt := (if m.size > maxRewrites then {} else m).insert ⟨eqr⟩ ext }
          pure ext
      if let some e := ext then
        let conc ← rw e
        let _ ← sendInternalInference info.exp conc "STRINGS_EXTF_EQ_REW"
  return (info, ctns)

/-- `ExtfSolver::checkExtfEval` at effort 0 or 1. -/
def checkExtfEval (effort : Nat) : EEM Unit := do
  let terms := (← st).activeExt
  let mut infos : Std.HashMap Key ExtfInfo := {}
  let mut toOrig : Std.HashMap Key Node := {}
  let mut inferProcessed : Std.HashSet Key := {}
  let mut ctns : Array CtnInfo := #[]
  let mut hasNreduce := false
  for n in terms do
    let r ← rep n
    let mut einfo : ExtfInfo := { const := ← getConstantEqc r }
    let .app op cs := n | continue
    let mut exp : Array Node := #[]
    let mut schildren : Array Node := #[]
    let mut schanged := false
    for c in cs do
      let (sc, e) ← currentSubstitution effort c exp
      exp := e
      schildren := schildren.push sc
      schanged := schanged || sc != c
    let mut reduced := false
    let mut toReduce := n
    if schanged then
      let sn := Node.app op schildren
      einfo := { einfo with initExp := einfo.initExp ++ exp, exp := einfo.exp ++ exp }
      let nrc ← rw sn
      if nrc.isConst then
        modifyStrings fun s => s.markInactive n
        -- the symbolic definition, unless it rewrites
        let (nrs, _) ← symbolicDefinition sn #[]
        let nrs : Option Node ← match nrs with
          | some d => do
            let dr ← rw d
            pure (if dr != d then none else some d)
          | none => pure none
        let isBool := n.typeHint == some .boolean
        let mut conc : Option Node := none
        match nrs with
        | some d =>
          if !(← areEq d nrc) then
            conc := some (if isBool then (if nrc == Node.mkTrue then d else Node.notNode d) else Node.eqNode d nrc)
            einfo := { einfo with exp := #[] }
        | none =>
          if !(← areEq n nrc) then
            conc := some (if isBool then (if nrc == Node.mkTrue then n else Node.notNode n) else Node.eqNode n nrc)
        if let some cc := conc then
          let id := if effort == 0 then "STRINGS_EXTF" else "STRINGS_EXTF_N"
          let _ ← sendInference einfo.exp cc id false true
        reduced := true
      else
        if let some c := einfo.const then
          if nrc.typeHint == some .boolean && nrc != n then
            let pol := c == Node.mkTrue
            let nrcAssert := if pol then nrc else Node.notNode nrc
            let nAssert := if pol then n else Node.notNode n
            einfo := { einfo with exp := einfo.exp.push nAssert }
            let id := if effort == 0 then "STRINGS_EXTF_D" else "STRINGS_EXTF_D_N"
            let _ ← sendInternalInference einfo.exp nrcAssert id
        toReduce := nrc
    infos := infos.insert ⟨n⟩ einfo
    if !reduced && !inferProcessed.contains ⟨n⟩ then
      inferProcessed := inferProcessed.insert ⟨n⟩
      -- `checkExtfInference`: a term with the same rewrite before
      match toOrig.get? ⟨toReduce⟩ with
      | some no =>
        if !(← areEq n no) then
          let eito := (infos.get? ⟨no⟩).getD {}
          let _ ← sendInference (einfo.initExp ++ eito.initExp) (Node.eqNode n no) "STRINGS_EXTF_REW_SAME"
      | none =>
        toOrig := toOrig.insert ⟨toReduce⟩ n
        if let some c := einfo.const then
          let (i, cs) ← checkExtfInference n toReduce c einfo infos ctns
          infos := infos.insert ⟨n⟩ i
          ctns := cs
      if (← st).isActiveExt n then hasNreduce := true
    if ← inConflict then return
  modifyStrings fun s => { s with hasExtf := hasNreduce }

/-! ## Reductions (`ExtfSolver::checkExtfReductions`) -/

/-- The skolems of the solver's reductions. -/
def solverSkolems : SkolemOps EEM := {
  rw := rw
  purify := fun t => do
    let k := Node.mkPurifySkolem t
    note (.skolem k)
    return k }

/-- `ExtfSolver::shouldDoReduction` at effort 1 (eager) or 2, for a term not
reduced yet, of polarity `pol` (1, -1, or 0 for none). A negative
`str.contains` is reduced at last call (`checkNegContains`). -/
def shouldReduce (effort : Nat) (n : Node) (pol : Int) : EEM Bool := do
  let k := n.getKind
  if k == .STRING_CONTAINS && pol == -1 then return false
  if k == .STRING_SUBSTR || (k == .STRING_CONTAINS && pol == 1) then return effort == 1
  if k == .STRING_IN_REGEXP || k == .STRING_TO_CODE then return false
  if n.typeHint == some .boolean && pol == 0 then return false
  return effort == 2

/-- `ExtfSolver::doReduction`. -/
def doReduction (n : Node) : EEM Unit := do
  if let .app (.kind .STRING_CONTAINS) #[x, y] := n then
    let eq ← reduceContainsPos solverSkolems x y
    let _ ← sendInference #[n] eq "STRINGS_CTN_POS" false true #[n]
    modifyStrings fun s => { s with reduced := s.reduced.insert ⟨n⟩ }
    return
  let some lem ← reduceExtf solverSkolems n | return
  if (← rw lem) == Node.mkTrue then
    modifyStrings fun s => { s with reduced := s.reduced.insert ⟨n⟩ }
  else
    -- (marked reduced when the lemma is sent)
    sendInferenceInfo { id := "STRINGS_REDUCTION", conc := lem } true

/-- `ExtfSolver::checkExtfReductionsInternal` at effort 1 or 2: the active
relevant extended terms, in order, until a reduction is sent. -/
def checkExtfReductions (effort : Nat) : EEM Unit := do
  for n in (← st).activeExt do
    if !(← chk).relevant.contains ⟨n⟩ then continue
    let pol : Int ← if n.typeHint == some .boolean then do
        let r ← rep n
        pure (if r == Node.mkTrue then 1 else if r == Node.mkFalse then -1 else 0)
      else pure 0
    let key := if pol == -1 then Node.notNode n else n
    if (← st).reduced.contains ⟨key⟩ then continue
    if ← shouldReduce effort n pol then
      doReduction n
      if ← hasProcessed then return

/-- `checkExtfReductions` at last call (effort 3): the negative `str.contains`
that the model does not satisfy (`holds`, the value of an atom on the model's
values of its arguments): a disequality, if the lengths are equal
(`STRINGS_CTN_NEG_EQUAL`), else its reduction. -/
def checkNegContains (holds : Node → Option Bool) : EEM Unit := do
  for n in (← st).activeExt (some .STRING_CONTAINS) do
    if !(← chk).relevant.contains ⟨n⟩ || (← rep n) != Node.mkFalse then continue
    if (← st).reduced.contains ⟨Node.notNode n⟩ then continue
    if holds n == some false then continue
    let .app _ #[x, y] := n | continue
    let (lx, e) ← getLength x #[]
    let (ly, e) ← getLength y e
    if ← areEq lx ly then
      let exp := (e.push (Node.eqNode lx ly)).push (Node.notNode n)
      let _ ← sendInference exp (Node.notNode (Node.eqNode x y)) "STRINGS_CTN_NEG_EQUAL" false true
      modifyStrings fun s => s.markInactive n
    else
      let some lem ← reduceExtf solverSkolems n | continue
      sendInferenceInfo { id := "STRINGS_REDUCTION", conc := lem } true
    if ← hasProcessed then return

/-! ## Codes (`CodePointSolver`) -/

/-- `CodePointSolver::checkCodes`: injectivity of `str.to_code` on the
relevant disequal classes (`STRINGS_CODE_INJ`). -/
def checkCodes : EEM Unit := do
  if !(← st).hasStrCode then return
  let negOne := intConst (-1)
  let mut codes : Std.HashMap Key Node := {}
  for eqc in (← chk).stringLikeEqc do
    if eqc.typeHint != some .string then continue
    let codeArg ← if eqc.isConst then do
        if wordLen eqc != 1 then continue
        match (← st).proxyVar.get? ⟨eqc⟩ with
        | some p => pure p
        | none => continue
      else
        match ((← st).getEqcInfo? eqc).bind (·.codeTerm) with
        | some a => pure a
        | none => continue
    let vc := Node.mkNode .STRING_TO_CODE #[codeArg]
    if ← areEq vc negOne then continue
    codes := codes.insert ⟨eqc⟩ vc
  if (← hasProcessed) || codes.size ≤ 1 then return
  for eq in (← chk).rlvDeq do
    let .app (.kind .EQUAL) #[a, b] := eq | continue
    let some c0 := codes.get? ⟨← rep a⟩ | continue
    let some c1 := codes.get? ⟨← rep b⟩ | continue
    if ← areDiseq c0 c1 then continue
    let .app _ #[x0] := c0 | continue
    let .app _ #[x1] := c1 | continue
    let deq := Node.notNode (Node.eqNode c0 c1)
    let inj := StringsLemma.codeInj x0 x1
    let deq ← rw deq
    modifyStrings fun s => { s with pendingPhases := s.pendingPhases.push (deq, false) }
    let _ ← sendInference #[] inj "STRINGS_CODE_INJ"

end Telos.Solver.Strings
