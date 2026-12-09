import Telos.Solver.Theory.Strings.ExtfSolver
import Telos.Solver.Theory.Strings.RegexpOperation

/-!
# The regular expressions of the theory of strings

cvc5's `RegExpSolver` (`src/theory/strings/regexp_solver.cpp`): the asserted
memberships of each class, inclusion between them, their evaluation, and the
unfolding of the ones that hold (`checkMemberships`).
-/

namespace Telos.Solver.Strings

open Uf.EE

/-! ## Regular expressions (`RegExpSolver`), stage 3 in part

At full effort, with model-based reduction (`stringModelBasedReduction`), as
cvc5: the asserted memberships of each class; inclusion between two of them
(`stringRegexpInclusion`: a conflict `STRINGS_RE_INTER_INCLUDE`, or one marked
inactive); evaluation under normal forms (`STRINGS_RE_NF_CONFLICT`) and the
empty string (`STRINGS_RE_DELTA`, `STRINGS_RE_DELTA_CONF`); the unfolding of
the positive ones (`STRINGS_RE_UNFOLD_POS`). Intersection is off
(`re-inter-mode=none`). The negative ones are unfolded at last call, which is
not ported: a `sat` answer then rests on the model check of the memberships. -/

/-- `RegExpSolver::computeAssertions`: the asserted memberships of each class
(by representative, in node order), in the order of the extended terms. -/
def computeAssertedMemberships : EEM (Array (Node × Array Node)) := do
  let mut m : Std.HashMap Key (Array Node) := {}
  for n in (← st).activeExt (some .STRING_IN_REGEXP) do
    let r ← rep n
    if !r.isConst then continue
    let .app _ #[x, _] := n | continue
    let xr ← rep x
    m := m.insert ⟨xr⟩ ((m.getD ⟨xr⟩ #[]).push (if r == Node.mkTrue then n else Node.notNode n))
  let keys ← sortNodes (m.toArray.map (·.1.node))
  return keys.map fun k => (k, m.getD ⟨k⟩ #[])

def atomOf (l : Node) : Bool × Node :=
  match l with
  | .app (.kind .NOT) #[a] => (false, a)
  | a => (true, a)

/-- `RegExpSolver::checkEqcInclusion`, at full effort. -/
def checkEqcInclusion (mems : Array Node) : EEM Bool := do
  let mut remove : Array Node := #[]
  for m1 in mems do
    let (p1, l1) := atomOf m1
    if remove.contains m1 then continue
    for m2 in mems do
      if m1 == m2 then continue
      let (p2, l2) := atomOf m2
      let .app _ #[x1, r1] := l1 | continue
      let .app _ #[x2, r2] := l2 | continue
      if p1 == p2 then
        let basisUnfolded := (← st).reduced.contains ⟨if !p1 then m1 else m2⟩
        -- (the negative ones are unfolded at last call)
        if !basisUnfolded && p1 then
          if regExpIncludes r1 r2 then
            modifyStrings fun s => s.markInactive l1
            remove := remove.push m1
            break
      else
        let (pos, neg) := if !p1 then (l2, l1) else (l1, l2)
        let .app _ #[xp, rp] := pos | continue
        let .app _ #[xn, rn] := neg | continue
        let _ := (x1, x2, r1, r2)
        if regExpIncludes rn rp then
          let mut vec := #[pos, Node.notNode neg]
          if xp != xn then vec := vec.push (Node.eqNode xp xn)
          let _ ← sendInference vec Node.mkFalse "STRINGS_RE_INTER_INCLUDE" false true
          return false
  return true

/-- `RegExpSolver::getNormalSymRegExp`: the strings of `str.to_re` replaced by
their normal forms, rewritten. -/
partial def normalSymRegExp (r : Node) (exp : Array Node) : EEM (Node × Array Node) := do
  match r with
  | .app (.kind .STRING_TO_REGEXP) #[s] =>
    if s.isConst then return (r, exp)
    let (t, exp) ← getNormalString s exp
    return (if t != s then Node.mkNode .STRING_TO_REGEXP #[t] else r, exp)
  | .app (.kind k) cs =>
    if k == .REGEXP_CONCAT || k == .REGEXP_UNION || k == .REGEXP_INTER || k == .REGEXP_STAR ||
        k == .REGEXP_COMPLEMENT then
      let mut exp := exp
      let mut out : Array Node := #[]
      for c in cs do
        let (d, e) ← normalSymRegExp c exp
        exp := e
        out := out.push d
      return (← rw (Node.mkNode k out), exp)
    return (r, exp)
  | _ => return (r, exp)

/-- `RegExpSolver::checkPDerivative` (`stringRegexpDeriveConflicts` is off). -/
def checkPDerivative (x r atom : Node) (nfExp : Array Node) : EEM Unit := do
  let emp := emptyWord
  if !(← areEq x emp) then return
  match delta r with
  | (0, some e) =>
    let noExplain := #[atom, Node.eqNode x emp]
    let _ ← sendInference (nfExp ++ noExplain) e "STRINGS_RE_DELTA" false false noExplain
    modifyStrings fun s => s.markInactive atom
  | (1, _) => modifyStrings fun s => s.markInactive atom
  | (2, _) =>
    let noExplain := if x != emp then #[atom, Node.eqNode x emp] else #[atom]
    let _ ← sendInference (nfExp ++ noExplain) Node.mkFalse "STRINGS_RE_DELTA_CONF" false false noExplain
  | _ => pure ()

/-- `RegExpSolver::checkEvaluations`. -/
def checkEvaluations (mems : Array (Node × Array Node)) : EEM Unit := do
  for (_, as) in mems do
    for assertion in as do
      let (pol, atom) := atomOf assertion
      let .app _ #[x, r] := atom | continue
      let mut nfexp : Array Node := #[]
      let mut r := r
      let mut rnfexp : Array Node := #[]
      let mut nx := x
      if !x.isConst then
        let (t, e) ← getNormalString x nfexp
        nx := t
        nfexp := e
      if !checkConstRegExp r then
        let (r', e) ← normalSymRegExp r rnfexp
        r := r'
        rnfexp := e
        nfexp := nfexp ++ rnfexp
        let tmp ← rw (Node.mkNode .STRING_IN_REGEXP #[nx, r])
        if tmp.isConst then
          if (tmp == Node.mkTrue) == pol then
            modifyStrings fun s => s.markInactive atom
            continue
          else
            let _ ← sendInference (nfexp.push assertion) Node.mkFalse "STRINGS_RE_NF_CONFLICT" false false
              #[assertion]
            break
        if !checkConstRegExp r then continue
      if pol then checkPDerivative x r atom rnfexp

/-- `RegExpSolver::checkUnfold` at full effort: the positive memberships, in
node order, unfolded once (`RegExpOpr::simplify`); one that does not unfold
makes the check incomplete. -/
def checkUnfold (mems : Array (Node × Array Node)) : EEM Unit := do
  let all ← sortNodes (mems.foldl (fun acc (_, as) => acc ++ as) #[])
  for assertion in all do
    let (pol, atom) := atomOf assertion
    if !pol then
      -- (at last call)
      continue
    if (← st).reduced.contains ⟨assertion⟩ then continue
    match reduceRegExpPos atom with
    | some conc =>
      let _ ← sendInference #[assertion] conc "STRINGS_RE_UNFOLD_POS" false false #[assertion]
      modifyStrings fun s => { s with reduced := s.reduced.insert ⟨assertion⟩ }
    | none => modifyStrings fun s => { s with incomplete := true }
  let _ := ()

/-- `checkUnfold` at last call: the negative memberships that the model does not
satisfy, in node order, unfolded once. -/
def checkNegUnfold (holds : Node → Option Bool) : EEM Unit := do
  let mems ← computeAssertedMemberships
  for assertion in ← sortNodes (mems.foldl (fun acc (_, as) => acc ++ as) #[]) do
    let (pol, atom) := atomOf assertion
    if pol || (← st).reduced.contains ⟨assertion⟩ then continue
    if holds atom == some false then continue
    let .app _ #[s, r] := atom | continue
    match reduceRegExpNeg s r with
    | some (conc, _) =>
      let _ ← sendInference #[assertion] conc "STRINGS_RE_UNFOLD_NEG" false false #[assertion]
      modifyStrings fun s => { s with reduced := s.reduced.insert ⟨assertion⟩ }
    | none => modifyStrings fun s => { s with negMemUnchecked := true }
  let _ := ()

/-- `RegExpSolver::checkMemberships` at full effort. -/
def checkMemberships : EEM Unit := do
  let mems ← computeAssertedMemberships
  -- `checkInclusions` (intersection is off)
  let mut mems' : Array (Node × Array Node) := #[]
  for (r, as) in mems do
    if !(← checkEqcInclusion as) then return
    mems' := mems'.push (r, as)
  if ← inConflict then return
  checkEvaluations mems
  if ← inConflict then return
  checkUnfold mems

end Telos.Solver.Strings
