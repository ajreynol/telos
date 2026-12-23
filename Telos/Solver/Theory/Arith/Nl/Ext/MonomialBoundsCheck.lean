import Telos.Core.Node.Walk
import Telos.Solver.Theory.Arith.Nl.Ext.MonomialCheck

/-!
# Bounds multiplied by the sign of a factor

cvc5's `MonomialBoundsCheck::checkBounds`
(`src/theory/arith/nl/ext/monomial_bounds_check.cpp`, `ARITH_NL_INFER_BOUNDS_NT`):
from a bound `t ⋈ s` and a monomial factor `m` of known sign, the bound
`m * t ⋈ m * s`, over the constraint database.
-/

namespace Telos.Solver.Arith.Nl

/-! ## Bounds (`MonomialBoundsCheck::checkBounds`) -/

/-- `ConstraintDb::registerConstraint`. -/
def registerConstraint (atom : Node) : NlM Unit := do
  if (← get).cRegistered.contains ⟨atom⟩ then return
  modify fun s => { s with cRegistered := s.cRegistered.insert ⟨atom⟩ }
  let o := (← read).order
  let some msum := MSum.getMonomialSumLit o atom | return
  let mut maxDeg := 0
  let mut all : Array Node := #[]
  let mut maxM : Array Node := #[]
  for (k, _) in msum do
    let some m := k | continue
    all := all.push m
    register m
    let d := (← get).mdb.getDegree m
    if d > maxDeg then
      maxDeg := d
      maxM := #[]
    if d ≥ maxDeg then maxM := maxM.push m
  let mut infos : Array (Node × CInfo) := #[]
  for m in all do
    let (res, coeff, rhs) := MSum.isolate m msum atom.getKind
    if res != 0 then
      let ty := if res == -1 then reverseKind atom.getKind else atom.getKind
      -- (the bounds are sorted by these nodes, which exist from here on)
      if let some c := coeff then number c
      number rhs
      infos := infos.push (m, { rhs, coeff, type := ty })
  modify fun s => { s with cInfo := s.cInfo.insert ⟨atom⟩ infos, cMax := s.cMax.insert ⟨atom⟩ maxM }

/-- `hasNewMonomials`: a monomial in `n` not among `existing`. -/
def hasNewMonomials (n : Node) (existing : Array Node) : Bool :=
  n.anySubterm (fun t => isNlMult t && !existing.contains t) fun t => isNlMult t || t matches .skolem ..

/-- `SortNonlinearDegree`: by degree, then node order. -/
def sortByDegree (ms : Array Node) : NlM (Array Node) := do
  let o := (← read).order
  let db := (← get).mdb
  return (ms.toList.mergeSort fun a b =>
    let da := db.getDegree a; let db' := db.getDegree b
    !(if db' == da then o.lt b a else db' < da)).toArray

/-- The key order of the bounds of a term: by coefficient (null first), then
by right-hand side, in node order. -/
def boundLt (o : NodeOrder) (x y : Bound) : Bool :=
  MSum.keyLt o x.coeff y.coeff || (x.coeff == y.coeff && o.lt x.rhs y.rhs)

def addBound (x : Node) (b : Bound) : NlM Unit := do
  let o ← currentOrder
  modify fun s =>
    let bs := (s.ci.get? ⟨x⟩).getD #[]
    -- the first bound after `b`, by bisection (the bounds are in order)
    let i := Id.run do
      let mut lo := 0
      let mut hi := bs.size
      while lo < hi do
        let mid := (lo + hi) / 2
        if boundLt o b bs[mid]! then hi := mid else lo := mid + 1
      return lo
    { s with ci := s.ci.insert ⟨x⟩ (bs.insertIdx! i b) }

/-- `mkSameType`. -/
def mkSameType (a b : Node) : Node × Node :=
  if isRealTerm a == isRealTerm b then (a, b)
  else if isRealTerm a then (a, castToReal b) else (castToReal a, b)

def checkBounds (asserts falseAsserts : Array Node) : NlM Unit := do
  let ms ← sortByDegree (← get).ms
  modify fun s => { s with ms, mterms := s.mterms ++ s.msVars ++ ms }
  for lit in asserts do
    let (pol, atom) := match lit with
      | .app (.kind .NOT) #[a] => (false, a)
      | a => (true, a)
    registerConstraint atom
    let isFalse := falseAsserts.contains lit
    let some infos := (← get).cInfo.get? ⟨atom⟩ | continue
    let maxM := ((← get).cMax.get? ⟨atom⟩).getD #[]
    for (x, ci) in infos do
      let mut ty := ci.type
      let mut exp := lit
      if !pol then
        if ty == .EQUAL then
          let lhs := MSum.mkCoeffTerm ci.coeff x
          let query := Node.mkNode .GT #[lhs, ci.rhs]
          if (← absValue query) == Node.mkTrue then
            exp := query
            ty := .GT
          else
            exp := Node.mkNode .LT #[lhs, ci.rhs]
            ty := .LT
        else ty := negateKind ty
      let isMax := maxM.contains x
      let bs := ((← get).ci.get? ⟨x⟩).getD #[]
      match bs.findIdx? fun b => b.coeff == ci.coeff && b.rhs == ci.rhs with
      | none => addBound x { coeff := ci.coeff, rhs := ci.rhs, kind := ty, exp, max := isMax }
      | some i =>
        let b := bs[i]!
        let b := { b with max := isMax }
        let b := if ty != b.kind then
            match joinKinds ty b.kind with
            | none => b
            | some jk =>
              if jk != b.kind then
                if jk == ty then { b with kind := ty, exp }
                else { b with kind := jk, exp := Node.mkNode .AND #[b.exp, exp] }
              else b
          else b
        modify fun s => { s with ci := s.ci.insert ⟨x⟩ (bs.set! i b) }
      if isFalse then modify fun s => { s with tplaneRefine := s.tplaneRefine.insert ⟨x⟩ }
  -- reflexive bounds
  for n in (← get).mterms do
    let bs := ((← get).ci.get? ⟨n⟩).getD #[]
    match bs.findIdx? fun b => b.coeff.isNone && b.rhs == n with
    | some i => modify fun s => { s with ci := s.ci.insert ⟨n⟩ (bs.set! i { coeff := none, rhs := n, kind := .EQUAL, exp := Node.mkTrue, max := false }) }
    | none => addBound n { coeff := none, rhs := n, kind := .EQUAL, exp := Node.mkTrue, max := false }
  let ms := (← get).ms
  for x in (← get).mterms do
    let some parents := (← get).mdb.parents x | continue
    let some bs := (← get).ci.get? ⟨x⟩ | continue
    for b in bs do
      if !b.max then continue
      let t := MSum.mkCoeffTerm b.coeff x
      for y in parents do
        let some mult := (← get).mdb.containsDiff? x y | continue
        let mmv ← concValue mult
        if !mmv.isConst then continue
        let sgn := sgnOf mmv
        if sgn == 0 then continue
        let (lhs, rhs) := if b.kind == .EQUAL then mkSameType t b.rhs else (t, b.rhs)
        let pos := sgn == 1
        let infer := ArithMult.scaled pos b.kind mult lhs rhs
        let inferMv ← absValue (← rw infer)
        if inferMv == Node.mkFalse then
          let guard := ArithMult.signLit pos mult
          let exp := Node.mkNode .AND #[guard, b.exp]
          let iblem := Node.mkNode .IMPLIES #[exp, infer]
          let introNew := hasNewMonomials (← rw iblem) ms
          let simple := Node.mkNode b.kind #[lhs, rhs]
          addPending { id := "ARITH_NL_INFER_BOUNDS_NT", lem := iblem, info := .bound mult simple pos } introNew

end Telos.Solver.Arith.Nl
