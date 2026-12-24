import Telos.Solver.Theory.Arith.Nl.ExtTheory

/-!
# Signs and magnitudes of monomials

cvc5's `MonomialCheck` (`src/theory/arith/nl/ext/monomial_check.cpp`), with the
initialization of the monomial database (`ExtState::init`):
- `checkSign` (`ARITH_NL_SIGN`): the sign of a monomial from the signs of its
  factors;
- `checkMagnitude` (`ARITH_NL_COMPARISON`): comparisons of the magnitudes of
  monomials with `1`, with variables and with each other;
- `checkInitialRefine` (`nl-ext-initial-sign-lemmas`): a monomial is zero when
  a factor is.
-/

namespace Telos.Solver.Arith.Nl

/-! ## `ExtState::init`, `MonomialCheck::init` -/

def one : Node := .const (.integer 1)
def zero : Node := .const (.integer 0)
def negOne : Node := .const (.integer (-1))
/-- `d_order_points`. -/
def orderPoints : Array Node := #[negOne, zero, one]

/-- `registerMonomial`; the quotients are nodes created now. -/
def register (n : Node) : NlM Unit := do
  let o := (← read).order
  let quotients ← modifyGet fun s =>
    let db := s.mdb
    let s := { s with mdb := {} }
    let (db, qs) := db.register o n
    (qs, { s with mdb := db })
  for q in quotients do number q

def nlInit (xts : Array Node) : NlM Unit := do
  modify fun s => { s with ms := #[], msVars := #[], mterms := #[], tplaneRefine := {},
                           ci := {}, msProc := {}, nconstFactor := {} }
  for a in xts do
    let _ ← concValue a
    let _ ← absValue a
    if isNlMult a then
      modify fun s => { s with ms := s.ms.push a }
      register a
      for v in (← get).mdb.getVarList a do
        if !(← get).msVars.contains v then modify fun s => { s with msVars := s.msVars.push v }
  register one
  for v in (← get).msVars do
    register v
    let _ ← concValue v
    let _ ← absValue v
  -- `MonomialCheck::init`
  for a in xts do
    if isNlMult a then
      for v in (← get).mdb.getVarList a do
        if !(← absValue v).isConst then modify fun s => { s with nconstFactor := s.nconstFactor.insert ⟨a⟩ }
  for c in orderPoints do
    let _ ← concValue c
    let _ ← absValue c

/-! ## Signs (`MonomialCheck::checkSign`) -/

def sgnOf (n : Node) : Int :=
  match valOf n with
  | some q => if q > 0 then 1 else if q < 0 then -1 else 0
  | none => 0

/-- `checkInitialRefine`: `(=> (= v 0) (= m 0))` for each factor of each new
monomial. -/
def checkInitialRefine (monomials : Array Node) : NlM Unit := do
  for a in monomials do
    if (← get).initRefine.contains ⟨a⟩ then continue
    modify fun s => { s with initRefine := s.initRefine.insert ⟨a⟩ }
    for v in (← get).mdb.getVarList a do
      let prem := Node.eqNode v (zeroOf v)
      let conc := Node.eqNode a (zeroOf a)
      addPending { id := "ARITH_NL_SIGN", lem := Node.mkNode .IMPLIES #[prem, conc], info := .zero v a }

/-- `compareSign`: the sign of `oa` from the signs of the factors of `a` from
`idx` on, with the lemma if the model's sign of `oa` differs. -/
partial def compareSign (oa a : Node) (idx : Nat) (status : Int) (exp : Array Node) : NlM Int := do
  let mvaoa ← absValue oa
  let vla := (← get).mdb.getVarList a
  if idx == vla.size then
    if sgnOf mvaoa != status then
      -- the explanation, in the order of the factors of `oa`
      let mut expo := #[]
      let mut prev : Option Node := none
      for v in oa.getChildren do
        if some v != prev then
          if let some e := exp.find? (fun e => match e with
              | .app (.kind .NOT) #[.app _ #[x, _]] => x == v
              | .app _ #[x, _] => x == v
              | _ => false) then expo := expo.push e
          prev := some v
      let antec := mkAnd expo
      let conc := ArithMult.signLit (status > 0) oa
      addPending { id := "ARITH_NL_SIGN", lem := Node.mkNode .IMPLIES #[antec, conc], info := .sign antec oa }
    return status
  let av := vla[idx]!
  let aexp := (← get).mdb.getExponent a av
  let sgn := sgnOf (← absValue av)
  if sgn == 0 then
    if sgnOf mvaoa != 0 then
      let prem := Node.eqNode av (zeroOf av)
      let conc := Node.eqNode oa (zeroOf oa)
      addPending { id := "ARITH_NL_SIGN", lem := Node.mkNode .IMPLIES #[prem, conc], info := .zero av oa }
    return 0
  if aexp % 2 == 0 then
    let nz := Node.notNode (Node.eqNode av (ArithRed.zeroOf av))
    return ← compareSign oa a (idx + 1) status (exp.push nz)
  compareSign oa a (idx + 1) (status * sgn) (exp.push (ArithMult.signLit (sgn > 0) av))

def checkSign : NlM Unit := do
  for a in (← get).ms do
    if (← get).msProc.contains ⟨a⟩ || (← get).nconstFactor.contains ⟨a⟩ then continue
    let s ← compareSign a a 0 1 #[]
    if s == 0 then modify fun st => { st with msProc := st.msProc.insert ⟨a⟩ }

/-! ## Magnitudes (`MonomialCheck::checkMagnitude`) -/

/-- `SortNlModel`: by value (absolute, reversed if asked), then node order. -/
def sortNlModel (xs : Array Node) (concrete absolute reverse : Bool) : NlM (Array Node) := do
  let o := (← read).order
  let mut vals : Array (Node × Node) := #[]
  for x in xs do vals := vals.push (x, ← liftModel (NlModel.value x concrete))
  let cmp := fun (i j : Node × Node) =>
    let ci := i.2; let cj := j.2
    let cv : Int := if i.1 == j.1 then 0
      else if ci.isConst then (if cj.isConst then NlModel.compareValue ci cj absolute else 1)
      else if cj.isConst then -1 else 0
    if cv == 0 then o.lt i.1 j.1 else if reverse then cv > 0 else cv < 0
  return ((vals.toList.mergeSort fun a b => !cmp b a).toArray.map (·.1))

/-- `assignOrderIds`, of the abstract absolute values. -/
def assignOrderIds (vars : Array Node) : NlM (Array Node) := do
  let vars ← sortNlModel vars false true false
  let mut order : Std.HashMap Key Nat := {}
  let mut counter := 0
  let mut idx := 1
  let mut prev : Option Node := none
  for x in vars do
    let v ← absValue x
    if !v.isConst then continue
    if prev != some v then
      let mut go := true
      while go do
        go := false
        if idx < orderPoints.size then
          let vv ← absValue orderPoints[idx]!
          if NlModel.compareValue v vv true ≥ 0 then
            counter := counter + 1
            order := order.insert ⟨orderPoints[idx]!⟩ counter
            prev := some vv
            idx := idx + 1
            go := true
    if prev.isNone || NlModel.compareValue v prev.get! true != 0 then counter := counter + 1
    order := order.insert ⟨x⟩ counter
    prev := some v
  while idx < orderPoints.size do
    counter := counter + 1
    order := order.insert ⟨orderPoints[idx]!⟩ counter
    idx := idx + 1
  modify fun s => { s with orderVars := order }
  return vars

/-- `mkLit(a, b, k, isAbsolute=true)`. -/
def mkAbsLit (k : Kind) (a b : Node) : Node :=
  if k == .EQUAL then
    Node.orNode (Node.eqNode a b) (Node.eqNode a (Node.mkNode .NEG #[b]))
  else
    let za := zeroOf a
    let an := Node.mkNode .GEQ #[a, za]
    let bn := Node.mkNode .GEQ #[b, zeroOf b]
    let na := Node.mkNode .NEG #[a]
    let nb := Node.mkNode .NEG #[b]
    Node.mkNode .ITE #[an, Node.mkNode .ITE #[bn, Node.mkNode k #[a, b], Node.mkNode k #[a, nb]],
      Node.mkNode .ITE #[bn, Node.mkNode k #[na, b], Node.mkNode k #[na, nb]]]

/-- `mkAndNotifyAbsLit`: the types made equal, and the literal recorded. -/
def mkAndNotifyAbsLit (k : Kind) (a b : Node) : NlM Node := do
  let (a, b) :=
    if isRealTerm a != isRealTerm b then
      if !isRealTerm a then (castToReal a, b) else (a, castToReal b)
    else (a, b)
  let lit := mkAbsLit k a b
  modify fun s => { s with compareLits := s.compareLits.insert ⟨lit⟩ (k, a, b) }
  return lit

/-- An exponent map: factor ↦ count (`NodeMultiset`), in node order. -/
abbrev Multiset := Array (Node × Nat)

def msGet (m : Multiset) (v : Node) : Nat := MonomialDb.countIn m v
def msSet (o : NodeOrder) (m : Multiset) (v : Node) (k : Nat) : Multiset :=
  match m.findIdx? (·.1 == v) with
  | some i => m.set! i (v, k)
  | none =>
    let i := (m.findIdx? fun (w, _) => o.lt v w).getD m.size
    m.insertIdx! i (v, k)

/-- The comparisons inferred: status, `oa`, `ob` ↦ lemma (`CompareInferenceMap`). -/
abbrev CmpInfers := Array (Kind × Node × Node × Node)

/-- `compareMonomial` (the recursive one): show `|oa| (status) |ob|` from the
factors of `a` from `ai` and of `b` from `bi`, with the lemma if the model
disagrees; whether it applies. -/
partial def compareMonomialRec (oa a : Node) (ai : Nat) (aproc : Multiset)
    (ob b : Node) (bi : Nat) (bproc : Multiset) (status : Kind) (exp : Array Node) :
    StateT (Array Lemma × CmpInfers) NlM Bool := do
  let o := (← read).order
  let db := (← getThe NlState).mdb
  let vla := db.getVarList a
  let vlb := db.getVarList b
  if ai == vla.size && bi == vlb.size then
    let c ← liftModel (NlModel.compare oa ob false true)
    let modelStatus : Kind := if c < 0 then .LT else if c == 0 then .EQUAL else .GT
    if status != modelStatus then
      let mut exp := exp
      if status == .GT then
        for v in vla do exp := exp.push (Node.notNode (Node.eqNode v (zeroOf v)))
      let conc ← mkAndNotifyAbsLit status oa ob
      let clem := Node.mkNode .IMPLIES #[mkAnd exp, conc]
      modify fun (ls, ci) => (ls.push { id := "ARITH_NL_COMPARISON", lem := clem, info := .compare },
        ci.push (status, oa, ob, clem))
    return true
  let ov := (← getThe NlState).orderVars
  let ovo := (ov.get? ⟨one⟩).getD 0
  -- a's variable
  let mut avM : Option Node := none
  let mut aexp := 0
  let mut avo := 0
  if ai < vla.size then
    let v := vla[ai]!
    aexp := db.getExponent a v - msGet aproc v
    if aexp == 0 then
      return ← compareMonomialRec oa a (ai + 1) aproc ob b bi bproc status exp
    avM := some v
    avo := (ov.get? ⟨v⟩).getD 0
  let mut bvM : Option Node := none
  let mut bexp := 0
  let mut bvo := 0
  if bi < vlb.size then
    let v := vlb[bi]!
    bexp := db.getExponent b v - msGet bproc v
    if bexp == 0 then
      return ← compareMonomialRec oa a ai aproc ob b (bi + 1) bproc status exp
    bvM := some v
    bvo := (ov.get? ⟨v⟩).getD 0
  match avM, bvM with
  | none, some bv =>
    if bvo ≤ ovo then
      let k := if bvo == ovo then Kind.EQUAL else .GT
      let l ← mkAndNotifyAbsLit k (oneOf bv) bv
      return ← compareMonomialRec oa a ai aproc ob b (bi + 1) bproc (if bvo == ovo then status else .GT) (exp.push l)
    return false
  | some av, none =>
    if avo ≥ ovo then
      let k := if avo == ovo then Kind.EQUAL else .GT
      let l ← mkAndNotifyAbsLit k av (oneOf av)
      return ← compareMonomialRec oa a (ai + 1) aproc ob b bi bproc (if avo == ovo then status else .GT) (exp.push l)
    return false
  | some av, some bv =>
    if avo ≥ bvo then
      if bvo < ovo && avo ≥ ovo then
        let k := if avo == ovo then Kind.EQUAL else .GT
        let l ← mkAndNotifyAbsLit k av (oneOf av)
        return ← compareMonomialRec oa a (ai + 1) aproc ob b bi bproc (if avo == ovo then status else .GT) (exp.push l)
      let minExp := min aexp bexp
      let aproc' := msSet o aproc av (msGet aproc av + minExp)
      let bproc' := msSet o bproc bv (msGet bproc bv + minExp)
      let k := if avo == bvo then Kind.EQUAL else .GT
      let l ← mkAndNotifyAbsLit k av bv
      return ← compareMonomialRec oa a ai aproc' ob b bi bproc' (if avo == bvo then status else .GT) (exp.push l)
    if bvo ≤ ovo then
      let k := if bvo == ovo then Kind.EQUAL else .GT
      let l ← mkAndNotifyAbsLit k (oneOf bv) bv
      return ← compareMonomialRec oa a ai aproc ob b (bi + 1) bproc (if bvo == ovo then status else .GT) (exp.push l)
    return false
  | none, none => return false

/-- `compareMonomial`: both directions. -/
def compareMonomial (oa a : Node) (aproc : Multiset) (ob b : Node) (bproc : Multiset) :
    StateT (Array Lemma × CmpInfers) NlM Unit := do
  if ← compareMonomialRec oa a 0 aproc ob b 0 bproc .EQUAL #[] then return
  let _ ← compareMonomialRec ob b 0 bproc oa a 0 aproc .EQUAL #[]

/-- `setMonomialFactor`. -/
def setMonomialFactor (a b : Node) (common : Multiset) : NlM Unit := do
  if (← get).monoDiff.contains (⟨a⟩, ⟨b⟩) then return
  let d := (← get).mdb.remFactor a common
  modify fun s => { s with monoDiff := s.monoDiff.insert (⟨a⟩, ⟨b⟩) d }

/-- `cmp_holds`: `y` is reachable from `x` by the edges `adj` (for each node,
the nodes it is inferred greater than, in the order of the inferences, as
cvc5's map of maps). -/
partial def cmpHolds (adj : Std.HashMap Key (Array Node)) (x y : Node) (visited : Std.HashSet Key) :
    Bool × Std.HashSet Key :=
  if x == y then (true, visited)
  else if visited.contains ⟨x⟩ then (false, visited)
  else Id.run do
    let mut visited := visited.insert ⟨x⟩
    for z in adj.getD ⟨x⟩ #[] do
      let (r, v) := cmpHolds adj z y visited
      visited := v
      if r then return (true, visited)
    return (false, visited)

/-- The modes of `checkMagnitude`. -/
inductive MagMode where
  | one | variable | monomial
  deriving BEq

def checkMagnitude (mode : MagMode) : NlM Unit := do
  let o := (← read).order
  if mode == .one then
    let vs ← assignOrderIds (← get).msVars
    modify fun s => { s with msVars := vs }
    -- `sortVariablesByModel`
    for m in (← get).ms do
      let vl ← sortNlModel ((← get).mdb.getVarList m) false true true
      modify fun s => { s with mdb := { s.mdb with vlist := s.mdb.vlist.insert ⟨m⟩ vl } }
  let act : StateT (Array Lemma × CmpInfers) NlM Unit := do
    let ms := (← getThe NlState).ms
    for h : j in [0:ms.size] do
      let a := ms[j]
      let st ← getThe NlState
      if st.msProc.contains ⟨a⟩ || st.nconstFactor.contains ⟨a⟩ then continue
      match mode with
      | .one => compareMonomial a a #[] one one #[]
      | .variable =>
        let mea := st.mdb.getExp a
        for v in st.msVars do
          if !(← concValue v).isConst then continue
          if mea.any (·.1 == v) then
            let ap : Multiset := #[(v, 1)]
            let bp : Multiset := #[(v, 1)]
            setMonomialFactor a v ap
            setMonomialFactor v a bp
            compareMonomial a a ap v v bp
      | .monomial =>
        let mea := st.mdb.getExp a
        for h : k in [j+1:ms.size] do
          let b := ms[k]
          let st ← getThe NlState
          if st.msProc.contains ⟨b⟩ || st.nconstFactor.contains ⟨b⟩ then continue
          let meb := st.mdb.getExp b
          let mut ap : Multiset := #[]
          let mut bp : Multiset := #[]
          for (v, ea) in mea do
            let eb := MonomialDb.countIn meb v
            if eb > 0 then
              ap := msSet o ap v (min ea eb)
              bp := msSet o bp v (min ea eb)
          if !ap.isEmpty then
            setMonomialFactor a b ap
            setMonomialFactor b a bp
          compareMonomial a a ap b b bp
  let ((), (lemmas, infers)) ← act.run (#[], #[])
  -- redundant lemmas: `a > c` when `a > b` and `b > c` were inferred
  let sorted := infers.toList.mergeSort fun (k1, a1, b1, _) (k2, a2, b2, _) =>
    !(kindRank k2 < kindRank k1 || (k2 == k1 && (o.lt a2 a1 || (a2 == a1 && o.lt b2 b1))))
  let byStatus := sorted.toArray
  let mut redundant : Std.HashSet Key := {}
  -- the inferences of each kind, in order, and their edges (computed once)
  let mut byKind : Std.HashMap Kind (Array (Node × Node)) := {}
  for (k, a, b, _) in byStatus do
    byKind := byKind.alter k fun e => some ((e.getD #[]).push (a, b))
  let mut adjs : Std.HashMap Kind (Std.HashMap Key (Array Node)) := {}
  for (k, es) in byKind do
    let mut adj : Std.HashMap Key (Array Node) := {}
    for (a, b) in es do adj := adj.alter ⟨a⟩ fun e => some ((e.getD #[]).push b)
    adjs := adjs.insert k adj
  for (k, oa, ob, lem) in byStatus do
    let m := byKind.getD k #[]
    let adj := adjs.getD k {}
    for (oa', ob') in m do
      if oa' != oa || ob' == ob then continue
      let (r, _) := cmpHolds adj ob' ob {}
      if r then
        redundant := redundant.insert ⟨lem⟩
        break
  for l in lemmas do
    if !redundant.contains ⟨l.lem⟩ then addPending l

end Telos.Solver.Arith.Nl
