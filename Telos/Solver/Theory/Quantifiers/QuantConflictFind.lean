import Telos.Solver.Theory.Quantifiers.State

/-!
# Conflict-based instantiation

A port of cvc5's `QuantConflictFind` (`src/theory/quantifiers/
quant_conflict_find.cpp`), `cbqi-mode=prop-eq`: for each asserted quantified
formula, the matches of its body against the equality engine that make it
false (a conflicting instance, `QUANTIFIERS_INST_CBQI_CONFLICT`) or, failing
those, that propagate an equality (`QUANTIFIERS_INST_CBQI_PROP`).

The body is a tree of match generators (`MatchGen`), kept here as an array per
quantified formula (`QInfo.mgs`), with their static parts (built when the
formula is registered) apart from those of a round (`MGDyn`). cvc5's ordered
maps (`std::map` by node id or by index) are sorted arrays, so that their
iteration follows cvc5's.

This is the procedure with instantiation evaluation off (`ieval=off`): the
match is checked by the entailment checks of `isTConstraintSpurious`.
-/

namespace Telos.Solver.Quantifiers

/-! ## Sorted maps -/

/-- The value of `k` in a map sorted by key. -/
def amGet? [BEq α] (m : Array (α × β)) (k : α) : Option β := (m.find? (·.1 == k)).map (·.2)

/-- `m` with `k ↦ v`, kept sorted by `lt`. -/
def amSet [BEq α] (lt : α → α → Bool) (m : Array (α × β)) (k : α) (v : β) : Array (α × β) :=
  match m.findIdx? (·.1 == k) with
  | some i => m.set! i (k, v)
  | none =>
    let i := (m.findIdx? fun (k', _) => lt k k').getD m.size
    m.insertIdx! i (k, v)

def amErase [BEq α] (m : Array (α × β)) (k : α) : Array (α × β) := m.filter (·.1 != k)

def natLt (a b : Nat) : Bool := a < b

/-! ## Match generators -/

inductive MGType where
  | invalid | ground | pred | eq | var | boolVar | formula | tsym | tconstraint
  deriving BEq, Inhabited

/-- What a position of a term matched holds (the term itself is at 0): a variable
(`d_qni_var_num`), by number, or a ground term (`d_qni_gterm`). -/
inductive MatchArg where
  | var (v : Nat)
  | term (t : Node)
  deriving Inhabited

/-- The static part of a match generator. -/
structure MGStatic where
  type : MGType := .invalid
  n : Node := Node.mkTrue
  typeNot : Bool := false
  children : Array Nat := #[]
  /-- The children in the order in which they are matched (`d_children_order`). -/
  ordered : Array Nat := #[]
  args : Array MatchArg := #[]
  deriving Inhabited

/-- The part of a match generator of a round. -/
structure MGDyn where
  tgt : Bool := false
  childCounter : Int := -1
  useChildren : Bool := true
  /-- There is a match with no term to match (cvc5's `nullptr` in `d_qn`). -/
  ready : Bool := false
  /-- `d_qn`: the tries matched so far. -/
  qn : Array Trie := #[]
  /-- `d_qni`: the position in each trie's children. -/
  qni : Array Nat := #[]
  qniBound : Array (Nat × Nat) := #[]
  qniBoundCons : Array (Nat × Node) := #[]
  qniBoundConsVar : Array (Nat × Nat) := #[]
  binding : Bool := false
  /-- The value of a ground formula, if it has one (`d_ground_eval`). -/
  ground : Option Bool := none
  deriving Inhabited

/-- The static information of a quantified formula (`QuantInfo`). -/
structure QInfo where
  q : Node
  nvars : Nat
  vars : Array Node := #[]
  varNum : Std.HashMap Key Nat := {}
  varTypes : Array (Option TypeNode) := #[]
  extraVar : Array Node := #[]
  tsymVars : Array Nat := #[]
  /-- `d_var_mg`, by variable. -/
  varMg : Array (Option Nat) := #[]
  /-- `d_var_rel_dom`: by variable, by operator (in node order), the argument
  positions. -/
  varRelDom : Array (Array (Node × Array Nat)) := #[]
  mgs : Array MGStatic := #[]
  root : Nat := 0
  registered : Std.HashSet Key := {}
  deriving Inhabited

namespace QInfo

def isVar (qi : QInfo) (n : Node) : Bool := qi.varNum.contains ⟨n⟩
def getVarNum (qi : QInfo) (n : Node) : Option Nat := qi.varNum.get? ⟨n⟩
def numVars (qi : QInfo) : Nat := qi.vars.size
/-- The generator of the variable `v`. -/
def mgOf (qi : QInfo) (v : Nat) : Option Nat := (qi.varMg[v]?).join
def valid (qi : QInfo) : Bool := qi.mgs[qi.root]!.type != .invalid

end QInfo

/-- `isHandledUfTerm`. -/
def isHandledUfTerm (n : Node) : Bool := isAtomicTriggerKind n.getKind

/-- `QuantPhaseReq::getPolarity`. -/
def getPolarity (n : Node) (child : Nat) (hasPol pol : Bool) : Bool × Bool :=
  match n.getKind with
  | .AND | .OR => (hasPol, pol)
  | .IMPLIES => (hasPol, if child == 0 then !pol else pol)
  | .NOT => (hasPol, !pol)
  | .ITE => (child != 0 && hasPol, pol)
  | .FORALL => (child == 1 && hasPol, pol)
  | _ => (false, false)

/-- `QuantPhaseReq::getEntailPolarity`. -/
def getEntailPolarity (n : Node) (child : Nat) (hasPol pol : Bool) : Bool × Bool :=
  match n.getKind with
  | .AND | .OR => (hasPol && pol != (n.getKind == .OR), pol)
  | .IMPLIES => (hasPol && !pol, if child == 0 then !pol else pol)
  | .NOT => (hasPol, !pol)
  | _ => (false, false)

/-! ### Building the information of a formula -/

abbrev BM := StateT QInfo M

def addVar (n : Node) : BM Unit :=
  modify fun qi => { qi with varNum := qi.varNum.insert ⟨n⟩ qi.vars.size, vars := qi.vars.push n,
                             varTypes := qi.varTypes.push n.typeHint }

mutual
  /-- `QuantInfo::registerNode`. -/
  partial def registerNode (n : Node) (hasPol pol : Bool) (beneathQuant : Bool := false) : BM Unit := do
    if (← get).registered.contains ⟨n⟩ then return
    modify fun qi => { qi with registered := qi.registered.insert ⟨n⟩ }
    let cs := n.getChildren
    if n.getKind == .FORALL then return ← registerNode cs[1]! hasPol pol true
    if !isBoolConnectiveTerm n then
      if hasBoundVar n then
        if n.getKind == .EQUAL then
          for c in cs do flatten c beneathQuant
        else if isHandledUfTerm n then flatten n beneathQuant
        else if n.getKind == .ITE then
          flatten cs[1]! beneathQuant
          flatten cs[2]! beneathQuant
          registerNode cs[0]! false pol beneathQuant
    else
      for i in [0:cs.size] do
        let (hp, p) := getPolarity n i hasPol pol
        registerNode cs[i]! hp p beneathQuant

  /-- `QuantInfo::flatten`. -/
  partial def flatten (n : Node) (beneathQuant : Bool) : BM Unit := do
    if !hasBoundVar n || (← get).isVar n then return
    addVar n
    if n.getKind == .ITE then registerNode n false false
    else if let .boundVar .. := n then modify fun qi => { qi with extraVar := qi.extraVar.push n }
    else for c in n.getChildren do flatten c beneathQuant
end

/-- Add a match generator; its index. -/
def pushMg (m : MGStatic) : BM Nat :=
  modifyGet fun qi => (qi.mgs.size, { qi with mgs := qi.mgs.push m })

/-- The `MatchGen` constructor: its index. -/
partial def mkMatchGen (n : Node) (isVarGen : Bool) : BM Nat := do
  let qi ← get
  if isVarGen then
    if n.getKind == .ITE then return ← pushMg { type := .invalid, n }
    let vn := (qi.getVarNum n).get!
    let args := n.getChildren.map fun c => match qi.getVarNum c with
      | some v => MatchArg.var v
      | none => .term c
    return ← pushMg { type := if isHandledUfTerm n then .var else .tsym, n, args := #[.var vn] ++ args }
  if !hasBoundVar n then return ← pushMg { type := .ground, n }
  let (d, tnot) := match n with
    | .app (.kind .NOT) #[a] => (a, true)
    | _ => (n, false)
  if isBoolConnectiveTerm d then
    let cs := d.getChildren
    let mut kids : Array Nat := #[]
    let mut ok := true
    for i in [0:cs.size] do
      if d.getKind != .FORALL || i == 1 then
        let c ← mkMatchGen cs[i]! false
        if (← get).mgs[c]!.type == .invalid then ok := false; break
        kids := kids.push c
    if !ok then return ← pushMg { type := .invalid, n := d, typeNot := tnot }
    return ← pushMg { type := .formula, n := d, typeNot := tnot, children := kids }
  if isHandledUfTerm d then return ← pushMg { type := .pred, n := d, typeNot := tnot }
  if let .boundVar .. := d then return ← pushMg { type := .boolVar, n := d, typeNot := tnot }
  if d.getKind == .EQUAL then
    return ← pushMg { type := .eq, n := d, typeNot := tnot }
  pushMg { type := .invalid, n := d, typeNot := tnot }

/-- `collectBoundVar`. -/
partial def collectBoundVar (qi : QInfo) (n : Node) (acc : Array Nat) (visited : Std.HashSet Key) :
    Array Nat × Std.HashSet Key :=
  if visited.contains ⟨n⟩ then (acc, visited) else
  let visited := visited.insert ⟨n⟩
  let acc := match qi.getVarNum n with
    | some v => if acc.contains v then acc else acc.push v
    | none => acc
  n.getChildren.foldl (fun (acc, vis) c => collectBoundVar qi c acc vis) (acc, visited)

/-- `determineVariableOrder` of the generator `g`. -/
partial def determineVariableOrder (g : Nat) (bvars : Array Nat) : BM (Array Nat) := do
  let qi ← get
  let m := qi.mgs[g]!
  let isComm := m.type == .formula && (m.n.getKind == .OR || m.n.getKind == .AND || m.n.getKind == .EQUAL)
  let mut bvars := bvars
  let mut order : Array Nat := #[]
  if isComm then
    let nc := m.children.size
    let cvars : Array (Array Nat) := m.children.map fun c => (collectBoundVar qi qi.mgs[c]!.n #[] {}).1
    let mut vuCount : Array Int := cvars.map fun cv => (cv.filter (!bvars.contains ·)).size
    let mut assigned : Array Bool := Array.replicate nc false
    while order.size != nc do
      let mut minScore : Int := -1
      let mut minIdx : Nat := 0
      for i in [0:nc] do
        if !assigned[i]! then
          let score := vuCount[i]!
          if minScore == -1 || score < minScore then
            minScore := score
            minIdx := i
      order := order.push minIdx
      assigned := assigned.set! minIdx true
      bvars ← determineVariableOrder m.children[minIdx]! bvars
      if vuCount[minIdx]! > 0 then
        for v in cvars[minIdx]! do
          if !bvars.contains v then
            for j in [0:nc] do
              if cvars[j]!.contains v then vuCount := vuCount.set! j (vuCount[j]! - 1)
            bvars := bvars.push v
  else
    for i in [0:m.children.size] do
      order := order.push i
      bvars ← determineVariableOrder m.children[i]! bvars
      for v in (collectBoundVar qi qi.mgs[m.children[i]!]!.n #[] {}).1 do
        if !bvars.contains v then bvars := bvars.push v
  modify fun qi => { qi with mgs := qi.mgs.modify g fun m => { m with ordered := order.map (m.children[·]!) } }
  return bvars

/-- `getPropagateVars`, and the formulas of each operator
(`d_func_rel_dom`). -/
partial def getPropagateVars (n : Node) (pol : Bool) (vars : Array Node) (visited : Std.HashSet Key) :
    BM (Array Node × Std.HashSet Key) := do
  if visited.contains ⟨n⟩ then return (vars, visited)
  let mut visited := visited.insert ⟨n⟩
  let mut vars := vars
  let mut recur := true
  if (← get).isVar n then
    vars := vars.push n
  else if isBoolConnectiveTerm n then
    recur := (getEntailPolarity n 0 true pol).1
  if recur then
    for c in n.getChildren do
      (vars, visited) ← getPropagateVars c pol vars visited
  return (vars, visited)

/-- The information of `q` (the `QuantInfo` constructor), and the operators
of its propagating variables (for `d_func_rel_dom`). -/
def mkQInfo (q : Node) : M (QInfo × Array Node) := do
  let vs := quantVars q
  let qi : QInfo := { q, nvars := vs.size }
  let act : BM (Array Node) := do
    for v in vs do addVar v
    let body := quantBody q
    registerNode body true true
    let root ← mkMatchGen body false
    modify fun qi => { qi with root }
    modify fun qi => { qi with varMg := Array.replicate qi.vars.size none, varRelDom := Array.replicate qi.vars.size #[] }
    if (← get).valid then
      let nv := (← get).vars.size
      for j in [vs.size:nv] do
        let v := (← get).vars[j]!
        if let .boundVar .. := v then continue
        let isTsym := !isHandledUfTerm v && v.getKind != .ITE
        if isTsym then
          modify fun qi => { qi with tsymVars := qi.tsymVars.push j }
          -- (no t-constraints: the formula is not handled)
          modify fun qi => { qi with mgs := qi.mgs.modify qi.root fun m => { m with type := .invalid, children := #[] } }
          break
        let g ← mkMatchGen v true
        if (← get).mgs[g]!.type == .invalid then
          modify fun qi => { qi with mgs := qi.mgs.modify qi.root fun m => { m with type := .invalid, children := #[] } }
          break
        modify fun qi => { qi with varMg := qi.varMg.set! j (some g) }
        let _ ← determineVariableOrder g #[]
      if (← get).valid then
        let _ ← determineVariableOrder (← get).root #[]
    if !(← get).valid then return #[]
    let (pvars, _) ← getPropagateVars body false #[] {}
    let mut fops : Array Node := #[]
    for v in pvars do
      let some f ← (getMatchOperator v : M _) | continue
      fops := fops.push f
      let cs := v.getChildren
      for k in [0:cs.size] do
        if let some vn := (← get).getVarNum cs[k]! then
          let c ← read
          modify fun qi =>
            let byOp := qi.varRelDom[vn]!
            let ks := (amGet? byOp f).getD #[]
            let ks := if ks.contains k then ks else ks.push k
            { qi with varRelDom := qi.varRelDom.set! vn (amSet c.lt byOp f ks) }
    return fops
  let (fops, qi) ← act.run qi
  return (qi, fops)

/-! ### Matching -/

/-- The dynamic information of a formula in a round. -/
structure QDyn where
  match_ : Array (Option Node)
  matchTerm : Array (Option Node)
  /-- The bound variables with a value (`d_vars_set`), and how many. -/
  isSet : Array Bool
  numSet : Nat := 0
  currVarDeq : Array (Nat × Array (Node × Nat)) := #[]
  mg : Array MGDyn
  unassigned : Array Nat := #[]
  unassignedTn : Array (Option TypeNode) := #[]
  unassignedNvar : Nat := 0
  unaIndex : Nat := 0
  unaEqcCount : Array Int := #[]
  deriving Inhabited

/-- What a round of matching sees: the formula, the classes by type, and the
effort. -/
structure QEnv where
  qi : QInfo
  eqcs : Std.HashMap (Option TypeNode) (Array Node)
  conflictEffort : Bool

structure QSt where
  d : QDyn
  /-- `d_irr_func` found in this formula. -/
  irrFunc : Array Node := #[]

abbrev QM := ReaderT QEnv (StateT QSt M)

@[inline] def qi : QM QInfo := return (← read).qi
@[inline] def dyn : QM QDyn := return (← get).d
@[inline] def modD (f : QDyn → QDyn) : QM Unit := modify fun s => { s with d := f s.d }
@[inline] def mgS (g : Nat) : QM MGStatic := return (← qi).mgs[g]!
@[inline] def mgD (g : Nat) : QM MGDyn := return (← dyn).mg[g]!
/-- Apply `f` to the match generator `g`. (Neither inlined nor specialized, so that
the generator is changed in place: with `f` inlined, Lean's code tests whether the
generator is shared before it takes it out of the array, and always copies it.) -/
@[noinline, nospecialize] def QDyn.modMg (g : Nat) (f : MGDyn → MGDyn) (d : QDyn) : QDyn :=
  { d with mg := d.mg.modify g f }
@[inline] def modMg (g : Nat) (f : MGDyn → MGDyn) : QM Unit := modD (·.modMg g f)
@[inline] def ctx : QM Ctx := liftM (read : M Ctx)
@[inline] def lt : QM (Node → Node → Bool) := return (← ctx).lt

@[inline] def getVar (v : Nat) : QM Node := return (← qi).vars[v]!

/-- `getCurrentRepVar`. -/
partial def getCurrentRepVar (v : Nat) : QM Nat := do
  match (← dyn).match_[v]! with
  | some m =>
    match (← qi).getVarNum m with
    | some w => getCurrentRepVar w
    | none => return v
  | none => return v

/-- `getCurrentValue`. -/
partial def getCurrentValue (n : Node) : QM Node := do
  match (← qi).getVarNum n with
  | none => return n
  | some v =>
    match (← dyn).match_[v]! with
    | none => return n
    | some m => getCurrentValue m

/-- `getCurrentExpValue`. -/
def getCurrentExpValue (n : Node) : QM Node := do
  match (← qi).getVarNum n with
  | none => return n
  | some v =>
    match (← dyn).match_[v]! with
    | none => return n
    | some m =>
      match (← dyn).matchTerm[v]! with
      | none => getCurrentValue m
      | some mt => return mt

/-- `getCurrentCanBeEqual`. -/
def getCurrentCanBeEqual (v : Nat) (n : Node) (chDiseq : Bool := false) : QM Bool := do
  let some deqs := amGet? (← dyn).currVarDeq v | return true
  for (dn, _) in deqs do
    let cv ← getCurrentValue dn
    if cv == n then return false
    if chDiseq && !(← qi).isVar n && !(← qi).isVar cv then
      if !(← ctx).areDisequal n cv then return false
  return true

/-- `setMatch`. -/
def setMatch (v : Nat) (n : Node) (isGroundRep isGround : Bool) : QM Bool := do
  if !(← getCurrentCanBeEqual v n) then return false
  if isGroundRep then
    for (f, ks) in (← qi).varRelDom[v]! do
      for k in ks do
        if !(← (inRelevantDomain f k n : M _)) then return false
  let vv ← getVar v
  if isGround then
    if let .boundVar .. := vv then
      if !(← dyn).isSet[v]! then
        modD fun d => { d with isSet := d.isSet.set! v true, numSet := d.numSet + 1 }
  modD fun d => { d with match_ := d.match_.set! v (some n) }
  return true

/-- `unsetMatch`. -/
def unsetMatch (v : Nat) : QM Unit := do
  if (← dyn).isSet[v]! then
    modD fun d => { d with isSet := d.isSet.set! v false, numSet := d.numSet - 1 }
  modD fun d => { d with match_ := d.match_.set! v none }

/-- `addConstraint` (the internal form). -/
partial def addConstraintI (v : Nat) (n : Node) (vn : Option Nat) (polarity doRemove : Bool) : QM Int := do
  let l ← lt
  if polarity then
    if vn == some v then return 0
    if doRemove then
      if let some w := vn then
        if (← dyn).match_[w]! == some (← getVar v) then
          return ← addConstraintI w (← getVar v) (some v) true true
        else
          if let some deqs := amGet? (← dyn).currVarDeq w then
            let deqs := deqs.filter (·.2 != v)
            modD fun d => { d with currVarDeq := amSet natLt d.currVarDeq w deqs }
      unsetMatch v
      return 1
    let mut n := n
    let mut isGround := false
    match vn with
    | some w =>
      if (← dyn).match_[v]!.isNone then
        let alreadySet := (← dyn).match_[w]!.isSome
        if let some deqs := amGet? (← dyn).currVarDeq v then
          let mut cvd := (amGet? (← dyn).currVarDeq w).getD #[]
          for (dn, _) in deqs do
            let dv ← getCurrentValue dn
            if !alreadySet then
              if (amGet? cvd dv).isNone then cvd := amSet l cvd dv v
            else if (← dyn).match_[w]! == some dv then
              return -1
          if !alreadySet then
            modD fun d => { d with currVarDeq := amSet natLt d.currVarDeq w cvd }
        if alreadySet then n ← getCurrentValue n
      else
        if (← dyn).match_[w]!.isNone then
          return ← addConstraintI w (← getVar v) (some v) true false
        return if (← dyn).match_[v]! == (← dyn).match_[w]! then 0 else -1
    | none =>
      if (← dyn).match_[v]!.isNone then isGround := true
      else return if (← dyn).match_[v]! == some n then 0 else -1
    return if ← setMatch v n false isGround then 1 else -1
  else
    if vn == some v then return -1
    if doRemove then
      let deqs := ((amGet? (← dyn).currVarDeq v).getD #[])
      modD fun d => { d with currVarDeq := amSet natLt d.currVarDeq v (amErase deqs n) }
      return 1
    let deqs := (amGet? (← dyn).currVarDeq v).getD #[]
    if (amGet? deqs n).isNone then
      if let some m := (← dyn).match_[v]! then
        let nv ← getCurrentValue n
        if nv == m then return -1
      modD fun d => { d with currVarDeq := amSet natLt d.currVarDeq v (amSet l deqs n v) }
      return 1
    return 0

/-- `isConstrainedVar`. -/
def isConstrainedVar (v : Nat) : QM Bool := do
  let d ← dyn
  if let some deqs := amGet? d.currVarDeq v then
    if !deqs.isEmpty then return true
  let vv ← getVar v
  if d.match_.any (· == some vv) then return true
  return d.currVarDeq.any fun (_, deqs) => deqs.any (·.1 == vv)

/-! #### Match generators in a round -/

/-- `MatchGen::reset_round`. -/
partial def mgResetRound (g : Nat) : QM Bool := do
  for c in (← mgS g).children do
    if !(← mgResetRound c) then return false
  let s ← mgS g
  if s.type == .ground then
    for pol in [true, false] do
      if ← (isEntailed s.n {} false pol : M _) then modMg g fun m => { m with ground := some pol }
  else if s.type == .eq then
    -- (for the terms that this indexes: their values are not used)
    for d in s.n.getChildren do
      if !hasBoundVar d then let _ ← (getEntailedTerm d {} false : M _)
  modMg g fun m => { m with qniBoundCons := #[], qniBoundConsVar := #[], qniBound := #[] }
  return true

mutual
  /-- `MatchGen::reset`. -/
  partial def mgReset (g : Nat) (tgt : Bool) : QM Unit := do
    let s ← mgS g
    let t := if s.typeNot then !tgt else tgt
    modMg g fun m => { m with tgt := t, ready := false, qn := #[], qni := #[], qniBound := #[],
                              childCounter := -1, useChildren := true, binding := false }
    let q ← qi
    let c ← ctx
    let complete := (← dyn).numSet == q.nvars + q.extraVar.size
    if s.type == .invalid then
      modMg g fun m => { m with useChildren := false }
    else if s.type == .ground then
      modMg g fun m => { m with useChildren := false, childCounter := if m.ground == some t then 0 else -1 }
    else if complete then
      modMg g fun m => { m with useChildren := false, childCounter := 0 }
    else if s.type == .boolVar then
      let n ← getCurrentValue s.n
      match q.getVarNum n with
      | none =>
        if ← (isEntailed n {} false t : M _) then modMg g fun m => { m with childCounter := 0 }
      | some vnn =>
        let vn ← getCurrentRepVar vnn
        modMg g fun m => { m with qniBound := amSet natLt m.qniBound 0 vn }
        let _ ← setMatch vn (Node.mkBool t) false true
        modMg g fun m => { m with childCounter := 0 }
      modMg g fun m => { m with ready := m.childCounter == 0 }
    else if s.type == .var then
      let some f ← (getMatchOperator s.n : M _) | pure ()
      let trie ← (computeUfEqcTerms f : M _)
      if trie.data.isEmpty then
        modify fun st => { st with irrFunc := st.irrFunc.push f }
      else modMg g fun m => { m with qn := #[trie] }
    else if s.type == .tsym || s.type == .tconstraint then
      for i in [0:s.args.size] do
        let .var v := s.args[i]! | continue
        let rv ← getCurrentRepVar v
        if (← dyn).match_[rv]!.isNone then modMg g fun m => { m with qniBound := amSet natLt m.qniBound i rv }
      modMg g fun m => { m with ready := true }
    else if s.type == .pred || s.type == .eq then
      let mut nn : Array Node := #[]
      let mut vn : Array (Option Nat) := #[]
      let mut t' := t
      if s.type == .pred then
        let n0 ← getCurrentValue s.n
        nn := #[n0, Node.mkBool t]
        let v0 ← match q.getVarNum n0 with
          | some w => some <$> getCurrentRepVar w
          | none => pure none
        vn := #[v0, none]
        t' := true
        modMg g fun m => { m with tgt := true }
      else
        let cs := s.n.getChildren
        for i in [0, 1] do
          let ni ← getCurrentValue cs[i]!
          nn := nn.push ni
          vn := vn.push (← match q.getVarNum ni with
            | some w => some <$> getCurrentRepVar w
            | none => pure none)
      let mut success := false
      if vn[0]!.isNone && vn[1]!.isNone then
        if t' then success := nn[0]! == nn[1]!
        else if (← read).conflictEffort then success := c.areDisequal nn[0]! nn[1]!
        else success := nn[0]! != nn[1]!
      else
        if vn[1]!.isSome && vn[0]!.isNone then
          nn := #[nn[1]!, nn[0]!]
          vn := #[vn[1]!, none]
        let addc ← addConstraintI vn[0]!.get! nn[1]! vn[1]! t' false
        success := addc != -1
        if addc == 1 then
          for i in [0, 1] do
            if let some w := vn[i]! then
              modMg g fun m => { m with qniBound := amSet natLt m.qniBound w w }
          modMg g fun m => { m with qniBoundCons := amSet natLt m.qniBoundCons vn[0]!.get! nn[1]!,
                                    qniBoundConsVar := match vn[1]! with
                                      | some w => amSet natLt m.qniBoundConsVar vn[0]!.get! w
                                      | none => m.qniBoundConsVar }
      if success then modMg g fun m => { m with ready := true }
    else
      -- a formula
      if s.children.isEmpty then modMg g fun m => { m with ready := true }
      else if t && s.n.getKind == .FORALL then pure ()
      else if s.n.getKind == .FORALL && (← read).conflictEffort then pure ()
      else
        modMg g fun m => { m with childCounter := 0 }
        mgReset (← getChild g 0) t

  /-- The child at position `i` of the order. -/
  partial def getChild (g : Nat) (i : Nat) : QM Nat := return (← mgS g).ordered[i]!
end

/-- The loop of `MatchGen::doMatching`: the next match of the arguments `args` in
the tries `qn`, at the positions `qni`, with the variables `bound` by it. -/
partial def matchArgs (args : Array MatchArg) (qn : Array Trie) (qni : Array Nat) (bound : Array (Nat × Nat)) :
    QM (Array Trie × Array Nat × Array (Nat × Nat)) := do
  -- go on unless there is no match, or all the arguments match
  let next (qn : Array Trie) (qni : Array Nat) (bound : Array (Nat × Nat)) (invalid : Bool) :=
    if !qn.isEmpty && qni.size != args.size || invalid then matchArgs args qn qni bound
    else return (qn, qni, bound)
  if qn.size == qni.size + 1 then
    -- the first match of the next argument
    let index := qni.size
    let tr := qn[index]!
    let val ← match args[index]! with
      | .term t => pure (Sum.inr t)
      | .var v =>
        let repVar ← getCurrentRepVar v
        pure <| match (← dyn).match_[repVar]! with
          | some mv => .inr mv
          | none => .inl repVar
    match val with
    | .inl v =>
      let bound := amSet natLt bound index v
      if h : 0 < tr.data.size then
        let (k, sub) := tr.data[0]
        let qni := qni.push 0
        if k.typeHint == (← qi).varTypes[v]! && (← setMatch v k true true) then
          next (if qn.size < args.size then qn.push sub else qn) qni bound false
        else next qn qni bound true
      else next qn.pop qni bound false
    | .inr t =>
      if let some i := Trie.index? (← lt) tr.data ((← ctx).rep t) then
        next (if qn.size < args.size then qn.push tr.data[i]!.2 else qn) (qni.push i) bound false
      else next qn.pop qni bound false
  else
    -- the next match of the last argument
    let index := qni.size - 1
    match amGet? bound index with
    | some v =>
      let i := qni[index]! + 1
      let tr := qn[index]!
      if h : i < tr.data.size then
        let (k, sub) := tr.data[i]
        let qni := qni.set! index i
        if ← setMatch v k true true then next (if qn.size < args.size then qn.push sub else qn) qni bound false
        else next qn qni bound true
      else
        unsetMatch v
        modD fun d => { d with matchTerm := d.matchTerm.set! v none }
        next qn.pop qni.pop bound false
    | none => next qn.pop qni.pop bound false

/-- `MatchGen::doMatching`. -/
def doMatching (g : Nat) : QM Bool := do
  let m ← mgD g
  if m.ready then
    modMg g fun m => { m with ready := false }
    return true
  if m.qn.isEmpty then return false
  let args := (← mgS g).args
  let (qn, qni, bound) := (m.qn, m.qni, m.qniBound)
  -- (taken out of the generator, so that they are updated in place)
  modMg g fun m => { m with qn := #[], qni := #[], qniBound := #[] }
  let (qn, qni, bound) ← matchArgs args qn qni bound
  let found := !qn.isEmpty
  if found then
    -- the term matched
    let t := (qn.back!.data[qni.back!]!.2).data[0]!.1
    if let some (MatchArg.var v) := args[0]? then
      modD fun d => { d with matchTerm := d.matchTerm.set! v (some t) }
    let cs := t.getChildren
    for (i, v) in bound do
      if i > 0 then modD fun d => { d with matchTerm := d.matchTerm.set! v (some cs[i - 1]!) }
  modMg g fun m => { m with qn, qni, qniBound := bound }
  return found

mutual
  /-- `MatchGen::getNextMatch`. -/
  partial def getNextMatch (g : Nat) : QM Bool := do
    let m ← mgD g
    if !m.useChildren then
      if m.childCounter != 0 then return false
      modMg g fun m => { m with childCounter := -1 }
      return true
    match (← mgS g).type with
    | .var | .eq | .pred | .boolVar | .tconstraint | .tsym => nextBinding g
    | .formula => nextFormula g m.tgt
    | _ => return false

  /-- The next match of a generator that binds variables: it matches a term or a
  constraint, and then the terms of the variables bound, by their generators. -/
  partial def nextBinding (g : Nat) : QM Bool := do
    let m ← mgD g
    let bound := m.qniBound
    let found ← if m.binding then backFrom bound bound.size else do
      if ← doMatching g then bindFrom (← mgD g).qniBound 0 true
      else
        -- no match is left
        let type := (← mgS g).type
        if type == .eq || type == .pred then
          let m ← mgD g
          for (v, cn) in m.qniBoundCons do
            let _ ← addConstraintI v cn (amGet? m.qniBoundConsVar v) m.tgt true
          modMg g fun m => { m with qniBoundCons := #[], qniBoundConsVar := #[], qniBound := #[] }
        else
          for (_, v) in (← mgD g).qniBound do
            unsetMatch v
            modD fun d => { d with matchTerm := d.matchTerm.set! v none }
          modMg g fun m => { m with qniBound := #[] }
        return false
    modMg g fun m => { m with binding := found && !m.qniBound.isEmpty }
    if found then return true else nextBinding g

  /-- Match the terms of the variables of `bound` from position `i` on, of which
  that at `i` is new (`reset`) or has its next match. -/
  partial def bindFrom (bound : Array (Nat × Nat)) (i : Nat) (reset : Bool) : QM Bool := do
    if h : i < bound.size then
      let (k, v) := bound[i]
      let gen := (← qi).mgOf v
      match if k == 0 then none else gen with
      | none => bindFrom bound (i + 1) true
      | some gm =>
        if reset then mgReset gm true
        if ← getNextMatch gm then bindFrom bound (i + 1) true else backFrom bound i
    else return true

  /-- Go back to the last variable of `bound` before `i` that has a term to match. -/
  partial def backFrom (bound : Array (Nat × Nat)) (i : Nat) : QM Bool := do
    if i == 0 then return false
    let (k, v) := bound[i - 1]!
    if k == 0 || ((← qi).mgOf v).isNone then backFrom bound (i - 1) else bindFrom bound (i - 1) false

  /-- The next match of a formula with the value `tgt`, from its children's. -/
  partial def nextFormula (g : Nat) (tgt : Bool) : QM Bool := do
    let cc := (← mgD g).childCounter
    if cc < 0 then return false
    let s ← mgS g
    let child (i : Nat) : Nat := s.ordered[i]!
    -- go on with the child counter `i`, where the child `c` starts, for `t`
    let goto (i : Int) (c : Nat) (t : Bool) : QM Bool := do
      modMg g fun m => { m with childCounter := i }
      mgReset (child c) t
      nextFormula g tgt
    let back (i : Int) : QM Bool := do
      modMg g fun m => { m with childCounter := i }
      nextFormula g tgt
    let i := cc.toNat
    match s.n.getKind with
    | .OR | .AND =>
      let found ← getNextMatch (child i)
      if (s.n.getKind == .AND) == tgt then
        -- a match of all children
        if !found then back (cc - 1)
        else if i + 1 < s.children.size then goto (cc + 1) (i + 1) tgt
        else return true
      else if found then return true
      else if i + 1 < s.children.size then goto (cc + 1) (i + 1) tgt
      else back (-1)
    | .EQUAL =>
      -- 0, 1: the first child true (`tgt`); 2, 3: false
      if i % 2 == 1 then
        if ← getNextMatch (child 1) then return true else back (cc - 1)
      else if ← getNextMatch (child 0) then goto (cc + 1) 1 (i == 0)
      else if i == 0 then goto 2 0 !tgt
      else back (-1)
    | .ITE =>
      -- 0, 1: the condition and its branch; 2, 3: its negation; 4, 5: both branches
      let branch := if i / 2 == 2 then 2 else if tgt == (i / 2 == 0) then 1 else 2
      if i % 2 == 1 then
        if ← getNextMatch (child branch) then return true else back (cc - 1)
      else if ← getNextMatch (child (if i == 4 then 1 else 0)) then goto (cc + 1) branch tgt
      else if i == 4 then back (-1)
      else goto (cc + 2) (if i == 0 then 0 else 1) (if i == 0 then !tgt else tgt)
    | .FORALL => if ← getNextMatch (child i) then return true else back (-1)
    | _ => back (-1)
end

/-- `isMatchSpurious`. -/
def isMatchSpurious : QM Bool := do
  if (← dyn).currVarDeq.isEmpty then return false
  let ce := (← read).conflictEffort
  for i in [0:(← qi).numVars] do
    if let some m := (← dyn).match_[i]! then
      if !(← getCurrentCanBeEqual i m ce) then return true
  return false

/-- `revertMatch`. -/
def revertMatch (assigned : Array Nat) : QM Unit := do
  for a in assigned do unsetMatch a

/-- `completeMatch` (no symbolic variables: the formula is not handled if it
has some). -/
partial def completeMatch (assigned : Array Nat) : QM (Bool × Array Nat) := do
  let q ← qi
  if (← dyn).numSet == q.nvars + q.extraVar.size then return (true, assigned)
  let mut assigned := assigned
  -- the unassigned variables: those with a generator first
  let mut ua : Array Nat := #[]
  let mut ub : Array Nat := #[]
  for i in [0:q.numVars] do
    if (← dyn).match_[i]!.isNone then
      if (q.mgOf i).isSome then ua := ua.push i else ub := ub.push i
      assigned := assigned.push i
  let un := ua ++ ub
  modD fun d => { d with unassigned := un, unassignedTn := un.map fun v => q.varTypes[v]!,
                         unassignedNvar := ua.size, unaEqcCount := #[], unaIndex := 0 }
  let mut success := true
  let mut doFail := false
  if !un.isEmpty then
    repeat
      let mut invalidMatch := false
      repeat
        let d ← dyn
        if !((success && d.unaIndex < d.unassigned.size) || invalidMatch || doFail) then break
        invalidMatch := false
        if !doFail && d.unaIndex == d.unaEqcCount.size then
          if d.unaIndex < d.unassignedNvar then
            let v := d.unassigned[d.unaIndex]!
            if !(← isConstrainedVar v) then
              modD fun d => { d with unaEqcCount := d.unaEqcCount.push (-1) }
            else
              mgReset (q.mgOf v).get! true
              modD fun d => { d with unaEqcCount := d.unaEqcCount.push 0 }
          else
            modD fun d => { d with unaEqcCount := d.unaEqcCount.push 0 }
        else
          let mut failed := false
          if !doFail then
            if d.unaIndex < d.unassignedNvar then
              let v := d.unassigned[d.unaIndex]!
              if !(← isConstrainedVar v) then
                modD fun d => { d with unaIndex := d.unaIndex + 1 }
              else if ← getNextMatch (q.mgOf v).get! then
                modD fun d => { d with unaIndex := d.unaIndex + 1 }
              else failed := true
            else
              let eqcs := ((← read).eqcs.get? d.unassignedTn[d.unaIndex]!).getD #[]
              let ci := d.unaEqcCount[d.unaIndex]!
              if ci < (eqcs.size : Int) then
                modD fun d => { d with unaEqcCount := d.unaEqcCount.set! d.unaIndex (ci + 1) }
                let v := d.unassigned[d.unaIndex]!
                if ← setMatch v eqcs[ci.toNat]! true true then
                  modD fun d => { d with matchTerm := d.matchTerm.set! v none, unaIndex := d.unaIndex + 1 }
                else invalidMatch := true
              else failed := true
          if doFail || failed then
            repeat
              if !doFail then
                modD fun d => { d with unaEqcCount := d.unaEqcCount.pop }
              else doFail := false
              if (← dyn).unaIndex == 0 then
                success := false
                break
              modD fun d => { d with unaIndex := d.unaIndex - 1 }
              let d ← dyn
              if d.unaEqcCount[d.unaIndex]! != -1 then break
      if success then doFail := true
      if !(success && (← isMatchSpurious)) then break
  if success then return (true, assigned)
  revertMatch assigned
  return (false, #[])

/-- `getMatch`. -/
def getMatch : QM (Array Node) := do
  let mut terms := #[]
  for i in [0:(← qi).nvars] do
    let rv ← getCurrentRepVar i
    let d ← dyn
    terms := terms.push ((d.matchTerm[rv]!.orElse fun _ => d.match_[rv]!).getD Node.mkTrue)
  return terms

/-- `isTConstraintSpurious`, without instantiation evaluation: the instance is
entailed false (conflict), or does not evaluate to `true` (propagation). -/
def isTConstraintSpurious (terms : Array Node) : QM Bool := do
  let q ← qi
  let mut subs : Subs := {}
  for i in [0:terms.size] do subs := subs.insert ⟨(quantVars q.q)[i]!⟩ terms[i]!
  for v in q.extraVar do subs := subs.insert ⟨v⟩ (← getCurrentExpValue v)
  if (← read).conflictEffort then
    if !(← (isEntailed (quantBody q.q) subs false false : M _)) then return true
  else
    let ev ← (evaluateTerm (quantBody q.q) subs false true : M _)
    match ev with
    | none => return true
    | some e => if e == Node.mkTrue then return true
  return false

end Telos.Solver.Quantifiers
