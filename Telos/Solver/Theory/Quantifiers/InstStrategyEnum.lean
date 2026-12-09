import Telos.Solver.Theory.Quantifiers.Instantiate
import Telos.Solver.Theory.Arith.Nl.Basic

/-!
# Enumerative instantiation

cvc5's `InstStrategyEnum` (`--enum-inst`, `--full-saturate-quant`;
`src/theory/quantifiers/inst_strategy_enumerative.cpp`): at last call, when no
other module added a lemma and the model is not complete for the asserted
formulas, each formula is instantiated by the first tuple of terms, in a fair
enumeration, that gives a new instance: first from its relevant domain
(`RelevantDomain`, `relevant_domain.cpp`), then (for the formulas with none)
from the ground terms of each variable's type.

- **The relevant domain** of a formula's variable is the terms it may need: the
  arguments of the ground applications of the operators it is an argument of,
  the ground arguments of those operators in the formula, and the terms an
  (in)equality with it compares it with (a variable solved for, and, for an
  integer at a positive occurrence, the neighbours of the term). Domains are
  merged (a union-find) through the variables in the operators' arguments and
  the (in)equalities between variables; each is then reduced to one term per
  class of the equality engine, in cvc5's node order of the representatives.
- **The enumeration** (`TermTupleEnumeratorBase`, `term_tuple_enumerator.cpp`)
  sees a tuple as the indices of terms, enumerated in stages: those whose
  largest index is the stage (`--enum-inst-sum`: whose sum is). A tuple that
  fails (`Instantiate::addInstantiationExpFail`) is explained by the variables
  needed for its failure, and the tuples that agree with it on those are
  skipped (`IndexTrie`).

A variable with no term in its domain takes the first term of its type
(`TermRegistry::getTermForType`), or, if there is none, a fresh constant of the
type, one per type (`getOrMakeTypeFreshVariable`: cvc5's skolem
`@ground_term`, here a free constant `@ground_term.T`, which the certificate
of an instance takes as any other term: a type is not empty).
-/

namespace Telos.Solver.Quantifiers

open _root_.Telos.Solver.Arith.Nl (MSum)

/-! ## The relevant domain -/

/-- The domains (`RDomain`), as a union-find: their keys (a formula or an
operator, and an index), their parents, and their terms. -/
structure RelDom where
  ids : Std.HashMap (Key × Nat) Nat := {}
  keys : Array (Node × Nat) := #[]
  parent : Array (Option Nat) := #[]
  terms : Array (Array Node) := #[]
  deriving Inhabited

namespace RelDom

/-- `getRDomain(n, i, false)`: made if it is new. -/
def get (r : RelDom) (n : Node) (i : Nat) : Nat × RelDom :=
  match r.ids.get? (⟨n⟩, i) with
  | some k => (k, r)
  | none =>
    let k := r.parent.size
    (k, { ids := r.ids.insert (⟨n⟩, i) k, keys := r.keys.push (n, i), parent := r.parent.push none,
          terms := r.terms.push #[] })

partial def root (r : RelDom) (k : Nat) : Nat :=
  match r.parent[k]? with
  | some (some p) => r.root p
  | _ => k

def addTerm (r : RelDom) (k : Nat) (t : Node) : RelDom :=
  if r.terms[k]!.contains t then r else { r with terms := r.terms.modify k (·.push t) }

/-- `a.merge(b)`: `b` the parent of `a`, with its terms. -/
def merge (r : RelDom) (a b : Nat) : RelDom :=
  let ts := r.terms[a]!
  let r := { r with parent := r.parent.set! a (some b), terms := r.terms.set! a #[] }
  ts.foldl (fun r t => r.addTerm b t) r

/-- The terms of the domain of `(n, i)`, the root's (none if it is not made). -/
def termsOf (r : RelDom) (n : Node) (i : Nat) : Array Node :=
  match r.ids.get? (⟨n⟩, i) with
  | some k => r.terms[r.root k]!
  | none => #[]

end RelDom

/-- The computation's state: the domains, and which terms have a variable of
the formula (`hasInstConstAttr`). -/
structure RdS where
  dom : RelDom := {}
  hasV : Std.HashMap Key Bool := {}

abbrev RM := StateT RdS M

def rdGet (n : Node) (i : Nat) : RM Nat := modifyGet fun s =>
  let (k, dom) := s.dom.get n i
  (k, { s with dom })

def rdRoot (n : Node) (i : Nat) : RM Nat := do
  let k ← rdGet n i
  return (← get).dom.root k

def rdAddTerm (k : Nat) (t : Node) : RM Unit := modify fun s => { s with dom := s.dom.addTerm k t }
def rdMerge (a b : Nat) : RM Unit := modify fun s => { s with dom := s.dom.merge a b }

/-- Whether `n` has a variable of `vs` (`hasInstConstAttr`). -/
partial def hasVars (vs : Array Node) (n : Node) : RM Bool := do
  if let some b := (← get).hasV.get? ⟨n⟩ then return b
  let b ← if vs.contains n then pure true else n.getChildren.anyM (hasVars vs)
  modify fun s => { s with hasV := s.hasV.insert ⟨n⟩ b }
  return b

/-- `TermUtil::ensureType`. -/
def ensureType (n : Node) (T : Option TypeNode) : Option Node :=
  if n.typeHint == T then some n
  else if T == some .integer then some (Node.mkNode .TO_INTEGER #[n])
  else if T == some .real then some (Node.mkNode .TO_REAL #[n])
  else none

/-- What a literal does (`RDomainLit`): merge two domains, or add terms to one. -/
structure RdLit where
  merge : Bool := false
  rd0 : Option Nat := none
  rd1 : Option Nat := none
  vals : Array Node := #[]

/-- `computeRelevantDomainLit`. -/
def computeLit (q : Node) (vs : Array Node) (hasPol pol : Bool) (n : Node) : RM RdLit := do
  let c ← read
  let cs := n.getChildren
  let mut varCount := 0
  let mut varCh := 0
  let mut rd : Array (Option Nat) := #[none, none]
  for i in [0:2] do
    if let some j := vs.findIdx? (· == cs[i]!) then
      rd := rd.set! i (some (← rdGet q j))
      varCount := varCount + 1
      varCh := i
  let mut rAdd : Option Node := none
  let mut rVar : Option Node := none
  let mut varLhs := true
  let mut merge := false
  if varCount == 2 then
    -- (not Int with Real)
    merge := cs[0]!.typeHint == cs[1]!.typeHint
  else if varCount == 1 then
    rVar := some cs[varCh]!
    rAdd := some cs[1 - varCh]!
    varLhs := varCh == 0
    rd := #[rd[varCh]!, none]
  else if cs[0]!.typeHint == some .integer || cs[0]!.typeHint == some .real then
    -- solved for one variable, or two merged
    if let some msum := MSum.getMonomialSumLit c.order n then
      let mut var : Option Node := none
      let mut var2 : Option Node := none
      let mut hasNonVar := false
      for (k, _) in msum do
        match k with
        | some t =>
          if vs.contains t then
            if var.isNone then var := some t
            else if var2.isNone then var2 := some t
            else hasNonVar := true
          else hasNonVar := true
        | none => hasNonVar := true
      if let some v := var then
        let vi := (vs.findIdx? (· == v)).getD 0
        match var2 with
        | none =>
          let (ires, veqc, val) := MSum.isolate v msum n.getKind
          if ires != 0 && veqc.isNone then
            rVar := some v
            rAdd := some val
            varLhs := ires == 1
            rd := #[some (← rdGet q vi), none]
        | some v2 =>
          if !hasNonVar && v.typeHint == v2.typeHint then
            rd := #[some (← rdGet q vi), some (← rdGet q ((vs.findIdx? (· == v2)).getD 0))]
            merge := true
  if merge then
    -- (not at a negative occurrence)
    return { merge := !(hasPol && !pol), rd0 := rd[0]!, rd1 := rd[1]! }
  let rAdd' := rAdd.bind fun t => ensureType t (rVar.bind (·.typeHint))
  match rAdd' with
  | some t =>
    if ← hasVars vs t then return {}
    let mut vals := #[]
    -- the negative occurrence adds the term, the positive one its neighbours
    if !hasPol || !pol then vals := vals.push t
    if (!hasPol || pol) && cs[0]!.typeHint == some .integer then
      if n.getKind == .EQUAL then
        vals := vals.push (Node.mkNode .ADD #[t, .const (.integer 1)])
        vals := vals.push (Node.mkNode .ADD #[t, .const (.integer (-1))])
      else if n.getKind == .GEQ then
        vals := vals.push (Node.mkNode .ADD #[t, .const (.integer (if varLhs then 1 else -1))])
    return { rd0 := rd[0]!, vals }
  | none => return {}

/-- `computeRelevantDomainOpCh`. -/
def computeOpCh (q : Node) (vs : Array Node) (rf : Nat) (n : Node) : RM Unit := do
  if let some i := vs.findIdx? (· == n) then
    let rq ← rdRoot q i
    if rf != rq then rdMerge rq rf
  else if !(← hasVars vs n) then rdAddTerm rf n

/-- `computeRelevantDomainNode`. -/
def computeNode (q : Node) (vs : Array Node) (n : Node) (hasPol pol : Bool) : RM Unit := do
  -- (for the operators that are not of a parametric kind, whose match
  -- operator is the application's)
  let op? ← (getMatchOperator n : M _)
  if let some op := op? then
    if !isParametricMatchKind n.getKind then
      for (a, i) in n.getChildren.zipIdx do
        let rf ← rdRoot op i
        if a.getKind == .ITE then
          for j in [1:3] do computeOpCh q vs rf a.getChildren[j]!
        else computeOpCh q vs rf a
  let k := n.getKind
  if ((k == .EQUAL && n.getChildren[0]!.typeHint != some .boolean) || k == .GEQ) && (← hasVars vs n) then
    let rdl ← computeLit q vs hasPol pol n
    if rdl.merge then
      let d := (← get).dom
      let r1 := d.root rdl.rd0.get!
      let r2 := d.root rdl.rd1.get!
      if r1 != r2 then rdMerge r1 r2
    else if let some k := rdl.rd0 then
      let r := (← get).dom.root k
      for t in rdl.vals do rdAddTerm r t

/-- The polarity of a child (`PolarityTermContext`: 0 none, 1 negative, 2
positive). -/
def childPol (n : Node) (v : Nat) (i : Nat) : Nat :=
  let flip := if v == 0 then 0 else 3 - v
  match n.getKind with
  | .AND | .OR => v
  | .IMPLIES => if i == 0 then flip else v
  | .NOT => flip
  | .ITE => if i == 0 then 0 else v
  | _ => 0

/-- `computeRelevantDomain`: the body of `q`, in the order of cvc5's traversal
(a stack of terms with their polarities), not below quantifiers. -/
def computeForQ (q : Node) : RM Unit := do
  let vs := quantVars q
  modify fun s => { s with hasV := {} }
  let mut stack : Array (Node × Nat) := #[(quantBody q, 2)]
  let mut visited : Std.HashSet (Key × Nat) := {}
  while !stack.isEmpty do
    let (n, v) := stack.back!
    stack := stack.pop
    if visited.contains (⟨n⟩, v) then continue
    visited := visited.insert (⟨n⟩, v)
    if n.getKind == .FORALL || n.getKind == .EXISTS then continue
    computeNode q vs n (v != 0) (v == 2)
    for (ch, i) in n.getChildren.zipIdx do stack := stack.push (ch, childPol n v i)

/-- `RelevantDomain::compute`. -/
def computeRelDom : M RelDom := do
  let c ← read
  let st ← getSt
  let (_, s) ← (do
    for q in st.asserted do computeForQ q
    -- the arguments of the ground terms of each operator
    for op in st.ops do
      for n in (st.opTerms.get? ⟨op⟩).getD #[] do
        if ← (isTermActive n : M _) then
          for (a, j) in n.getChildren.zipIdx do
            let r ← rdRoot op j
            rdAddTerm r a : RM Unit).run {}
  let mut dom := s.dom
  for k in [0:dom.keys.size] do
    if dom.root k != k then continue
    -- (`removeRedundantTerms`: one term per class, by the representatives)
    let mut reps : Array (Node × Node) := #[]
    for t in dom.terms[k]! do
      let r := c.rep t
      if !reps.any (·.1 == r) then reps := reps.push (r, t)
    let sorted := reps.qsort (fun a b => c.lt a.1 b.1)
    let mut ts := sorted.map (·.2)
    -- (an integer term for a real variable is cast)
    let (n, i) := dom.keys[k]!
    if n.getKind == .FORALL then
      let T := ((quantVars n)[i]?).bind (·.typeHint)
      ts := ts.map fun t => if t.typeHint == some .integer && T == some .real then Node.mkNode .TO_REAL #[t] else t
    dom := { dom with terms := dom.terms.set! k ts }
  return dom

/-! ## The failures of instances -/

/-- `IndexTrie`: tuples of terms with blanks; `none` matches every tuple. -/
inductive ITrie where
  | node (children : Array (Node × Option ITrie)) (blank : Option ITrie)

instance : Inhabited ITrie := ⟨.node #[] none⟩

namespace ITrie

partial def addRec (n : Option ITrie) (index card : Nat) (mask : Array Bool) (values : Array Node) : Option ITrie :=
  match n with
  | none => none
  | some (.node ch bl) =>
    if card == 0 then none
    else if !mask[index]! then
      some (.node ch (addRec (some (bl.getD default)) (index + 1) card mask values))
    else
      match ch.findIdx? (·.1 == values[index]!) with
      | some j =>
        let (v, sub) := ch[j]!
        some (.node (ch.set! j (v, addRec sub (index + 1) (card - 1) mask values)) bl)
      | none => some (.node (ch.push (values[index]!, addRec (some default) (index + 1) (card - 1) mask values)) bl)

/-- `IndexTrie::add`, ignoring a tuple with no blank. -/
def add (t : Option ITrie) (mask : Array Bool) (values : Array Node) : Option ITrie :=
  let card := (mask.filter id).size
  if card == mask.size then t else addRec t 0 card mask values

/-- `findRec`: whether a tuple of the trie matches `members`, and the length
of the prefix last compared with a non-blank (`nonBlankLength`). -/
partial def findRec (n : Option ITrie) (index : Nat) (members : Array Node) (nbl : Nat) : Bool × Nat :=
  match n with
  | none => (true, nbl)
  | some (.node ch bl) => Id.run do
    if index ≥ members.size then return (true, nbl)
    let mut nbl := nbl
    if let some b := bl then
      let (f, nbl') := findRec (some b) (index + 1) members nbl
      nbl := nbl'
      if f then return (true, nbl)
    nbl := index + 1
    for (v, sub) in ch do
      if v == members[index]! then
        let (f, nbl') := findRec sub (index + 1) members nbl
        nbl := nbl'
        if f then return (true, nbl)
    return (false, nbl)

end ITrie

/-! ## The enumeration of tuples -/

/-- `TermTupleEnumeratorBase`: the terms of each variable (and the term of its
type, if it has none), the indices of the current tuple, the stage. -/
structure TTE where
  domains : Array (Array Node)
  defaults : Array Node
  sum : Bool
  idx : Array Nat
  stage : Nat := 0
  stageCount : Nat := 1
  hasNext : Bool := true
  changePrefix : Nat
  step : Nat := 0
  disabled : Option ITrie := some default

namespace TTE

def size (t : TTE) : Nat := t.domains.size
def sizeOf (t : TTE) (i : Nat) : Nat := t.domains[i]!.size

/-- `next`: the current tuple. -/
def terms (t : TTE) : Array Node :=
  (Array.range t.size).map fun i =>
    if t.sizeOf i == 0 then t.defaults[i]! else t.domains[i]![t.idx[i]!]!

def increaseStageSum (t : TTE) : Bool × TTE := Id.run do
  let lowerBound := t.stage + 1
  let mut stage := 0
  let mut idx := t.idx
  let mut digit := t.size
  while stage < lowerBound && digit > 0 do
    digit := digit - 1
    let missing := lowerBound - stage
    let maxValue := if t.sizeOf digit > 0 then t.sizeOf digit - 1 else 0
    idx := idx.set! digit (min missing maxValue)
    stage := stage + idx[digit]!
  return (stage ≥ lowerBound, { t with stage, idx })

def increaseStageMax (t : TTE) : Bool × TTE := Id.run do
  let stage := t.stage + 1
  if stage ≥ t.stageCount then return (false, { t with stage })
  let mut idx := Array.replicate t.size 0
  let mut found := false
  let mut digit := t.size
  while !found && digit > 0 do
    digit := digit - 1
    if t.sizeOf digit > stage then
      found := true
      idx := idx.set! digit stage
  return (found, { t with stage, idx })

def increaseStage (t : TTE) : Bool × TTE :=
  let t := { t with changePrefix := t.size }
  if t.sum then t.increaseStageSum else t.increaseStageMax

def zeroFrom (idx : Array Nat) (k : Nat) : Array Nat :=
  idx.mapIdx fun i v => if i ≥ k then 0 else v

def nextCombinationMax (t : TTE) : Bool × TTE := Id.run do
  let mut idx := t.idx
  let mut found := false
  let mut inc := t.changePrefix
  while !found && inc > 0 do
    inc := inc - 1
    let nv := idx[inc]! + 1
    if nv < t.sizeOf inc && nv ≤ t.stage then
      idx := zeroFrom (idx.set! inc nv) (inc + 1)
      found := true
  if !found then return (false, { t with idx })
  -- (a digit at the stage)
  let mut inStage : Bool := t.stage ≤ 1
  let mut i := inc + 1
  while !inStage && i > 0 do
    i := i - 1
    inStage := idx[i]! ≥ t.stage
  if !inStage then
    let mut d := t.size
    let mut found2 := false
    while !found2 && d > 0 do
      d := d - 1
      found2 := t.sizeOf d > t.stage
    if !found2 then return (false, { t with idx })
    idx := zeroFrom (idx.set! d t.stage) (d + 1)
  return (true, { t with idx })

def nextCombinationSum (t : TTE) : Bool × TTE := Id.run do
  let mut idx := t.idx
  let mut suffixSum := 0
  let mut found := false
  let mut d := t.size
  while d > 0 do
    d := d - 1
    let nv := idx[d]! + 1
    found := suffixSum > 0 && nv < t.sizeOf d && d < t.changePrefix
    if found then
      idx := idx.set! d nv
      break
    suffixSum := suffixSum + idx[d]!
    idx := idx.set! d 0
  if !found then return (false, { t with idx })
  suffixSum := suffixSum - 1
  let mut digit := t.size
  while suffixSum > 0 && digit > 0 do
    digit := digit - 1
    let maxValue := if t.sizeOf digit > 0 then t.sizeOf digit - 1 else 0
    idx := idx.set! digit (min suffixSum maxValue)
    suffixSum := suffixSum - idx[digit]!
  return (true, { t with idx })

def nextCombinationInternal (t : TTE) : Bool × TTE :=
  if t.sum then t.nextCombinationSum else t.nextCombinationMax

/-- `nextCombination`: the next tuple not disabled (`find` setting the prefix
to change). -/
partial def nextCombination (t : TTE) : Bool × TTE :=
  let (ok, t) := t.nextCombinationInternal
  let (ok, t) := if ok then (ok, t) else t.increaseStage
  if !ok then (false, t) else
  let (f, nbl) := ITrie.findRec t.disabled 0 t.terms 0
  let t := { t with changePrefix := nbl }
  if !f then (true, t) else nextCombination t

def advance (t : TTE) : Bool × TTE :=
  if !t.hasNext then (false, t)
  else if t.step == 0 then (true, { t with step := 1 })
  else
    let (ok, t) := { t with step := t.step + 1 }.nextCombination
    (ok, { t with hasNext := ok })

/-- `failureReason`: the tuple disabled on the variables of the mask, and the
prefix to change, up to the last of them. -/
def failureReason (t : TTE) (mask : Array Bool) : TTE := Id.run do
  let disabled := ITrie.add t.disabled mask t.terms
  let mut p := mask.size
  while p > 0 && !mask[p - 1]! do p := p - 1
  return { t with disabled, changePrefix := p }

end TTE

/-! ## The strategy -/

/-- `Instantiate::addInstantiationExpFail` (with `expFull`): whether the
instance is added; if not, the variables needed for its failure (the mask),
found from the last: a variable is not needed if the instance without it (the
variable for its term) is still entailed or rewrites to the same. -/
def addInstantiationExpFail (rd : Round) (q : Node) (terms : Array Node) (id : String) :
    EM (Bool × Round × Array Bool) := do
  let (ok, rd) ← addInstantiation rd q terms id
  if ok then return (true, rd, #[])
  let n := terms.size
  let mut mask := Array.replicate n true
  if n == 1 then return (false, rd, mask)
  let c ← ectx
  let vs := quantVars q
  let body := quantBody q
  let ibody := c.rewrite (substitute vs terms body)
  let mut terms := terms
  let mut subs : Subs := (vs.zip terms).foldl (fun m (v, t) => m.insert ⟨v⟩ t) {}
  let mut rd := rd
  for i in [0:n] do
    let ii := n - 1 - i
    let prev := terms[ii]!
    terms := terms.set! ii vs[ii]!
    subs := subs.erase ⟨vs[ii]!⟩
    if subs.isEmpty then break
    let mut success := false
    if !c.instLastCallOnly then
      let (ent, rd') ← runM rd (isEntailed body subs false true)
      rd := rd'
      success := ent
    if !success then success := c.rewrite (substitute vs terms body) == ibody
    if success then mask := mask.set! ii false
    else
      subs := subs.insert ⟨vs[ii]!⟩ prev
      terms := terms.set! ii prev
  return (false, rd, mask)

/-- The ground terms of a type, one per class, in the term database's order
(`TermTupleEnumeratorBasic::prepareTerms`). -/
def enumGroundTerms (T : Option TypeNode) : M (Array Node) := do
  let c ← read
  let mut out := #[]
  let mut reps : Std.HashSet Key := {}
  for t in ((← getSt).typeTerms.get? T).getD #[] do
    if ← hasInstConst t then continue
    let r := c.rep t
    if reps.contains ⟨r⟩ then continue
    reps := reps.insert ⟨r⟩
    out := out.push t
  return out

/-- `InstStrategyEnum::process`: whether an instance of `q` is added, by its
relevant domain (`isRd`) or by the ground terms. -/
partial def enumProcess (rd : Round) (q : Node) (fullEffort isRd : Bool) (dom : RelDom) : EM (Bool × Round) := do
  if quantBody q == Node.mkTrue then return (false, rd)
  let vs := quantVars q
  if vs.isEmpty then return (false, rd)
  let mut rd := rd
  let mut domains := #[]
  let mut defaults := #[]
  for (v, i) in vs.zipIdx do
    let ts ← if isRd then pure (dom.termsOf q i) else do
      let (ts, rd') ← runM rd (enumGroundTerms v.typeHint)
      rd := rd'
      pure ts
    -- (an empty domain gives up, but at full effort)
    if ts.isEmpty && !fullEffort then return (false, rd)
    let (d, rd') ← runM rd (getTermForType v.typeHint)
    rd := rd'
    let d := d <|> v.typeHint.map fun T => .var s!"@ground_term.{T.toSmtLib}" T
    domains := domains.push ts
    defaults := defaults.push (d.getD v)
  let c ← ectx
  let mut t : TTE := { domains, defaults, sum := c.enumInstSum, idx := Array.replicate vs.size 0,
                       changePrefix := vs.size,
                       stageCount := domains.foldl (fun m d => max m d.size) 1 }
  repeat
    let (more, t') := t.advance
    t := t'
    if !more then break
    if rd.inConflict then return (false, rd)
    let (ok, rd', mask) ← addInstantiationExpFail rd q t.terms "QUANTIFIERS_INST_ENUM"
    rd := rd'
    if ok then return (true, rd)
    t := t.failureReason mask
  return (false, rd)

/-- `InstStrategyEnum::check` at the last call effort of the modules (with
`--enum-inst`, when the theory engine needs no other check): the asserted
formulas it may instantiate (in the order of relevance), by their relevant
domains, then those with no instance by the ground terms. -/
def enumCheck (rd : Round) (needCheck : Bool) : EM Round := do
  if needCheck then return rd
  -- (not those of counterexample-guided instantiation, nor of bounded integers)
  let c ← ectx
  let quants := (← orderedAsserted).filter fun q => !q.isBoundedForall && !c.userPatternsOwn q
  if quants.isEmpty then return rd
  let (dom, rd) ← runM rd computeRelDom
  let mut rd := rd
  let mut done : Std.HashSet Key := {}
  for r in [0:2] do
    for q in quants do
      if done.contains ⟨q⟩ then continue
      let (ok, rd') ← enumProcess rd q true (r == 0) dom
      rd := rd'
      if ok then done := done.insert ⟨q⟩
      if rd.inConflict then break
    if rd.inConflict then break
  return rd

end Telos.Solver.Quantifiers
