import Telos.Solver.Theory.Strings.InferProofCons
import Telos.Solver.Theory.Strings.TheoryStrings

/-!
# The strings solver's helpers, skolems and inference manager

What the solvers of the theory of strings share (`Telos/Solver/Theory/Strings/`,
up to `PostCheck.lean`), from cvc5's `src/theory/strings/`:
- helpers on words and concatenations (`theory_strings_utils.cpp`, `Word`);
- the skolems of the core solver, in terms of purification skolems
  (`SkolemCache`);
- the inference manager (`InferenceManager`, `inference_manager.cpp`): an
  inference's explanation, and its sending, as a conflict (at once), a fact
  (asserted to the equality engine) or a lemma, pending until the strategy's
  round ends.
-/

namespace Telos.Solver.Strings

open Uf.EE

/-! ## Helpers -/

def chk : EEM Check := return (← st).chk

def modifyChk (f : Check → Check) : EEM Unit := modifyStrings fun s => { s with chk := f s.chk }

def inConflict : EEM Bool := return (← get).teConflict

/-- cvc5's node order, approximated (`NodeOrder`, with the nodes numbered
during solving). -/
def nodeLt (a b : Node) : EEM Bool := do
  let o := (← read).order
  return ({ o with fresh := (← get).freshIds } : NodeOrder).lt a b

/-- Sort nodes in node order (a `std::set` or the keys of a `std::map`). -/
def sortNodes (xs : Array Node) : EEM (Array Node) := do
  let o := (← read).order
  let o : NodeOrder := { o with fresh := (← get).freshIds }
  if o.isStructural then return xs.qsort Node.lt
  -- (the id of each node looked up once)
  let ys := (xs.map fun x => (o.id? x, x)).qsort fun a b => NodeOrder.lt.ltIds a.2 b.2 a.1 b.1
  return ys.map (·.2)

/-- `TheoryState::areEqual`. -/
def areEq (a b : Node) : EEM Bool := do
  if a == b then return true
  if (← hasTerm a) && (← hasTerm b) then areEqual a b else return false

/-- `TheoryState::areDisequal`. -/
def areDiseq (a b : Node) : EEM Bool := do
  if a == b then return false
  let mut isConst := true
  let mut hasTerms := true
  let mut a := a
  let mut b := b
  if ← hasTerm a then
    a ← rep a
    isConst := a.isConst
  else if !a.isConst then return false
  else hasTerms := false
  if ← hasTerm b then
    b ← rep b
    isConst := isConst && b.isConst
  else if !b.isConst then return false
  else hasTerms := false
  if isConst then return a != b
  if !hasTerms then return false
  areDisequal a b false

/-- The classes of the engine, from index `i`: the first representative at or
after `i`, and its index (`EqClassesIterator`). -/
def nextClass (i : Nat) : EEM (Option (Nat × Node)) := do
  let s ← get
  let mut j := i
  while j < s.nodes.size do
    if find s j == j && !s.isInternal[j]! then return some (j, s.nodes[j]!)
    j := j + 1
  return none

/-- The terms of a class (`EqClassIterator`), from its representative. -/
def classTerms (r : Node) : EEM (Array Node) := do
  let s ← get
  let some i := s.nodeIds.get? ⟨r⟩ | return #[r]
  let mut out := #[]
  let mut j := i
  repeat
    if !s.isInternal[j]! then out := out.push s.nodes[j]!
    j := s.enodes[j]!.next
    if j == i then break
  return out

/-- The negation of a literal (`Node::negate`). -/
def negLit (l : Node) : Node :=
  match l with
  | .app (.kind .NOT) #[a] => a
  | _ => Node.notNode l

/-- `utils::mkAnd`: without duplicates. -/
def mkAndU (xs : Array Node) : Node :=
  let u := xs.foldl (fun a x => if a.contains x then a else a.push x) #[]
  if u.isEmpty then Node.mkTrue else if u.size == 1 then u[0]! else Node.mkNode .AND u

/-- `NodeManager::mkAnd`. -/
def mkAndN (xs : Array Node) : Node :=
  if xs.isEmpty then Node.mkTrue else if xs.size == 1 then xs[0]! else Node.mkNode .AND xs

/-- `utils::mkConcat`. -/
def mkConcatA (cs : Array Node) (like : Node := emptyWord) : Node :=
  if cs.size == 1 then cs[0]! else if cs.isEmpty then emptyOf like else Node.mkNode .STRING_CONCAT cs

/-- `TermRegistry::mkNConcat`. -/
def mkNConcat (cs : Array Node) (like : Node := emptyWord) : EEM Node := rw (mkConcatA cs like)

def wordLen (n : Node) : Nat := ((word? n).getD []).length

def mkWord (w : List Nat) : Node := .const (.string w)

/-- `Word::substr`. -/
def wordSubstr (n : Node) (i : Nat) (len : Option Nat := none) : Node :=
  let w := (word? n).getD []
  let w := w.drop i
  mkWord (match len with | some l => w.take l | none => w)

/-- `Word::find`: the first index at or after `start` where `y` occurs in
`x`. -/
def wordFind (x y : List Nat) (start : Nat := 0) : Option Nat := Id.run do
  if x.length < y.length + start then return none
  for i in [start : x.length - y.length + 1] do
    if (x.drop i).take y.length == y then return some i
  return none

/-- `Word::rfind`: the first index from the end where `y` occurs in `x`
(counted from the end). -/
def wordRFind (x y : List Nat) : Option Nat :=
  (wordFind x.reverse y.reverse)

/-- `String::overlap`: the longest suffix of `x` that is a prefix of `y`. -/
def wordOverlap (x y : List Nat) : Nat := Id.run do
  let mut i := min x.length y.length
  while i > 0 do
    if x.drop (x.length - i) == y.take i then return i
    i := i - 1
  return 0

/-- `String::roverlap`: the longest prefix of `x` that is a suffix of `y`. -/
def wordROverlap (x y : List Nat) : Nat := Id.run do
  let mut i := min x.length y.length
  while i > 0 do
    if x.take i == y.drop (y.length - i) then return i
    i := i - 1
  return 0

/-- `Word::strncmp`, `Word::rstrncmp`. -/
def wordNcmp (x y : List Nat) (n : Nat) (isRev : Bool) : Bool :=
  if isRev then x.reverse.take n == y.reverse.take n else x.take n == y.take n

/-- `Word::splitConstant`: the remainder of the longer of `x` and `y` after
the shorter, if it is a prefix (suffix) of it. -/
def splitConstant (x y : Node) (isRev : Bool) : Option Node :=
  let wx := (word? x).getD []
  let wy := (word? y).getD []
  let short := min wx.length wy.length
  if !wordNcmp wx wy short isRev then none else
  let l := if wx.length <= wy.length then wy else wx
  some (mkWord (if isRev then l.take (l.length - short) else l.drop short))

/-- `utils::getSufficientNonEmptyOverlap`. -/
def sufficientNonEmptyOverlap (c d : Node) (isRev : Bool) : Nat :=
  let cw := (word? c).getD []
  let dw := (word? d).getD []
  let cLen := cw.length
  let (p, p2) := if isRev then
      let c1 := cw.take (cLen - 1)
      (cLen - wordROverlap c1 dw, wordRFind c1 dw)
    else
      let c1 := cw.drop 1
      (cLen - wordOverlap c1 dw, wordFind c1 dw)
  match p2 with
  | none => p
  | some p2 => if p > p2 + 1 then p2 + 1 else p

/-- `StringsEntail::canConstantContainList`: the constant components of `l`
occur in order in `c` (the indices of the first and last, unused). -/
def canConstantContainList (c : Node) (l : Array Node) : Bool := Id.run do
  let cw := (word? c).getD []
  let mut pos := 0
  for x in l do
    if x.isConst then
      match wordFind cw ((word? x).getD []) pos with
      | none => return false
      | some p => pos := p + wordLen x
  return true

/-- `SolverState::getLengthExp`. -/
def getLengthExp (t : Node) (exp : Array Node) (te : Node) (minExp : Bool := true) :
    EEM (Node × Array Node) := do
  if minExp then
    let lt ← rw (mkLen te)
    if ← hasTerm lt then return (lt, exp)
  let lengthTerm := match (← st).getEqcInfo? t with
    | some { lengthTerm := some l, .. } => match l with
      | .app (.kind .STRING_LENGTH) #[a] => a
      | _ => te
    | _ => te
  let exp := if te != lengthTerm then exp.push (Node.eqNode te lengthTerm) else exp
  return (← rw (mkLen lengthTerm), exp)

def getLength (t : Node) (exp : Array Node) (minExp : Bool := true) : EEM (Node × Array Node) :=
  getLengthExp t exp t minExp

/-- `SolverState::explainNonEmpty`. -/
def explainNonEmpty (s : Node) : EEM (Option Node) := do
  if ← areDiseq s (emptyOf s) then return some (Node.notNode (Node.eqNode s (emptyOf s)))
  let sLen ← rw (mkLen s)
  if ← areDiseq sLen (intConst 0) then return some (Node.notNode (Node.eqNode sLen (intConst 0)))
  return none

/-- `SolverState::isEqualEmptyWord`. -/
def isEqualEmptyWord (s : Node) : EEM (Option Node) := do
  let sr ← rep s
  if sr.isConst && wordLen sr == 0 && (word? sr).isSome then return some sr
  return none

/-! ## Skolems (`SkolemCache`, in terms of purification skolems) -/

def mkSubstr (t i l : Node) : Node := Node.mkNode .STRING_SUBSTR #[t, i, l]
def mkSub (a b : Node) : Node := Node.mkNode .SUB #[a, b]
/-- `utils::mkPrefix`. -/
def mkPrefix (t n : Node) : Node := mkSubstr t (intConst 0) n
/-- `utils::mkSuffix`. -/
def mkSuffix (t n : Node) : Node := mkSubstr t n (mkSub (mkLen t) n)
/-- `utils::mkSuffixOfLen`. -/
def mkSuffixOfLen (t n : Node) : Node := mkSubstr t (mkSub (mkLen t) n) n

/-- The purification skolem of the rewrite of `t`. -/
def purifyOf (t : Node) : EEM Node := do
  let k := Node.mkPurifySkolem (← rw t)
  note (.skolem k)
  return k

/-- `SK_PREFIX(x, n)`. -/
def skPrefix (x n : Node) : EEM Node := do purifyOf (mkPrefix (← rw x) (← rw n))
/-- `SK_SUFFIX_REM(x, n)`. -/
def skSuffixRem (x n : Node) : EEM Node := do purifyOf (mkSuffix (← rw x) (← rw n))

/-- `SK_ID_V_UNIFIED_SPT(_REV)(x, y)`. -/
def skUnifiedSpt (x y : Node) (isRev : Bool) : EEM Node := do
  let x ← rw x
  let y ← rw y
  let la := mkLen x
  let lb := mkLen y
  let ta := if isRev then mkPrefix x (mkSub la lb) else mkSuffix x lb
  let tb := if isRev then mkPrefix y (mkSub lb la) else mkSuffix y la
  purifyOf (Node.mkNode .ITE #[Node.mkNode .GEQ #[la, lb], ta, tb])

/-- `utils::getConcatConclusion` for `CONCAT_SPLIT` (`lprop = false`) and
`CONCAT_LPROP`: the conclusion and its skolem. -/
def concatSplitConclusion (x y : Node) (isRev lprop : Bool) : EEM (Node × Node) := do
  let sk ← skUnifiedSpt x y isRev
  let cc (b : Node) := if isRev then Node.mkNode .STRING_CONCAT #[sk, b] else Node.mkNode .STRING_CONCAT #[b, sk]
  let eq1 := Node.eqNode x (cc y)
  let conc := if lprop then eq1 else Node.mkNode .OR #[eq1, Node.eqNode y (cc x)]
  let conc := Node.mkNode .AND #[conc, Node.notNode (Node.eqNode sk (emptyOf x)),
    Node.mkNode .GT #[mkLen sk, intConst 0]]
  return (conc, sk)

/-- `utils::getConcatConclusion` for `CONCAT_CSPLIT`. -/
def concatCSplitConclusion (x y : Node) (isRev : Bool) : EEM (Node × Node) := do
  let yw := (word? y).getD []
  let firstChar := if yw.length == 1 then y else mkWord (if isRev then yw.drop (yw.length - 1) else yw.take 1)
  let sk ← if isRev then skPrefix x (mkSub (mkLen x) (intConst 1)) else skSuffixRem x (intConst 1)
  let conc := Node.eqNode x (if isRev then Node.mkNode .STRING_CONCAT #[sk, firstChar]
    else Node.mkNode .STRING_CONCAT #[firstChar, sk])
  return (conc, sk)

/-- `utils::getConcatConclusion` for `CONCAT_CPROP`: `z ++ d` (in the direction)
against the constant `c`. -/
def concatCPropConclusion (z d c : Node) (isRev : Bool) : EEM (Node × Node) := do
  let p := sufficientNonEmptyOverlap c d isRev
  let rp := intConst p
  let preC := if isRev then mkSuffixOfLen c rp else mkPrefix c rp
  -- `SK_ID_C_SPT(z, preC)`: `SK_SUFFIX_REM(z, len(preC))`; reversed,
  -- `SK_PREFIX(z, len(z) - len(preC))`
  let sk ← if isRev then skPrefix z (mkSub (mkLen z) (mkLen preC)) else skSuffixRem z (mkLen preC)
  let conc := Node.eqNode z (if isRev then Node.mkNode .STRING_CONCAT #[sk, preC]
    else Node.mkNode .STRING_CONCAT #[preC, sk])
  return (conc, sk)

/-- `utils::getDecomposeConclusion`: `x = k1 ++ k2` with the length of `k1` (of
`k2`, reversed) `l`. -/
def decomposeConclusion (x l : Node) (isRev : Bool) : EEM (Node × Node × Node) := do
  let n := if isRev then mkSub (mkLen x) l else l
  let sk1 ← skPrefix x n
  let sk2 ← skSuffixRem x n
  let conc := Node.eqNode x (Node.mkNode .STRING_CONCAT #[sk1, sk2])
  let lc := Node.eqNode (mkLen (if isRev then sk2 else sk1)) l
  return (Node.mkNode .AND #[conc, lc], sk1, sk2)

/-! ## The inference manager -/

/-- `addToExplanation`: `(= a b)` unless they are the same, with a constant on
the right. -/
def addToExplanation (a b : Node) (exp : Array Node) : Array Node :=
  if a == b then exp else
  let (a, b) := if a.isConst && !b.isConst then (b, a) else (a, b)
  exp.push (Node.eqNode a b)

/-- The explanation of the premises, as the equality engine explains them
(`ProofEqEngine::explainVecWithProof`): those of `noExplain` as they are,
the others explained, in order, without duplicates; the conjunctions of the
reasons of internal facts split (`mkScope`). -/
def explainPremises (exp noExplain : Array Node) : EEM (Array Node) := do
  let mut out : Array Node := #[]
  for e in exp do
    if e == Node.mkTrue then continue
    if noExplain.contains e then
      if !out.contains e then out := out.push e
      continue
    for a in ← explainLit e do
      out := flattenAnd a out
  return out.filter (· != Node.mkTrue)

/-- `processConflict`: the conflict of the premises, explained, sent at once
(`trustedConflict`). -/
def processConflict (id : String) (premises : Array Node) : EEM Unit := do
  if ← inConflict then return
  let ps := premises.foldl (fun a p => flattenAnd p a) #[]
  let exp ← explainPremises ps #[]
  let conf := mkAndN exp
  modifyStrings fun s => { s with conflict := some (id, conf, ps) }
  note (.conflict stringsTheory id conf)
  modify fun s => { s with teConflict := true }

/-- `TermRegistry::removeProxyEqs`: the premises that are not trivial equalities
of a proxy variable and its term. -/
partial def removeProxyEqs (n : Node) (unproc : Array Node) : EEM (Array Node) := do
  match n with
  | .app (.kind .AND) cs =>
    let mut u := unproc
    for c in cs do u ← removeProxyEqs c u
    return u
  | _ =>
    let ns ← rw n
    if let .app (.kind .EQUAL) #[a, b] := ns then
      let pv := (← st).proxyVar
      for (x, y) in [(a, b), (b, a)] do
        if pv.contains ⟨x⟩ && pv.get? ⟨y⟩ == some x then return unproc
    if n == Node.mkTrue then return unproc
    return unproc.push n

/-- `InferInfo::isFact`: a literal of the theory of strings, with nothing
unexplained. -/
def isFact (ii : Inference) : Bool :=
  let atom := match ii.conc with
    | .app (.kind .NOT) #[a] => a
    | c => c
  !atom.isConst && Telos.theoryOf atom == .THEORY_STRINGS && ii.noExplain.isEmpty

/-- `InferenceManager::sendInference`: a conflict (sent now), a lemma or a fact
(pending). -/
def sendInferenceInfo (ii : Inference) (asLemma : Bool) : EEM Unit := do
  if ii.conc == Node.mkFalse && ii.noExplain.isEmpty then
    processConflict ii.id ii.exp
    return
  if asLemma || !isFact ii then
    modifyStrings fun s => { s with pendingLemmas := s.pendingLemmas.push ii }
    return
  -- `stringInferSym`: a fact whose premises are trivial is a lemma
  let mut unproc : Array Node := #[]
  for p in ii.exp do unproc ← removeProxyEqs p unproc
  if unproc.isEmpty then
    modifyStrings fun s => { s with pendingLemmas := s.pendingLemmas.push { id := ii.id, conc := ii.conc } }
    return
  modifyStrings fun s => { s with pendingFacts := s.pendingFacts.push ii }

/-- `sendInference(exp, noExplain, conc, id, isRev, asLemma)`: unless `conc`
rewrites to `true`. -/
def sendInference (exp : Array Node) (conc : Node) (id : String) (isRev : Bool := false)
    (asLemma : Bool := false) (noExplain : Array Node := #[]) : EEM Bool := do
  if conc != Node.mkFalse && (← rw conc) == Node.mkTrue then return false
  sendInferenceInfo { id, conc, exp, noExplain, idRev := isRev } asLemma
  return true

/-- `sendSplit`: `(or eq (not eq))` for the rewrite `eq` of `(= a b)`, unless it
is a constant, with the phase `preq` for `eq`. -/
def sendSplit (a b : Node) (id : String) (preq : Bool := true) : EEM Bool := do
  let eq ← rw (Node.eqNode a b)
  if eq.isConst then return false
  let ii : Inference := { id := id, conc := Node.mkNode .OR #[eq, Node.notNode eq] }
  modifyStrings fun s => { s with pendingPhases := s.pendingPhases.push (eq, preq) }
  modifyStrings fun s => { s with pendingLemmas := s.pendingLemmas.push ii }
  return true

def hasPending : EEM Bool := do
  let s ← st
  return !s.pendingFacts.isEmpty || !s.pendingLemmas.isEmpty

/-- `hasProcessed`: a conflict, or something pending. -/
def hasProcessed : EEM Bool := do return (← inConflict) || (← hasPending)

end Telos.Solver.Strings
