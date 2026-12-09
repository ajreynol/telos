import Std.Data.HashSet
import Std.Data.TreeSet
import Telos.Solver.Theory.Uf.EqProof
import Telos.Solver.Theory.Arith.Linear.LinCert
import Telos.Solver.Theory.Bv.BitBlast
import Telos.Core.Node.FastType
import Telos.Core.Node.Print
import Telos.Core.Node.Shared

/-!
# Certificates of the SAT solver's refutations

A refutation by the SAT solver and the theories is certified by its clauses,
as literals of terms (not SAT variables, so that the certificate does not
depend on the CNF stream's variables), each with its justification:
- **input**: it contains a clause of the CNF translation of an input formula
  (`inputClauses`, the top-level part of cvc5's `convertAndAssert`);
- **definition**: it contains a clause defining a connective's literal
  (`defClauses`, the Tseitin clauses of the CNF stream's `handle*`);
- **theory**: it contains the negation of each assumption of a certificate of
  a theory conflict (`EqProof.checkConflict`), as for conjunctions of literals;
- **lemma**: it contains a clause of the CNF translation of a theory lemma `F`
  (as the lemma's formula is given to the CNF stream, rewritten), for an
  `EqProof` of `(F, true)` from no assumptions, so that `F` is valid;

and the clauses the SAT solver learned, each a consequence of the clauses
before it by unit propagation (reverse unit propagation, `rup`), as is the
empty clause at the end. The functions here recompute what they check: the CNF
stream and the SAT solver are not trusted.

`verification/TelosProofs/Solver/Prop/SatProof.lean`: a certificate that checks
refutes the input formulas.
-/

open Eo Smtm SmtEval

namespace Telos.Solver.SatProof

/-- A clause: a disjunction of literals. -/
abbrev Clause := Array Node

/-- The literal of a formula `c` (negated with `neg`), as the CNF stream gives
it a SAT literal (`toCNF`): its negations are taken off. -/
def litOf (c : Node) (neg : Bool) : Node :=
  match c with
  | .app (.kind .NOT) cs => if h : cs.size = 1 then litOf cs[0] (!neg) else if neg then Node.notNode c else c
  | _ => if neg then Node.notNode c else c
termination_by sizeOf c
decreasing_by have := Array.sizeOf_getElem cs 0 (by omega); simp_wf; omega

/-- The connectives that the CNF stream translates (`Cnf.isConnective`), but
negation. -/
def isConn : Node → Bool
  | .app (.kind k) cs =>
    k == .AND || k == .OR || k == .XOR || k == .IMPLIES || k == .ITE ||
      (k == .EQUAL && cs[0]?.bind Node.typeHint == some .boolean)
  | _ => false

/-- The clauses that define the literal of the connective `n` in terms of its
children's (`handleAnd`, `handleOr`, …). -/
def defClauses (n : Node) : List (List Node) :=
  let p (c : Node) := litOf c false
  let q (c : Node) := negate (litOf c false)
  let ln := n
  let nn := Node.notNode n
  match n with
  | .app (.kind k) cs =>
    if k == .AND then (cs.toList.map fun c => [nn, p c]) ++ [cs.toList.map q ++ [ln]]
    else if k == .OR then (cs.toList.map fun c => [ln, q c]) ++ [cs.toList.map p ++ [nn]]
    else if h : k = .XOR ∧ cs.size = 2 then
      let a := cs[0]; let b := cs[1]
      [[p a, p b, nn], [q a, q b, nn], [p a, q b, ln], [q a, p b, ln]]
    else if h : k = .EQUAL ∧ cs.size = 2 then
      let a := cs[0]; let b := cs[1]
      [[q a, p b, nn], [p a, q b, nn], [q a, q b, ln], [p a, p b, ln]]
    else if h : k = .IMPLIES ∧ cs.size = 2 then
      let a := cs[0]; let b := cs[1]
      [[nn, q a, p b], [p a, ln], [q b, ln]]
    else if h : k = .ITE ∧ cs.size = 3 then
      let c := cs[0]; let t := cs[1]; let e := cs[2]
      [[nn, p t, p e], [nn, q c, p t], [nn, p c, p e], [ln, q t, q e], [ln, q c, q t], [ln, p c, q e]]
    else []
  | _ => []

/-- The clauses that asserting `n` (negated with `neg`) adds at the top level
(`convertAndAssert`): a conjunction is split, a disjunction is a clause, and so
on through the connectives; below, formulas are literals. -/
def inputClauses (n : Node) (neg : Bool) : List (List Node) :=
  match n with
  | .app (.kind k) cs =>
    if k == .AND then
      if !neg then (cs.attach.toList.map fun ⟨c, _⟩ => inputClauses c false).flatten
      else [cs.toList.map fun c => litOf c true]
    else if k == .OR then
      if !neg then [cs.toList.map fun c => litOf c false]
      else (cs.attach.toList.map fun ⟨c, _⟩ => inputClauses c true).flatten
    else if h : k = .XOR ∧ cs.size = 2 then
      if !neg then [[litOf cs[0] true, litOf cs[1] true], [litOf cs[0] false, litOf cs[1] false]]
      else [[litOf cs[0] true, litOf cs[1] false], [litOf cs[0] false, litOf cs[1] true]]
    else if h : k = .IMPLIES ∧ cs.size = 2 then
      if !neg then [[litOf cs[0] true, litOf cs[1] false]]
      else inputClauses cs[0] false ++ inputClauses cs[1] true
    else if h : k = .ITE ∧ cs.size = 3 then
      [[litOf cs[0] true, litOf cs[1] neg], [litOf cs[0] false, litOf cs[2] neg]]
    else if h : k = .NOT ∧ cs.size = 1 then inputClauses cs[0] (!neg)
    else if h : k = .EQUAL ∧ cs.size = 2 ∧ cs[0]!.typeHint = some .boolean then
      if !neg then [[litOf cs[0] true, litOf cs[1] false], [litOf cs[0] false, litOf cs[1] true]]
      else [[litOf cs[0] true, litOf cs[1] true], [litOf cs[0] false, litOf cs[1] false]]
    else [[litOf n neg]]
  | _ => [[litOf n neg]]
termination_by sizeOf n
decreasing_by
  all_goals
    simp_wf
    first
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)
    | (obtain ⟨_, h2⟩ := h; have := Array.sizeOf_getElem cs 0 (by omega); omega)
    | (obtain ⟨_, h2⟩ := h; have := Array.sizeOf_getElem cs 1 (by omega); omega)

/-- A clause contains another (as sets of literals). -/
def subsumes (d : List Node) (c : Clause) : Bool := d.all fun l => c.contains l

private abbrev CompareCache := Std.HashMap (USize × USize) ((a : Node) × { b : Node // a = b })

private def cachedComparison (memo : CompareCache) (key : USize × USize)
    (a b : Node) : Option (PLift (a = b)) := do
  let ⟨x, y, hxy⟩ ← memo.get? key
  if hxa : x = a then
    if hyb : y = b then some ⟨hxa.symm.trans (hxy.trans hyb)⟩ else none
  else none

private def compareChildren (compare : (a b : Node) → StateM CompareCache (Decidable (a = b))) :
    (as bs : List Node) → StateM CompareCache (Decidable (as = bs))
  | [], [] => pure (isTrue rfl)
  | [], _ :: _ | _ :: _, [] => pure (isFalse fun h => by cases h)
  | a :: as, b :: bs => do
    match ← compare a b with
    | isFalse h => return isFalse fun e => h (List.cons.inj e).1
    | isTrue h =>
      match ← compareChildren compare as bs with
      | isFalse hrest => return isFalse fun e => hrest (List.cons.inj e).2
      | isTrue hrest => return isTrue (h ▸ hrest ▸ rfl)

/-- The original and replayed circuits can share subterms within each graph
while allocating them separately. Compare each pair of gates once. -/
private partial def compareFormula (a b : Node) : StateM CompareCache (Decidable (a = b)) := do
  let key := (a.addr, b.addr)
  if key.1 == key.2 || a.hash != b.hash then return Node.decEq a b
  if let some h := cachedComparison (← get) key a b then return isTrue h.down
  match ha : a, hb : b with
  | .app (.kind k) as, .app (.kind l) bs =>
    if hl : k = l then
      match ← compareChildren compareFormula as.toList bs.toList with
      | isFalse hh =>
        return isFalse fun e => hh (congrArg Array.toList (Node.app.inj (ha ▸ hb ▸ e)).2)
      | isTrue hh =>
        have he : as = bs := Array.toList_inj.mp hh
        have h : a = b := by rw [ha, hb, hl, he]
        modify (·.insert key ⟨a, b, h⟩)
        return isTrue h
    else return isFalse fun e => hl (Op.kind.inj (Node.app.inj (ha ▸ hb ▸ e)).1)
  | _, _ => return Node.decEq a b

private def formulaEq (a b : Node) : Bool :=
  if a.addr == b.addr || a.hash != b.hash then a == b
  else @decide (a = b) ((compareFormula a b).run' {})

private theorem formulaEq_eq (a b : Node) : formulaEq a b = (a == b) := by
  unfold formulaEq
  split
  · rfl
  · exact congrArg (fun d : Decidable (a = b) => @decide (a = b) d) (Subsingleton.elim _ _)

private def subsumesFast (d : List Node) (c : Clause) : Bool :=
  d.all fun l => c.any fun m => formulaEq l m

@[csimp] theorem subsumes_csimp : @subsumes = @subsumesFast := by
  funext d c
  simp [subsumes, subsumesFast, Array.contains, formulaEq_eq]

/-- The justification of a clause. -/
inductive Just where
  /-- A clause of the input formula at this index. -/
  | input (i : Nat)
  /-- A clause defining the connective `n`. -/
  | defn (n : Node)
  /-- The certificate `(A, p)` of a theory conflict: `p` proves `false` from
  the assumptions `A`, whose negations the clause contains. -/
  | theory (A : Array Node) (p : EqProof)
  /-- A clause of the CNF translation of the lemma `F`, which `p` proves
  (`(F, true)`) from no assumptions. -/
  | lemma (F : Node) (p : EqProof)
  /-- The certificate `(A, p)` of a conflict of linear arithmetic, or of a
  clause of a lemma: `p` refutes the literals `A`, whose negations the clause
  contains. -/
  | arith (A : Array Node) (p : LinCert)
  /-- One of the two clauses linking a BV atom to its circuit output. -/
  | bv (i : Nat)
  deriving Inhabited

/-- A certificate of a refutation. -/
structure Cert where
  /-- The clauses given to the SAT solver, with their justifications. -/
  clauses : Array (Clause × Just)
  /-- The clauses it learned, in order. -/
  learned : Array Clause
  bvTerms : Array Node := #[]
  bvAtoms : Array Node := #[]
  deriving Inhabited

/-- A literal is a formula (its Logos translation has type `Bool`). -/
def isBool (l : Node) : Bool := l.smtTypeF == .Bool

/-- The children of a node. -/
def children : Node → List Node
  | .app _ cs => cs.toList
  | _ => []

/-- A connective (or a negation) has the arity of its kind: two arguments or
more for `and` and `or`, three for `ite`, one for `not`, two for the others. -/
def arityOk : Node → Bool
  | .app (.kind k) cs =>
    if k == .AND || k == .OR then 2 ≤ cs.size
    else if k == .ITE then cs.size == 3
    else if k == .NOT then cs.size == 1
    else cs.size == 2
  | _ => false

/-- A connective or a negation (what `litOf` and `inputClauses` go through). -/
def isConnOrNot (n : Node) : Bool :=
  isConn n || match n with
    | .app (.kind .NOT) _ => true
    | _ => false

/-- The formula is Boolean, and so is each formula below it through the
connectives (and negations), which have their arities. -/
def boolTree (n : Node) : Bool :=
  isBool n && match n with
    | .app (.kind _) cs => !isConnOrNot n || (arityOk n && cs.attach.all fun ⟨c, _⟩ => boolTree c)
    | _ => true
termination_by sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_wf; omega

private def boolTreeRoot (n : Node) : Bool × List Node :=
  match n with
  | .app (.kind _) cs =>
    if isConnOrNot n then (isBool n && arityOk n, cs.toList) else (isBool n, [])
  | _ => (isBool n, [])

private theorem boolTree_eq_root (n : Node) :
    boolTree n = ((boolTreeRoot n).1 && (boolTreeRoot n).2.all boolTree) := by
  rw [boolTree.eq_def]
  cases n with
  | app op cs =>
    cases op with
    | kind k =>
      by_cases hc : isConnOrNot (.app (.kind k) cs) = true
      · simp [boolTreeRoot, hc, Bool.and_assoc]
      · simp [boolTreeRoot, hc]
    | _ => simp [boolTreeRoot]
  | _ => simp [boolTreeRoot]

private abbrev BoolTreeOf (n : Node) := { b : Bool // b = boolTree n }
/-- Keyed by address: a hit is confirmed in constant time (`Node.decEq` of a
node with itself), where a key compared by structure would compare equal copies
of a DAG as trees (the bit-blaster's replayed circuits are such copies). The
cache keeps its nodes alive, so an address is not reused while it is cached. -/
private abbrev BoolTreeCache := Std.HashMap USize ((n : Node) × BoolTreeOf n)

private instance (n : Node) : Inhabited (BoolTreeOf n) := ⟨⟨boolTree n, rfl⟩⟩

private def boolTreeAll (check : (n : Node) → StateM BoolTreeCache (BoolTreeOf n)) :
    (ns : List Node) → StateM BoolTreeCache { b : Bool // b = ns.all boolTree }
  | [] => pure ⟨true, rfl⟩
  | n :: ns => do
    let ⟨b, hb⟩ ← check n
    if h : b then
      let ⟨r, hr⟩ ← boolTreeAll check ns
      pure ⟨r, by simp [← hb, h, hr]⟩
    else pure ⟨false, by simp [← hb, h]⟩

/-- Tseitin definitions can contain the same circuit gate through many
paths. Check each distinct subformula once per root. -/
private partial def boolTreeM (n : Node) : StateM BoolTreeCache (BoolTreeOf n) := do
  if let some ⟨m, result⟩ := (← get).get? n.addr then
    if h : m = n then return h ▸ result
  let result ← if h : (boolTreeRoot n).1 then do
    let ⟨b, hb⟩ ← boolTreeAll boolTreeM (boolTreeRoot n).2
    pure ⟨b, by rw [hb, boolTree_eq_root n, h, Bool.true_and]⟩
  else pure ⟨false, by rw [boolTree_eq_root n, Bool.eq_false_iff.mpr h, Bool.false_and]⟩
  modify (·.insert n.addr ⟨n, result⟩)
  return result

private def boolTreeFast (n : Node) : Bool := ((boolTreeM n).run' {}).1

@[csimp] theorem boolTree_csimp : @boolTree = @boolTreeFast :=
  funext fun n => ((boolTreeM n).run' {}).2.symm

/-- The justification of a clause checks, given the input formulas. -/
def Just.check (inputs : Array Node) (c : Clause) (j : Just)
    (conflict : Array Node → EqProof → Bool := EqProof.checkConflict)
    (bvLinks : Array (Option Node) := #[]) : Bool :=
  match j with
  | .input i => match inputs[i]? with
    | some f => boolTree f && (inputClauses f false).any (subsumes · c)
    | none => false
  | .defn n => isConn n && boolTree n && (defClauses n).any (subsumes · c)
  | .theory A p => conflict A p && A.all isBool && A.all fun a => c.contains (negate a)
  | .lemma F p => EqProof.check #[] p == some (F, Node.mkTrue) && boolTree F &&
      (inputClauses F false).any (subsumes · c)
  | .arith A p => p.check A && A.all isBool && A.all fun a => c.contains (negate a)
  | .bv i => match bvLinks[i]?.join with
    | some f => boolTree f && (inputClauses f false).any (subsumes · c)
    | none => false

/-! ## Reverse unit propagation -/

private def scanOpen (isOpen : Node → Bool) (found : Option Node) (l : Node) : Option (Option Node) :=
  if isOpen l then
    if found.isSome then none else some (some l)
  else some found

/-- A clause has no open literals (`some none`), one open literal, or at
least two (`none`). Stop scanning as soon as a second one is found. -/
@[inline] def Clause.openLiteral (d : Clause) (isOpen : Node → Bool) : Option (Option Node) :=
  d.foldlM (scanOpen isOpen) none

private def oneOpen : List Node → Option (Option Node)
  | [] => some none
  | [l] => some (some l)
  | _ => none

private theorem scanOpen_eq (p : Node → Bool) (ls : List Node) (found : Option Node) :
    ls.foldlM (scanOpen p) found = oneOpen (found.toList ++ ls.filter p) := by
  induction ls generalizing found with
  | nil => cases found <;> rfl
  | cons l ls ih =>
    cases found <;> cases h : p l <;>
      simp [List.foldlM_cons, scanOpen, h, Option.bind, ih, oneOpen]

theorem Clause.openLiteral_eq (d : Clause) (p : Node → Bool) :
    d.openLiteral p = match (d.filter p).toList with
      | [] => some none
      | [l] => some (some l)
      | _ => none := by
  unfold Clause.openLiteral
  rw [← Array.foldlM_toList, scanOpen_eq, Array.toList_filter]
  rfl

/-- One pass of unit propagation over the clauses `db`, from the literals `S`
(true): a conflict (a clause whose literals are all false), or the literals
added (the last literal not false of a clause). -/
def propagatePass (db : Array Clause) (S : Std.HashSet Key) : Option (Std.HashSet Key) :=
  db.foldlM (init := S) fun S d =>
    match d.openLiteral (fun l => !S.contains ⟨negate l⟩) with
    | some none => none
    | some (some l) => some (S.insert ⟨l⟩)
    | none => some S

/-- Unit propagation to a conflict, within `fuel` passes. -/
def propagates (db : Array Clause) : Nat → Std.HashSet Key → Bool
  | 0, _ => false
  | f + 1, S =>
    match propagatePass db S with
    | none => true
    | some S' => if S'.size == S.size then false else propagates db f S'

/-- `c` follows from `db` by reverse unit propagation: assuming its literals
false propagates to a conflict. -/
def rup (db : Array Clause) (c : Clause) : Bool :=
  let S : Std.HashSet Key := c.foldl (fun S l => S.insert ⟨negate l⟩) {}
  propagates db (db.foldl (· + ·.size) 0 + c.size + 1) S

/-- An occurrence index for the prefixes of a clause database. Each literal
stores its own index and the index of its negation. -/
structure UnitIndex where
  private literals : Std.HashMap Key Nat := {}
  private clauses : Array (Array (Nat × Nat)) := #[]
  private occurs : Array (Array Nat) := #[]
  private initial : Array Nat := #[]

private def UnitIndex.number (s : UnitIndex) (l : Node) : Nat × UnitIndex :=
  match s.literals.get? ⟨l⟩ with
  | some i => (i, s)
  | none =>
    let i := s.occurs.size
    (i, { s with literals := s.literals.insert ⟨l⟩ i, occurs := s.occurs.push #[] })

/-- Add a clause after the current prefix. -/
def UnitIndex.push (s : UnitIndex) (c : Clause) : UnitIndex := Id.run do
  let i := s.clauses.size
  let mut s := s
  let mut d := #[]
  for l in c do
    let (p, s') := s.number l
    let (q, s') := s'.number (negate l)
    d := d.push (p, q)
    s := { s' with occurs := s'.occurs.modify q fun is =>
      if is.back? == some i then is else is.push i }
  return { s with
    clauses := s.clauses.push d
    initial := if d.size ≤ 1 then s.initial.push i else s.initial }

def UnitIndex.ofClauses (db : Array Clause) : UnitIndex := db.foldl UnitIndex.push {}

-- Reasons are zero for an unassigned literal, one for an assumption, and
-- the clause index plus two for a propagated literal.
-- A satisfied clause does not propagate. Test falsity first, since the
-- negation of a tautological learned clause can assume both signs.
private def indexedOpen (reasons : Array Nat) (d : Array (Nat × Nat)) : Option (Option Nat) := Id.run do
  let mut openLit := none
  for (p, q) in d do
    if reasons[q]! == 0 then
      if reasons[p]! != 0 || openLit.isSome then return none
      openLit := some p
  return some openLit

-- Visit affected clauses in the same pass and clause order as a full scan.
-- A clause before the current cursor is revisited on the next pass.
private def enqueueAffected (index : UnitIndex) (top p start : Nat) (cursor : Option Nat)
    (todo : Std.TreeSet Nat) : Std.TreeSet Nat := Id.run do
  let mut todo := todo
  for i in index.occurs[p]! do
    if i ≥ top then break
    let next := if cursor.any (i ≤ ·) then start + top else start
    todo := todo.insert (next + i)
  return todo

private def UnitIndex.orderedTrace (index : UnitIndex) (top : Nat) (c : Clause) :
    Option (Nat × Array Nat × Array Nat) := Id.run do
  let mut reasons := Array.replicate index.occurs.size 0
  let mut todo : Std.TreeSet Nat := {}
  for i in index.initial do
    if i ≥ top then break
    todo := todo.insert i
  for l in c do
    let some p := index.literals.get? ⟨negate l⟩ | continue
    if reasons[p]! == 0 then
      reasons := reasons.set! p 1
      todo := enqueueAffected index top p 0 none todo
  let mut trail := #[]
  while let some event := todo.min? do
    todo := todo.erase event
    let i := event % top
    match indexedOpen reasons index.clauses[i]! with
    | some none => return some (i, trail, reasons)
    | some (some p) =>
      if reasons[p]! == 0 then
        reasons := reasons.set! p (i + 2)
        trail := trail.push p
        todo := enqueueAffected index top p (event - i) (some i) todo
    | none => pure ()
  return none

/-- Propagate from the assumptions and the prefix's unit clauses. Scan the
clauses affected by each assignment once it reaches the head of the queue. -/
private def UnitIndex.trace (index : UnitIndex) (top : Nat) (c : Clause) :
    Option (Nat × Array Nat × Array Nat) := Id.run do
  let mut reasons := Array.replicate index.occurs.size 0
  let mut queue := #[]
  for l in c do
    let some p := index.literals.get? ⟨negate l⟩ | continue
    if reasons[p]! == 0 then
      reasons := reasons.set! p 1
      queue := queue.push p
  for i in index.initial do
    if i ≥ top then break
    match indexedOpen reasons index.clauses[i]! with
    | some none => return some (i, queue, reasons)
    | some (some p) =>
      reasons := reasons.set! p (i + 2)
      queue := queue.push p
    | none => pure ()
  let mut head := 0
  while head < queue.size do
    let p := queue[head]!
    head := head + 1
    for i in index.occurs[p]! do
      if i ≥ top then break
      match indexedOpen reasons index.clauses[i]! with
      | some none => return some (i, queue, reasons)
      | some (some q) =>
        reasons := reasons.set! q (i + 2)
        queue := queue.push q
      | none => pure ()
  return none

/-- The clauses used by propagation from the negations of `c`, in proof
order, followed by the conflict. Only clauses before `top` are eligible. -/
def UnitIndex.core (index : UnitIndex) (top : Nat) (c : Clause)
    (ordered : Bool := true) : Option (Array Nat) := Id.run do
  let trace := if ordered then index.orderedTrace top c else index.trace top c
  let some (conflict, trail, reasons) := trace | return none
  let mut needed : Std.HashSet Nat := {}
  let mut pending := #[conflict]
  while !pending.isEmpty do
    let i := pending.back!
    pending := pending.pop
    if needed.contains i then continue
    needed := needed.insert i
    for (_, q) in index.clauses[i]! do
      let j := reasons[q]!
      if 2 ≤ j then pending := pending.push (j - 2)
  let core := trail.filterMap fun p =>
    let j := reasons[p]!
    if j ≥ 2 && needed.contains (j - 2) then some (j - 2) else none
  return some (core.push conflict)

/-! ## Hints by watched literals

The clauses each learned clause follows from, found by unit propagation with two
watched literals per clause, as MiniSat propagates. Only a hint: `rup` checks
the clause from the clauses found (`rupWith`). The watcher is threaded from one
learned clause to the next: the watches stay valid when every literal is
unassigned again, so each check undoes only its own assignments, and costs the
propagation it needs rather than a pass over every clause. -/

/-- The state of the watched-literal propagation. Literals are numbered; a
literal and its negation (`negate`) have separate numbers, related by `neg`. -/
structure Watcher where
  private literals : Std.HashMap Key Nat := {}
  private neg : Array Nat := #[]
  /-- The literals of each clause; the first two are watched. -/
  private clauses : Array (Array Nat) := #[]
  /-- The clauses watching each literal, visited when it becomes false. -/
  private watches : Array (Array Nat) := #[]
  /-- For each literal: 0 if unassigned, 1 if true by assumption, `i + 2` if
  true by the propagation of clause `i`, and 1 if false (its negation is true). -/
  private reason : Array Nat := #[]
  private value : Array UInt8 := #[]
  /-- The clauses of at most one literal. -/
  private units : Array Nat := #[]

namespace Watcher

private def number (w : Watcher) (l : Node) : Nat × Watcher :=
  match w.literals.get? ⟨l⟩ with
  | some i => (i, w)
  | none =>
    let i := w.neg.size
    let j := i + 1
    let { literals, neg, clauses, watches, reason, value, units } := w
    let literals := (literals.insert ⟨l⟩ i).insert ⟨negate l⟩ j
    (i, { literals, clauses, units
          neg := (neg.push j).push i
          watches := (watches.push #[]).push #[]
          reason := (reason.push 0).push 0
          value := (value.push 0).push 0 })

/-- Add a clause, as the next one. -/
def add (w : Watcher) (c : Clause) : Watcher := Id.run do
  let mut w := w
  let mut d : Array Nat := #[]
  for l in c do
    let (p, w') := w.number l
    w := w'
    d := d.push p
  let i := w.clauses.size
  let { literals, neg, clauses, watches, reason, value, units } := w
  let mut watches := watches
  let mut units := units
  if d.size ≤ 1 then units := units.push i
  else
    watches := watches.modify d[0]! (·.push i)
    watches := watches.modify d[1]! (·.push i)
  return { literals, neg, reason, value, units, watches, clauses := clauses.push d }

def ofClauses (db : Array Clause) : Watcher := db.foldl add {}

/-- Value codes: 0 unassigned, 1 true, 2 false. -/
@[inline] private def valTrue : UInt8 := 1
@[inline] private def valFalse : UInt8 := 2

/-- The clauses that unit propagation from the negations of `c` uses, in proof
order, followed by the conflict; only clauses before `top`. The watcher comes
back with every literal unassigned. -/
def trace (w : Watcher) (top : Nat) (c : Clause) : Option (Array Nat) × Watcher := Id.run do
  let { literals, neg, clauses, watches, reason, value, units } := w
  let mut clauses := clauses
  let mut watches := watches
  let mut reason := reason
  let mut value := value
  -- the literals made true, in order
  let mut trail : Array Nat := #[]
  let mut conflict : Option Nat := none
  let mut failed := false
  for l in c do
    let some p := literals.get? ⟨negate l⟩ | continue
    if value[p]! == valFalse then failed := true; break
    if value[p]! == 0 then
      value := (value.set! p valTrue).set! neg[p]! valFalse
      reason := reason.set! p 1
      trail := trail.push p
  if !failed then
    for i in units do
      if i ≥ top then continue
      match clauses[i]![0]? with
      | none => conflict := some i; break
      | some p =>
        if value[p]! == valFalse then conflict := some i; break
        if value[p]! == 0 then
          value := (value.set! p valTrue).set! neg[p]! valFalse
          reason := reason.set! p (i + 2)
          trail := trail.push p
  let mut head := 0
  while !failed && conflict.isNone && head < trail.size do
    let f := neg[trail[head]!]!
    head := head + 1
    -- visit the clauses watching `f`, now false
    let ws := watches[f]!
    watches := watches.set! f #[]
    let mut kept : Array Nat := Array.mkEmpty ws.size
    let mut k := 0
    while k < ws.size do
      let i := ws[k]!
      k := k + 1
      if conflict.isSome || i ≥ top then kept := kept.push i; continue
      let mut d := clauses[i]!
      clauses := clauses.set! i #[]
      if d[0]! == f then d := (d.set! 0 d[1]!).set! 1 f
      let first := d[0]!
      if value[first]! == valTrue then
        clauses := clauses.set! i d
        kept := kept.push i
        continue
      -- a new literal to watch, not false
      let mut found := false
      let mut j := 2
      while j < d.size do
        let q := d[j]!
        if value[q]! != valFalse then
          d := (d.set! 1 q).set! j f
          watches := watches.modify q (·.push i)
          found := true
          break
        j := j + 1
      clauses := clauses.set! i d
      if found then continue
      kept := kept.push i
      if value[first]! == valFalse then conflict := some i
      else
        value := (value.set! first valTrue).set! neg[first]! valFalse
        reason := reason.set! first (i + 2)
        trail := trail.push first
    watches := watches.set! f kept
  -- the clauses the conflict needs, back through the reasons
  let core : Option (Array Nat) := Id.run do
    let some i0 := conflict | return none
    let mut needed : Std.HashSet Nat := {}
    let mut pending := #[i0]
    while !pending.isEmpty do
      let i := pending.back!
      pending := pending.pop
      if needed.contains i then continue
      needed := needed.insert i
      for x in clauses[i]! do
        let r := reason[neg[x]!]!
        if 2 ≤ r then pending := pending.push (r - 2)
    let core := trail.filterMap fun p =>
      let r := reason[p]!
      if r ≥ 2 && needed.contains (r - 2) then some (r - 2) else none
    return some (core.push i0)
  -- unassign
  for p in trail do
    value := (value.set! p 0).set! neg[p]! 0
    reason := reason.set! p 0
  return (core, { literals, neg, clauses, watches, reason, value, units })

end Watcher

/-- Check `c` from the clauses of `db` that a hint names, and from all of
`db` if they do not suffice. -/
def rupWith (hint : Option (Array Nat)) (db : Array Clause) (c : Clause) : Bool :=
  match hint with
  | some core => rup (core.filterMap fun i => db[i]?) c || rup db c
  | none => rup db c

/-- Check learned clauses, adding each accepted one to the watcher. -/
def checkLearnedWith (w : Watcher) (db : Array Clause) : List Clause → Bool
  | [] => rupWith (w.trace db.size #[]).1 db #[]
  | c :: cs =>
    let (hint, w) := w.trace db.size c
    c.all isBool && rupWith hint db c && checkLearnedWith (w.add c) (db.push c) cs

/-- Each learned clause follows from the clauses before it by unit
propagation, and so does the empty clause, from all of them. -/
def checkLearned (db : Array Clause) (learned : List Clause) : Bool :=
  checkLearnedWith (Watcher.ofClauses db) db learned

/-- The clauses of a formula, and an index of them by the addresses of their
literals. -/
private abbrev FormClauses (f : Node) :=
  { p : Array (List Node) × Std.HashMap (List USize) Nat // p.1.toList = inputClauses f false }

/-- What the check of a certificate's clauses keeps from one clause to the
next: the closedness of theory assumptions, which formulas are Boolean trees
(`boolTree`, shared by every formula that contains a subformula), and the
clauses of each justifying formula (`inputClauses`), with an index of them, so
that a clause given as one of them is found at once. -/
private structure CheckCache where
  closed : EqProof.ClosedCache := {}
  trees : BoolTreeCache := {}
  forms : Std.HashMap USize ((f : Node) × FormClauses f) := {}

private def treeOf (n : Node) : StateM CheckCache (BoolTreeOf n) :=
  modifyGet fun s =>
    let t := s.trees
    let s := { s with trees := {} }
    let (r, t) := (boolTreeM n).run t
    (r, { s with trees := t })

private def clausesOf (f : Node) : StateM CheckCache (FormClauses f) := do
  if let some ⟨g, r⟩ := (← get).forms.get? f.addr then
    if h : g = f then return h ▸ r
  let cs := (inputClauses f false).toArray
  let idx := cs.zipIdx.foldl (fun m (d, i) => m.insert (d.map Node.addr) i) {}
  let r : FormClauses f := ⟨(cs, idx), List.toList_toArray⟩
  modify fun s =>
    let fs := s.forms
    let s := { s with forms := {} }
    { s with forms := fs.insert f.addr ⟨f, r⟩ }
  return r

/-- `boolTree f && (inputClauses f false).any (subsumes · c)`, with the caches:
a clause given as one of `f`'s (the same literals in memory) is found by the
index, and otherwise by a scan. -/
private def formCheck (f : Node) (c : Clause) :
    StateM CheckCache { b : Bool // b = (boolTree f && (inputClauses f false).any (subsumes · c)) } := do
  let ⟨t, ht⟩ ← treeOf f
  if h : t then
    let ⟨(cs, idx), hcs⟩ ← clausesOf f
    let scan : { b : Bool // b = (boolTree f && (inputClauses f false).any (subsumes · c)) } :=
      ⟨cs.toList.any (subsumes · c), by rw [← ht, h, Bool.true_and, hcs]⟩
    match hi : idx[c.toList.map Node.addr]? with
    | some i =>
      match hd : cs[i]? with
      | some d =>
        if hs : subsumes d c then
          return ⟨true, by
            rw [← ht, h, Bool.true_and, ← hcs, eq_comm, List.any_eq_true]
            exact ⟨d, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd), hs⟩⟩
        else return scan
      | none => return scan
    | none => return scan
  else return ⟨false, by rw [← ht, Bool.eq_false_iff.mpr h, Bool.false_and]⟩

private def checkClause (inputs : Array Node) (links : Array (Option Node)) : (cj : Clause × Just) →
    StateM CheckCache { b : Bool // b = (cj.1.all isBool && cj.2.check inputs cj.1 (bvLinks := links)) }
  | (c, j) => do
    if h : c.all isBool then
      match hj : j with
      | .theory A p =>
        let ⟨b, hb⟩ ← modifyGet fun (s : CheckCache) =>
          let cc := s.closed
          let s := { s with closed := {} }
          let (r, cc) := (EqProof.closedAssumptionsCached A).run cc
          (r, { s with closed := cc })
        let conflict (as : Array Node) (q : EqProof) := b && EqProof.check as q == some (Node.mkTrue, Node.mkFalse)
        return ⟨(.theory A p : Just).check inputs c conflict links, by
          simp [h, hj, Just.check, conflict, hb, EqProof.checkConflict]⟩
      | .input i =>
        match hi : inputs[i]? with
        | some f =>
          let ⟨b, hb⟩ ← formCheck f c
          return ⟨b, by simp [h, hj, Just.check, hi, hb]⟩
        | none => return ⟨false, by simp [h, hj, Just.check, hi]⟩
      | .bv i =>
        match hi : links[i]?.join with
        | some f =>
          let ⟨b, hb⟩ ← formCheck f c
          return ⟨b, by simp [h, hj, Just.check, hi, hb]⟩
        | none => return ⟨false, by simp [h, hj, Just.check, hi]⟩
      | .lemma F p =>
        if hp : EqProof.check #[] p == some (F, Node.mkTrue) then
          let ⟨b, hb⟩ ← formCheck F c
          return ⟨b, by simp only [h, hj, Just.check, hp, hb, Bool.true_and]⟩
        else return ⟨false, by simp only [h, hj, Just.check, Bool.eq_false_iff.mpr hp, Bool.true_and, Bool.false_and]⟩
      | .defn n =>
        if hc : isConn n then
          let ⟨t, ht⟩ ← treeOf n
          return ⟨t && (defClauses n).any (subsumes · c), by
            simp only [h, hj, Just.check, hc, ← ht, Bool.true_and]⟩
        else return ⟨false, by simp only [h, hj, Just.check, Bool.eq_false_iff.mpr hc, Bool.true_and, Bool.false_and]⟩
      | _ => return ⟨j.check inputs c (bvLinks := links), by simp [h, hj]⟩
    else return ⟨false, by simp [h]⟩

/-- Run cached checks in order, with the same result as the uncached checks. -/
private def allCached {α : Type} {p : α → Bool}
    (check : (a : α) → StateM CheckCache { b : Bool // b = p a }) :
    (as : List α) → StateM CheckCache { b : Bool // b = as.all p }
  | [] => pure ⟨true, rfl⟩
  | a :: as => do
    let ⟨b, hb⟩ ← check a
    if h : b then
      let ⟨rest, hrest⟩ ← allCached check as
      pure ⟨rest, by simp [← hb, h, hrest]⟩
    else pure ⟨false, by simp [← hb, h]⟩

/-- Check the clauses, sharing what their justifications have in common
(`CheckCache`). -/
def Cert.checkClauses (inputs : Array Node) (cert : Cert) : Bool :=
  let links := Bv.BitBlast.replay cert.bvTerms cert.bvAtoms
  ((allCached (checkClause inputs links) cert.clauses.toList).run' {}).1

theorem Cert.checkClauses_eq (inputs : Array Node) (cert : Cert) :
    cert.checkClauses inputs = cert.clauses.all (fun (c, j) =>
      c.all isBool && j.check inputs c (bvLinks := Bv.BitBlast.replay cert.bvTerms cert.bvAtoms)) := by
  unfold Cert.checkClauses
  rw [((allCached (checkClause inputs _) cert.clauses.toList).run' {}).2, Array.all_toList]

/-- **A certificate checks**: its clauses' justifications check, their literals
are formulas, and the learned clauses and then the empty clause follow by unit
propagation (`checkLearned`). -/
def Cert.check (inputs : Array Node) (cert : Cert) : Bool :=
  cert.checkClauses inputs && checkLearned (cert.clauses.map (·.1)) cert.learned.toList

/-- Why a certificate does not check (for diagnosis). -/
def Cert.why (inputs : Array Node) (cert : Cert) : String := Id.run do
  let links := Bv.BitBlast.replay cert.bvTerms cert.bvAtoms
  for (c, j) in cert.clauses do
    if !c.all isBool then return s!"a clause has a literal that is not a formula: {c.toList.map (Node.toSmtLib ·)}"
    if !j.check inputs c (bvLinks := links) then
      let kind := match j with
        | .input i => s!"input {i}"
        | .defn n => s!"definition of {n.toSmtLib}"
        | .theory A _ => s!"theory, assumptions {A.toList.map (Node.toSmtLib ·)}"
        | .lemma F _ => s!"lemma {F.toSmtLib}"
        | .arith A _ => s!"arithmetic, assumptions {A.toList.map (Node.toSmtLib ·)}"
        | .bv i => s!"bit-vector circuit link {i}"
      return s!"the justification ({kind}) of the clause {c.toList.map (Node.toSmtLib ·)} does not check"
  let mut db := cert.clauses.map (·.1)
  for (c, i) in cert.learned.zipIdx do
    if !(c.all isBool && rup db c) then
      return s!"learned clause {i} of {cert.learned.size} does not follow: {c.toList.map (Node.toSmtLib ·)}"
    db := db.push c
  return "the empty clause does not follow"

end Telos.Solver.SatProof
