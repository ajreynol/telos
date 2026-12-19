import Telos.Core.Node.SmtTypeFast
import Telos.Core.Node.Key
import Std.Tactic.BVDecide.Bitblast

/-!
# Incremental bit-blasting

Each BV atom gets an output in one shared Std AIG. The SAT stream sees the
gates as Boolean nodes over bit extracts of the original terms, so the existing
CNF definitions and learned-clause checker can be used for the circuit.

cvc5's counterpart is its bit-blasting solver (`src/theory/bv/bv_solver_bitblast.cpp`),
which blasts into its SAT solver; this circuit is telos's own.
-/

open Eo Smtm
open Std.Tactic.BVDecide Std.Sat

namespace Telos.Solver.Bv.BitBlast

/-- The function kinds registered by `TheoryBV::finishInit`. -/
def congruenceKind : Kind → Bool
  | .BITVECTOR_CONCAT | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_EXTRACT => true
  | _ => false

structure Inputs where
  terms : Array Node := #[]
  ids : Std.HashMap Key Nat := {}
  /-- The operations whose leaves are registered (`collect`): terms are DAGs,
  within an atom and between atoms. -/
  seen : Std.HashSet Key := {}
  deriving Inhabited

def Inputs.add (s : Inputs) (n : Node) : Inputs :=
  if s.ids.contains ⟨n⟩ then s
  else { s with terms := s.terms.push n, ids := s.ids.insert ⟨n⟩ s.terms.size }

def Inputs.visit (s : Inputs) (n : Node) : Inputs := { s with seen := s.seen.insert ⟨n⟩ }

/-- `s` without the inputs added after its first `n`, as if they had not been
added. -/
def Inputs.truncate (s : Inputs) (n : Nat) : Inputs :=
  let ⟨terms, ids, _⟩ := s
  let ids := (terms.extract n terms.size).foldl (fun ids t => ids.erase ⟨t⟩) ids
  { terms := terms.shrink n, ids }

def Inputs.ofTerms (terms : Array Node) : Inputs :=
  { terms, ids := terms.zipIdx.foldl (fun ids (n, i) => ids.insert ⟨n⟩ i) {} }

/-- The width of a BV term, including terms belonging to another theory. -/
def width? (n : Node) : Option Nat :=
  match n.smtTypeF with
  | .BitVec w => some w
  | _ => none

def inputExpr (inputs : Inputs) (w : Nat) (n : Node) : Option (BVExpr w) :=
  match inputs.ids.get? ⟨n⟩ with
  | some i => if inputs.terms[i]? = some n then some (.var i) else none
  | none => none

/-- The right-associated word operations and the identities at the end of
their chains. -/
def chainOp : Kind → Option (BVBinOp × Int)
  | .BITVECTOR_ADD => some (.add, 0)
  | .BITVECTOR_MULT => some (.mul, 1)
  | .BITVECTOR_AND => some (.and, -1)
  | .BITVECTOR_OR => some (.or, 0)
  | .BITVECTOR_XOR => some (.xor, 0)
  | _ => none

def concatWords : List (Σ w, BVExpr w) → Σ w, BVExpr w
  | [] => ⟨0, .const 0⟩
  | x :: xs =>
    let rest := concatWords xs
    ⟨x.1 + rest.1, .append x.2 rest.2 rfl⟩

def negWord (x : BVExpr w) : BVExpr w := .bin (.un .not x) .add (.const (BitVec.ofNat w 1))

/-- Extend the word with copies of its most significant bit. -/
def signExtendWord (count : Nat) (x : BVExpr w) : BVExpr (count + w) :=
  .append (.replicate count (.extract (w - 1) 1 x) (Nat.one_mul count).symm) x rfl

/-- The bits below `count` agree. The result is a one-bit word. -/
def compBits (x y : BVExpr w) : Nat → BVExpr 1
  | 0 => .const 1
  | i + 1 =>
    let same := .un .not (.bin (.extract i 1 x) .xor (.extract i 1 y))
    .bin (compBits x y i) .and same

/-- Each result bit is constrained to be the selected branch's bit. -/
def iteWord (c : BVExpr 1) (t e : BVExpr w) : BVExpr w :=
  let mask : BVExpr w := .replicate w c (Nat.one_mul w).symm
  .bin (.bin (.un .not mask) .or t) .and (.bin mask .or e)

inductive WordBinOp where
  | udiv | urem | shl | lshr | ashr

def wordBinOp : Kind → Option WordBinOp
  | .BITVECTOR_UDIV => some .udiv
  | .BITVECTOR_UREM => some .urem
  | .BITVECTOR_SHL => some .shl
  | .BITVECTOR_LSHR => some .lshr
  | .BITVECTOR_ASHR => some .ashr
  | _ => none

def WordBinOp.eval : WordBinOp → BitVec w → BitVec w → BitVec w
  | .udiv, x, y => x.smtUDiv y
  | .urem, x, y => x % y
  | .shl, x, y => if w ≤ y.toNat then 0 else x <<< y.toNat
  | .lshr, x, y => x >>> y.toNat
  | .ashr, x, y => x.sshiftRight y.toNat

def WordBinOp.compile : WordBinOp → BVExpr w → BVExpr w → BVExpr w
  | .udiv, x, y =>
    -- SMT-LIB division by zero produces all ones. Lean's division produces zero.
    let zero := compBits y (.const 0) w
    let mask : BVExpr w := .replicate w zero (Nat.one_mul w).symm
    -- Identical inputs have quotient one when nonzero.
    let quotient := if x = y then .const 1 else .bin x .udiv y
    .bin quotient .or mask
  | .urem, x, y => .bin x .umod y
  | .shl, x, y => .shiftLeft x y
  | .lshr, x, y => .shiftRight x y
  | .ashr, x, y => .arithShiftRight x y

/-- Compile a supported word operation from the words `child` of its children,
sharing all other word terms as inputs. Their bits denote extracts of the terms
themselves. -/
def word (inputs : Inputs) (child : (v : Nat) → Node → Option (BVExpr v)) (w : Nat) (n : Node) :
    Option (BVExpr w) :=
  if width? n != some w then none else
  match n with
  | .const (.bitVector _ value) => some (.const (BitVec.ofInt w value))
  | .app (.indexed .BITVECTOR_EXTRACT is) cs => do
    if hi : is.size = 2 then
      if hc : cs.size = 1 then
        let lo := is[1]
        let hi := is[0]
        let v ← width? cs[0]
        if 0 ≤ lo && lo ≤ hi && hi.toNat < v && w == hi.toNat + 1 - lo.toNat then
          return .extract lo.toNat w (← child v cs[0])
        else none
      else none
    else none
  | .app (.indexed .BITVECTOR_SIGN_EXTEND is) cs => do
    if hi : is.size = 1 then
      if hc : cs.size = 1 then
        let v ← width? cs[0]
        let count := is[0]
        if 0 ≤ count then
          if h : count.toNat + v = w then
            return h ▸ signExtendWord count.toNat (← child v cs[0])
          else none
        else none
      else none
    else none
  | .app (.kind k) cs =>
    match k with
    | .BITVECTOR_NOT =>
      if h : cs.size = 1 then return .un .not (← child w cs[0]) else none
    | .BITVECTOR_NEG =>
      if h : cs.size = 1 then return negWord (← child w cs[0]) else none
    | .BITVECTOR_SUB =>
      if h : cs.size = 2 then
        return .bin (← child w cs[0]) .add (negWord (← child w cs[1]))
      else none
    | .BITVECTOR_COMP => do
      if hc : cs.size = 2 then
        if hw : w = 1 then
          let v ← width? cs[0]
          let x ← child v cs[0]
          let y ← child v cs[1]
          return hw.symm ▸ compBits x y v
        else none
      else none
    | .BITVECTOR_ITE =>
      if h : cs.size = 3 then
        return iteWord (← child 1 cs[0]) (← child w cs[1]) (← child w cs[2])
      else none
    | .BITVECTOR_CONCAT => do
      if cs.size < 2 then none else
      let es ← cs.toList.mapM fun x => do
        let v ← width? x
        return ⟨v, ← child v x⟩
      let e := concatWords es
      if h : e.1 = w then return h ▸ e.2 else none
    | k =>
      match chainOp k with
      | some (op, nil) => do
        if cs.size < 2 then none else
        let es ← cs.toList.mapM (child w)
        return es.foldr (fun x y => .bin x op y) (.const (BitVec.ofInt w nil))
      | none =>
        match wordBinOp k with
        | some op =>
          if h : cs.size = 2 then
            return op.compile (← child w cs[0]) (← child w cs[1])
          else none
        | none => inputExpr inputs w n
  | _ => inputExpr inputs w n

/-- Whether `word` compiles `n` from the words of its children. -/
def isCompiled (n : Node) : Bool :=
  match n with
  | .app (.indexed .BITVECTOR_EXTRACT is) cs => is.size == 2 && cs.size == 1
  | .app (.indexed .BITVECTOR_SIGN_EXTEND is) cs => is.size == 1 && cs.size == 1
  | .app (.kind k) cs =>
    (chainOp k).isSome || k == .BITVECTOR_CONCAT ||
      ((k == .BITVECTOR_NOT || k == .BITVECTOR_NEG) && cs.size == 1) ||
      ((k == .BITVECTOR_SUB || k == .BITVECTOR_COMP || (wordBinOp k).isSome) && cs.size == 2) ||
      (k == .BITVECTOR_ITE && cs.size == 3)
  | _ => false

/-- The words of the terms compiled so far. Terms are DAGs: each is compiled
once, and its word is one object, which is what makes the lookups in the cache
of the circuit (`BVExpr.Cache`) constant time. -/
abbrev Words := Std.HashMap Key (Σ w, BVExpr w)

def Words.find? (s : Words) (w : Nat) (n : Node) : Option (BVExpr w) :=
  match s.get? ⟨n⟩ with
  | some e => if h : e.1 = w then some (h ▸ e.2) else none
  | none => none

/-- `s` with the word of `n`, whose children have theirs. -/
def Words.compile (inputs : Inputs) (s : Words) (n : Node) : Option Words := do
  let w ← width? n
  let e ← word inputs s.find? w n
  return s.insert ⟨n⟩ ⟨w, e⟩

/-- `s` with the words of `n` and of the terms it is compiled from, or none if
one of them is not compiled. -/
def Words.add (inputs : Inputs) (s : Words) (n : Node) : Option Words :=
  if s.contains ⟨n⟩ then some s else
  match n with
  | .app op cs =>
    if isCompiled (.app op cs) then
      let words : Option Words := cs.attach.toList.foldlM (fun s ⟨c, _⟩ => Words.add inputs s c) s
      words.bind (·.compile inputs (.app op cs))
    else s.compile inputs (.app op cs)
  | n => s.compile inputs n
termination_by sizeOf n
decreasing_by simp_wf; have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; omega

def comparison (k : Kind) (x y : BVExpr w) : Option BVLogicalExpr :=
  match k with
  | .EQUAL => some (.literal (.bin x .eq y))
  | .BITVECTOR_ULT => some (.literal (.bin x .ult y))
  | .BITVECTOR_SLT =>
    let signDiff : BVLogicalExpr :=
      .gate .xor (.literal (.getLsbD x (w - 1))) (.literal (.getLsbD y (w - 1)))
    some (.gate .xor signDiff (.literal (.bin x .ult y)))
  | _ => none

/-- The formula of an atom, and the words with those compiled for it. They are
dropped if the atom is not compiled after all: its inputs may be taken back
(`Inputs.truncate`). -/
def predicate (inputs : Inputs) (words : Words) (n : Node) : Option BVLogicalExpr × Words :=
  match n with
  | .app (.kind k) cs =>
    if h : cs.size = 2 then
      if k != .EQUAL && k != .BITVECTOR_ULT && k != .BITVECTOR_SLT then (none, words) else
      match width? cs[0] with
      | none => (none, words)
      | some w =>
        match (words.add inputs cs[0]).bind (·.add inputs cs[1]) with
        | none => (none, {})
        | some words =>
          match (do comparison k (← words.find? w cs[0]) (← words.find? w cs[1])) with
          | none => (none, {})
          | some e => (some e, words)
    else (none, words)
  | _ => (none, words)

/-- Register the leaves before compiling an atom. -/
partial def collect (s : Inputs) (n : Node) : Inputs :=
  if s.seen.contains ⟨n⟩ then s else
  match n with
  | .const (.bitVector ..) => s
  | .app _ cs => if isCompiled n then cs.foldl collect (s.visit n) else s.add n
  | _ => s.add n

def collectAtom (s : Inputs) (n : Node) : Inputs :=
  match n with
  | .app (.kind k) #[a, b] =>
    if (k == .EQUAL || k == .BITVECTOR_ULT || k == .BITVECTOR_SLT) && (width? a).isSome then
      collect (collect s a) b
    else s
  | _ => s

def bit (n : Node) (i : Nat) : Node :=
  Node.eqNode (Node.mkIndexedNode .BITVECTOR_EXTRACT #[i, i] #[n]) (.const (.bitVector 1 1))

def invert (n : Node) (neg : Bool) : Node := if neg then Node.notNode n else n

def inputBit (inputs : Array Node) (v : BVBit) : Node :=
  let n := inputs[v.var]?.getD Node.mkFalse
  if v.idx.val < (width? n).getD 0 then bit n v.idx.val else Node.mkFalse

def gate (inputs : Array Node) (nodes : Array Node) : AIG.Decl BVBit → Node
  | .false => Node.mkFalse
  | .atom v => inputBit inputs v
  | .gate l r =>
    Node.andNode (invert (nodes[l.gate]?.getD Node.mkFalse) l.invert)
                 (invert (nodes[r.gate]?.getD Node.mkFalse) r.invert)

/-- Lower only the gates added since the previous atom. -/
def addGates (inputs : Array Node) (aig : AIG BVBit) : Nat → Array Node → Array Node
  | 0, nodes => nodes
  | count + 1, nodes =>
    let n := gate inputs nodes (aig.decls[nodes.size]?.getD .false)
    addGates inputs aig count (nodes.push n)

structure Circuit where
  aig : AIG BVBit := AIG.empty
  cache : BVExpr.Cache aig := .empty
  nodes : Array Node := #[]
  words : Words := {}
  deriving Inhabited

/-- The supplied input indices must remain stable for the lifetime of the
circuit. The returned formula is the value of this atom's output gate, with
the circuit extended by it; or none, with the gates unchanged, for an atom
that is not bit-blasted. The circuit is returned in both cases, and taken
apart first, so that its arrays are extended in place. (The output gate is
always among the lowered nodes; were it not, the extended circuit would be
returned without a link.) -/
def extend (s : Circuit) (inputs : Inputs) (atom : Node) : Option Node × Circuit :=
  let ⟨aig, cache, nodes, words⟩ := s
  match predicate inputs words atom with
  | (none, words) => (none, ⟨aig, cache, nodes, words⟩)
  | (some p, words) =>
    let blasted := p.bitblastWithCache aig cache
    let e := blasted.result.val
    let nodes := addGates inputs.terms e.aig (e.aig.decls.size - nodes.size) nodes
    let link := nodes[e.ref.gate]?.map fun n => Node.eqNode atom (invert n e.ref.invert)
    (link, { aig := e.aig, cache := blasted.cache, nodes, words })

def replayFrom (inputs : Inputs) (circuit : Circuit) : List Node → List (Option Node)
  | [] => []
  | atom :: rest =>
    let (link, next) := extend circuit inputs atom
    link :: replayFrom inputs next rest

/-- Replay the output links with one variable indexing for the whole solve. -/
def replay (terms atoms : Array Node) : Array (Option Node) :=
  (replayFrom (Inputs.ofTerms terms) {} atoms.toList).toArray

end Telos.Solver.Bv.BitBlast
