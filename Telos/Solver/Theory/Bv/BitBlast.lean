import Telos.Core.Node.FastType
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

/-- Compile the supported word operations, sharing all other word terms as
inputs. Their bits denote extracts of the terms themselves. -/
def word (inputs : Inputs) (w : Nat) (n : Node) : Option (BVExpr w) :=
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
          return .extract lo.toNat w (← word inputs v cs[0])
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
            return h ▸ signExtendWord count.toNat (← word inputs v cs[0])
          else none
        else none
      else none
    else none
  | .app (.kind k) cs =>
    match k with
    | .BITVECTOR_NOT =>
      if h : cs.size = 1 then return .un .not (← word inputs w cs[0]) else none
    | .BITVECTOR_NEG =>
      if h : cs.size = 1 then return negWord (← word inputs w cs[0]) else none
    | .BITVECTOR_SUB =>
      if h : cs.size = 2 then
        return .bin (← word inputs w cs[0]) .add (negWord (← word inputs w cs[1]))
      else none
    | .BITVECTOR_COMP => do
      if hc : cs.size = 2 then
        if hw : w = 1 then
          let v ← width? cs[0]
          let x ← word inputs v cs[0]
          let y ← word inputs v cs[1]
          return hw.symm ▸ compBits x y v
        else none
      else none
    | .BITVECTOR_ITE =>
      if h : cs.size = 3 then
        return iteWord (← word inputs 1 cs[0]) (← word inputs w cs[1]) (← word inputs w cs[2])
      else none
    | .BITVECTOR_CONCAT => do
      if cs.size < 2 then none else
      let es ← cs.attach.toList.mapM fun ⟨x, _⟩ => do
        let v ← width? x
        return ⟨v, ← word inputs v x⟩
      let e := concatWords es
      if h : e.1 = w then return h ▸ e.2 else none
    | k =>
      match chainOp k with
      | some (op, nil) => do
        if cs.size < 2 then none else
        let es ← cs.attach.toList.mapM fun ⟨x, _⟩ => word inputs w x
        return es.foldr (fun x y => .bin x op y) (.const (BitVec.ofInt w nil))
      | none =>
        match wordBinOp k with
        | some op =>
          if h : cs.size = 2 then
            return op.compile (← word inputs w cs[0]) (← word inputs w cs[1])
          else none
        | none => inputExpr inputs w n
  | _ => inputExpr inputs w n
termination_by sizeOf n
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Array.sizeOf_getElem cs 0 (by omega); omega)
    | (have := Array.sizeOf_getElem cs 1 (by omega); omega)
    | (have := Array.sizeOf_getElem cs 2 (by omega); omega)
    | (have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

def comparison (k : Kind) (x y : BVExpr w) : Option BVLogicalExpr :=
  match k with
  | .EQUAL => some (.literal (.bin x .eq y))
  | .BITVECTOR_ULT => some (.literal (.bin x .ult y))
  | .BITVECTOR_SLT =>
    let signDiff : BVLogicalExpr :=
      .gate .xor (.literal (.getLsbD x (w - 1))) (.literal (.getLsbD y (w - 1)))
    some (.gate .xor signDiff (.literal (.bin x .ult y)))
  | _ => none

def predicate (inputs : Inputs) (n : Node) : Option BVLogicalExpr :=
  match n with
  | .app (.kind k) cs =>
    if h : cs.size = 2 then do
      if k != .EQUAL && k != .BITVECTOR_ULT && k != .BITVECTOR_SLT then none else
      let w ← width? cs[0]
      comparison k (← word inputs w cs[0]) (← word inputs w cs[1])
    else none
  | _ => none

/-- Register the leaves before compiling an atom. -/
partial def collect (s : Inputs) (n : Node) : Inputs :=
  if s.seen.contains ⟨n⟩ then s else
  match n with
  | .const (.bitVector ..) => s
  | .app (.indexed .BITVECTOR_EXTRACT #[_, _]) #[x] => collect (s.visit n) x
  | .app (.indexed .BITVECTOR_SIGN_EXTEND #[_]) #[x] => collect (s.visit n) x
  | .app (.kind k) cs =>
    if (chainOp k).isSome || k == .BITVECTOR_CONCAT ||
        ((k == .BITVECTOR_NOT || k == .BITVECTOR_NEG) && cs.size == 1) ||
        ((k == .BITVECTOR_SUB || k == .BITVECTOR_COMP || (wordBinOp k).isSome) && cs.size == 2) ||
        (k == .BITVECTOR_ITE && cs.size == 3) then
      cs.foldl collect (s.visit n)
    else s.add n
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
  deriving Inhabited

/-- The supplied input indices must remain stable for the lifetime of the
circuit. The returned formula is the value of this atom's output gate, with
the circuit extended by it; or none, with the circuit unchanged, for an atom
that is not bit-blasted. The circuit is returned in both cases, and taken
apart first, so that its arrays are extended in place. (The output gate is
always among the lowered nodes; were it not, the extended circuit would be
returned without a link.) -/
def extend (s : Circuit) (inputs : Inputs) (atom : Node) : Option Node × Circuit :=
  let ⟨aig, cache, nodes⟩ := s
  match predicate inputs atom with
  | none => (none, ⟨aig, cache, nodes⟩)
  | some p =>
    let blasted := p.bitblastWithCache aig cache
    let e := blasted.result.val
    let nodes := addGates inputs.terms e.aig (e.aig.decls.size - nodes.size) nodes
    let link := nodes[e.ref.gate]?.map fun n => Node.eqNode atom (invert n e.ref.invert)
    (link, { aig := e.aig, cache := blasted.cache, nodes })

def replayFrom (inputs : Inputs) (circuit : Circuit) : List Node → List (Option Node)
  | [] => []
  | atom :: rest =>
    let (link, next) := extend circuit inputs atom
    link :: replayFrom inputs next rest

/-- Replay the output links with one variable indexing for the whole solve. -/
def replay (terms atoms : Array Node) : Array (Option Node) :=
  (replayFrom (Inputs.ofTerms terms) {} atoms.toList).toArray

end Telos.Solver.Bv.BitBlast
