import Telos.Core.Node.FastType
import Telos.Core.Node.Key
import Std.Tactic.BVDecide.Bitblast

/-!
# Incremental bit-blasting

Each BV atom gets an output in one shared Std AIG. The SAT stream sees the
gates as Boolean nodes over bit extracts of the original terms, so the existing
CNF definitions and learned-clause checker can be used for the circuit.
-/

open Eo Smtm
open Std.Tactic.BVDecide Std.Sat

namespace Telos.Solver.BvBlast

structure Inputs where
  terms : Array Node := #[]
  ids : Std.HashMap Key Nat := {}
  deriving Inhabited

def Inputs.add (s : Inputs) (n : Node) : Inputs :=
  if s.ids.contains ⟨n⟩ then s
  else { terms := s.terms.push n, ids := s.ids.insert ⟨n⟩ s.terms.size }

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

/-- Compile the supported word operations, sharing all other word terms as
inputs. Their bits denote extracts of the terms themselves. -/
def word (inputs : Inputs) (w : Nat) (n : Node) : Option (BVExpr w) :=
  if width? n != some w then none else
  match n with
  | .const (.bitVector _ value) => some (.const (BitVec.ofInt w value))
  | .app (.kind .BITVECTOR_ADD) cs =>
    if h : cs.size = 2 then
      return .bin (← word inputs w cs[0]) .add (← word inputs w cs[1])
    else none
  | _ => inputExpr inputs w n
termination_by sizeOf n
decreasing_by
  all_goals simp_wf
  all_goals first | (have := Array.sizeOf_getElem cs 0 (by omega); omega) |
                    (have := Array.sizeOf_getElem cs 1 (by omega); omega)

def comparison (k : Kind) : Option BVBinPred :=
  if k = .EQUAL then some .eq else if k = .BITVECTOR_ULT then some .ult else none

def predicate (inputs : Inputs) (n : Node) : Option BVLogicalExpr :=
  match n with
  | .app (.kind k) cs =>
    if h : cs.size = 2 then do
      let op ← comparison k
      let w ← width? cs[0]
      return .literal (.bin (← word inputs w cs[0]) op (← word inputs w cs[1]))
    else none
  | _ => none

/-- Register the leaves before compiling an atom. -/
partial def collect (s : Inputs) (n : Node) : Inputs :=
  match n with
  | .const (.bitVector ..) => s
  | .app (.kind .BITVECTOR_ADD) #[a, b] => collect (collect s a) b
  | _ => s.add n

def collectAtom (s : Inputs) (n : Node) : Inputs :=
  match n with
  | .app (.kind k) #[a, b] =>
    if (k == .EQUAL || k == .BITVECTOR_ULT) && (width? a).isSome then collect (collect s a) b else s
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
circuit. The returned formula is the value of this atom's output gate. -/
def extend (s : Circuit) (inputs : Inputs) (atom : Node) : Option (Node × Circuit) := do
  let p ← predicate inputs atom
  let blasted := p.bitblastWithCache s.aig s.cache
  let e := blasted.result.val
  let nodes := addGates inputs.terms e.aig (e.aig.decls.size - s.nodes.size) s.nodes
  nodes[e.ref.gate]?.map fun n =>
    (Node.eqNode atom (invert n e.ref.invert), { aig := e.aig, cache := blasted.cache, nodes })

def replayFrom (inputs : Inputs) (circuit : Circuit) : List Node → List (Option Node)
  | [] => []
  | atom :: rest =>
    match extend circuit inputs atom with
    | some (link, next) => some link :: replayFrom inputs next rest
    | none => none :: replayFrom inputs circuit rest

/-- Replay the output links with one variable indexing for the whole solve. -/
def replay (terms atoms : Array Node) : Array (Option Node) :=
  (replayFrom (Inputs.ofTerms terms) {} atoms.toList).toArray

end Telos.Solver.BvBlast
