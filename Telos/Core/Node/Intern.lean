import Std.Data.HashMap
import Telos.Core.Node.Key

/-!
# One copy of each node

cvc5's nodes are unique (its `NodeManager` hash-conses them). telos's are not:
equal terms built apart are copies of each other, and only a comparison in full
shows that they are equal. `intern` gives the one copy kept of a node. Nodes
are interned from the leaves up, so equal subterms share a representative
before their parents are compared. The copy kept is the first one met.

Used by the proof printer (`Telos/Core/Proof/Shared.lean`), and for the formulas
that enter the theory engine (`Telos.Solver.internC`).
-/

namespace Telos.Proof

/-- The nodes interned, and the interned form of each node visited. Nothing
can depend on which there are (`PtrMemo`): an interned node is equal to the
node it stands for, and only its place in memory differs. -/
structure InternState where
  private nodes : Squash (Std.HashMap Key Node) := Squash.mk {}
  private seen : PtrMemo (fun n : Node => n) := {}

private instance : Subsingleton InternState :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => by rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩

private abbrev Interned (n : Node) := { m : Node // m = n }
private instance (n : Node) : Inhabited (Interned n) := ⟨⟨n, rfl⟩⟩
private instance (n : Node) : Subsingleton (Interned n) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
private instance (n : Node) : Subsingleton (Interned n × InternState) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => Prod.ext (Subtype.ext (a.2.trans b.2.symm)) (Subsingleton.elim s t)⟩
private instance (ns : List Node) : Inhabited { ms : List Node // ms = ns } := ⟨⟨ns, rfl⟩⟩

/-- The one copy kept of `n`, whose children are interned. -/
private def keepOne (n : Node) : StateM InternState (Interned n) := fun ⟨nodes, seen⟩ =>
  Squash.lift (β := Interned n × InternState) nodes fun nodes =>
    let fresh (_ : Unit) : Interned n × InternState := (⟨n, rfl⟩, ⟨Squash.mk (nodes.insert ⟨n⟩ n), seen⟩)
    match nodes.get? ⟨n⟩ with
    | some m => if h : m = n then (⟨m, h⟩, ⟨Squash.mk nodes, seen⟩) else fresh ()
    | none => fresh ()

/-- `n` itself if its children `cs` are the same in memory as the interned ones
`xs`, else `r`, which is `n` rebuilt from them. So a term that is the first of its
kind is kept as it is, and what was stored by it before (the node order of the
input formulas) is still found without a comparison. Both are equal to `n`, so
the choice cannot be seen (`PtrPairs.memo`, here for its test of the addresses
only: nothing is remembered). -/
private def keepSame (n : Node) (r : Interned n) : (cs xs : List Node) → Interned n
  | c :: cs, x :: xs =>
    (PtrPairs.memo (σ := PtrPairs (α := Node) (· = ·)) id (fun m g => g m) c x (Node.same c) (Node.same x)
      (same := fun _ => keepSame n r cs xs) (known := fun _ => r) (compute := fun _ => return r)
      (holds := fun _ => none)).run' {}
  | _, _ => ⟨n, rfl⟩

mutual

/-- Intern the children before looking up their parent, and visit each
original node only once. -/
private partial def internM (n : Node) : StateM InternState (Interned n) :=
  PtrMemo.memo (·.seen) (fun s g => { s with seen := g s.seen }) n (Node.same n) fun _ => do
    match h : n with
    | .app op cs =>
      let ⟨xs, hx⟩ ← internListM cs.toList
      let ⟨r, hr⟩ := keepSame n ⟨.app op xs.toArray, by rw [hx, h]⟩ cs.toList xs
      let ⟨m, hm⟩ ← keepOne r
      return ⟨m, by rw [hm, hr, h]⟩
    | .skolem id cs =>
      let ⟨xs, hx⟩ ← internListM cs.toList
      let ⟨r, hr⟩ := keepSame n ⟨.skolem id xs.toArray, by rw [hx, h]⟩ cs.toList xs
      let ⟨m, hm⟩ ← keepOne r
      return ⟨m, by rw [hm, hr, h]⟩
    | _ => keepOne n

private partial def internListM : (ns : List Node) → StateM InternState { ms : List Node // ms = ns }
  | [] => return ⟨[], rfl⟩
  | n :: ns => do
    let ⟨m, hm⟩ ← internM n
    let ⟨ms, hms⟩ ← internListM ns
    return ⟨m :: ms, by rw [hm, hms]⟩

end

/-- `n`, sharing in memory its subterms equal to ones interned before. -/
def intern (n : Node) : StateM InternState Node := return (← internM n).1

end Telos.Proof
