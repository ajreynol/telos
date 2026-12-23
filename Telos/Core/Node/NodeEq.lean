import Telos.Core.PtrMemo
import Telos.Core.Node.Node

/-!
# Equality of shared nodes

No cvc5 counterpart: cvc5's nodes are unique (its `NodeManager` hash-conses
them), so equal nodes are the same object and comparing them is a pointer test.

`Node.decEq` is constant time on nodes that are the same in memory or whose
hashes differ, and otherwise compares child by child. Two equal copies of a term
(a rewrite read back from CPC, a term rebuilt by a substitution) share no
subterms, so it compares them as trees. That costs exponentially many
comparisons when the copies share subterms within themselves, as the arguments
of nested skolems do.

`Node.decEqShared` compares two shallow nodes (`shallow`) child by child, which
is cheaper than keeping a memo, and for others each pair of subterms once: it remembers the pairs
found equal by their addresses, during one comparison (`PtrPairs`, whose results
are proven not to depend on the addresses). The `@[csimp]` lemmas make
it the compiled equality of nodes in each module that imports this one.
-/

namespace Telos

namespace Node

/-- Equality, immediate for nodes that are the same in memory. -/
private def decEqPtr (a b : Node) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => Node.decEq a b

/-- The nodes found equal, by address (`PtrPairs`). -/
private abbrev EqMemo := PtrPairs (α := Node) (· = ·)

mutual

private partial def eqM (a b : Node) : StateM EqMemo (Decidable (a = b)) :=
  if a.hash != b.hash then return Node.decEq a b else
  PtrPairs.memo id (fun m g => g m) a b (decEqPtr · a) (decEqPtr · b) (fun _ => Node.decEq a b) isTrue
    (fun _ => do
      match ha : a, hb : b with
      | .app o cs, .app p ds =>
        match ← opEqM o p with
        | isFalse h => return isFalse fun e => h (Node.app.inj (ha ▸ hb ▸ e)).1
        | isTrue ho =>
          match ← listEqM cs.toList ds.toList with
          | isFalse h => return isFalse fun e => h (congrArg Array.toList (Node.app.inj (ha ▸ hb ▸ e)).2)
          | isTrue hl => return isTrue (by rw [ha, hb, ho, Array.toList_inj.mp hl])
      | .skolem i cs, .skolem j ds =>
        if hi : i = j then
          match ← listEqM cs.toList ds.toList with
          | isFalse h =>
            return isFalse fun e => h (congrArg Array.toList (Node.skolem.inj (ha ▸ hb ▸ e)).2)
          | isTrue hl => return isTrue (by rw [ha, hb, hi, Array.toList_inj.mp hl])
        else return isFalse fun e => hi (Node.skolem.inj (ha ▸ hb ▸ e)).1
      | _, _ => return Node.decEq a b)
    (fun | isTrue h => some ⟨h⟩ | isFalse _ => none)

private partial def opEqM (o p : Op) : StateM EqMemo (Decidable (o = p)) := do
  match ho : o, hp : p with
  | .node k f, .node l g =>
    if hk : k = l then
      match ← eqM f g with
      | isTrue hf => return isTrue (by rw [ho, hp, hk, hf])
      | isFalse hf => return isFalse fun e => hf (Op.node.inj (ho ▸ hp ▸ e)).2
    else return isFalse fun e => hk (Op.node.inj (ho ▸ hp ▸ e)).1
  | _, _ => return Op.decEq o p

private partial def listEqM : (l m : List Node) → StateM EqMemo (Decidable (l = m))
  | [], [] => return isTrue rfl
  | [], _ :: _ | _ :: _, [] => return isFalse fun e => by cases e
  | x :: xs, y :: ys => do
    match ← eqM x y with
    | isFalse h => return isFalse fun e => h (List.cons.inj e).1
    | isTrue h =>
      match ← listEqM xs ys with
      | isFalse h' => return isFalse fun e => h' (List.cons.inj e).2
      | isTrue h' => return isTrue (h ▸ h' ▸ rfl)

end

/-- Whether the term has at most `d` levels of applications (constants and
variables have none): few enough to compare it as a tree. -/
private def shallow : Nat → Node → Bool
  | 0, .app .. | 0, .skolem .. => false
  | d + 1, .app o cs => (match o with | .node _ f => shallow d f | _ => true) && cs.all (shallow d)
  | d + 1, .skolem _ cs => cs.all (shallow d)
  | _, _ => true

@[noinline] private def decEqCopies (a b : Node) : Decidable (a = b) :=
  if shallow 3 a then Node.decEq a b else (eqM a b).run' {}

/-- `Node.decEq`, comparing each pair of shared subterms once. The memo is
made only for nodes that are not the same in memory and have equal hashes. -/
def decEqShared (a b : Node) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if h : a.hash = b.hash then decEqCopies a b else isFalse fun e => h (congrArg Node.hash e)

@[csimp] theorem decEq_csimp : @Node.decEq = @decEqShared :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

@[csimp] theorem instDecidableEq_csimp : @instDecidableEqNode = @decEqShared :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

/-- `u = a`, immediate for nodes that are the same in memory, for caches by
address (`PtrMemo`). -/
def same (a u : Node) : Decidable (u = a) := decEqShared u a

/-- `==` on nodes, by `decEqShared`. -/
def beqShared (a b : Node) : Bool := @decide (a = b) (decEqShared a b)

/-- The `BEq` instance of nodes, by `decEqShared`. -/
@[instance_reducible] def instBEqShared : BEq Node := ⟨beqShared⟩

@[csimp] theorem instBEq_csimp : @instBEqNode = @instBEqShared := by
  show BEq.mk _ = BEq.mk _
  congr 1; funext a b
  exact congrArg (fun d : Decidable (a = b) => @decide (a = b) d) (Subsingleton.elim _ _)

end Node

end Telos
