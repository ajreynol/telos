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

`Node.decEqShared` first compares two nodes child by child up to a small number of
nodes (`eqWithin`), skipping the subterms that are the same in memory, which is
cheaper than keeping a memo. If that is not enough, it compares each pair of
subterms once: it remembers the pairs found equal by their addresses, during one
comparison (`PtrPairs`). The results of both are proven not to depend on the
addresses. The `@[csimp]` lemmas make it the compiled equality of nodes in each
module that imports this one.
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

/-- What a comparison with a budget found: `0`, nothing; otherwise the terms are
equal, and this is what is left of the budget. -/
private abbrev Found (P : Prop) := Squash { n : UInt32 // n ≠ 0 → P }

/-- Nothing found. -/
private def Found.none {P : Prop} : Found P := Squash.mk ⟨0, fun h => absurd rfl h⟩

private instance {P : Prop} : Inhabited (Found P) := ⟨Found.none⟩

/-- `P`, with the budget `n` left, if `P` holds. -/
@[inline] private def Found.of {P : Prop} (d : Decidable P) (n : UInt32) : Found P :=
  match d with
  | isTrue h => Squash.mk ⟨n, fun _ => h⟩
  | isFalse _ => Found.none

/-- `P`, from what was found of `Q` and then, with what that left, of `R`. -/
@[inline] private def Found.and {P Q R : Prop} (q : Found Q) (r : UInt32 → Found R) (h : Q → R → P) : Found P :=
  Squash.lift q fun ⟨n, hq⟩ =>
    if hn : n = 0 then Found.none else
    Squash.lift (r n) fun ⟨m, hr⟩ => Squash.mk ⟨m, fun hm => h (hq hn) (hr hm)⟩

mutual

/-- Compare two terms as trees, except for the subterms that are the same in
memory, as far as the budget `n` of comparisons goes. It has no memo: most copies
differ from each other only in a few nodes at the top. -/
private partial def eqWithin (a b : Node) (n : UInt32) : Found (a = b) :=
  ifSamePtr a b (fun _ => Found.of (decEqPtr a b) n) fun _ =>
    if n ≤ 1 || a.hash != b.hash then Found.none else
    match ha : a, hb : b with
    | .app o cs, .app p ds =>
      if hs : cs.size = ds.size then
        Found.and (opEqWithin o p (n - 1)) (childrenEqWithin cs ds hs 0) fun ho hc => by
          rw [ho, Array.ext hs fun i hi hi' => hc i (Nat.zero_le i) hi]
      else Found.none
    | .skolem i cs, .skolem j ds =>
      if hs : cs.size = ds.size then
        Found.and (Found.of (P := i = j) inferInstance (n - 1)) (childrenEqWithin cs ds hs 0) fun hi hc => by
          rw [hi, Array.ext hs fun i hi hi' => hc i (Nat.zero_le i) hi]
      else Found.none
    | a, b => Found.of (Node.decEq a b) (n - 1)

/-- `eqWithin`, for operators. -/
private partial def opEqWithin (o p : Op) (n : UInt32) : Found (o = p) :=
  match o, p with
  | .node k f, .node l g =>
    if hk : k = l then Found.and (eqWithin f g n) (Found.of (P := True) (isTrue trivial)) fun hf _ => by rw [hk, hf]
    else Found.none
  | o, p => Found.of (Op.decEq o p) n

/-- `eqWithin`, for the children from the `i`-th. -/
private partial def childrenEqWithin (cs ds : Array Node) (hs : cs.size = ds.size) (i : Nat) (n : UInt32) :
    Found (∀ j, i ≤ j → (hj : j < cs.size) → cs[j] = ds[j]) :=
  if hi : i < cs.size then
    Found.and (eqWithin cs[i] ds[i] n) (childrenEqWithin cs ds hs (i + 1)) fun h hc j hij hj => by
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · exact h
      · exact hc j hlt hj
  else Squash.mk ⟨n, fun _ j hij hj => absurd (Nat.lt_of_le_of_lt hij hj) hi⟩

end

/-- Equality of two terms with the same hash that are not the same in memory: by
`eqWithin`, or with a memo if the budget does not suffice. -/
@[noinline] private def decEqCopies (a b : Node) : Decidable (a = b) :=
  Squash.lift (eqWithin a b 256) fun ⟨n, h⟩ => if hn : n = 0 then (eqM a b).run' {} else isTrue (h hn)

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
