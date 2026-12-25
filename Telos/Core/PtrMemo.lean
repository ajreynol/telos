import Std.Data.HashMap

/-!
# Caches by address, proven independent of the addresses

Terms share their subterms in memory, and a plain recursion visits a shared
subterm once per path to it. The functions here remember the result of each
subterm by its address, which is found without comparing or hashing terms.

An address is not a function of the term: two equal terms can have two
addresses. Lean's `withPtrAddr` (`Init/Util.lean`) gives an address only to a
function that is proven to have one result whatever the address is. Here:

- a cache of `f` keeps, with each result `b` for `a`, the proof of `b = f a`, so
  the result for a given term is unique (`Subsingleton`);
- what a cache has is hidden (`Squash`): nothing can be computed from it but such
  results, so a function cannot tell two caches apart.

The state of a computation that uses a cache must then be a `Subsingleton` too:
it has only such caches. A wrong address could cost time, not change a result.

`ifSamePtr` has no cache: it only asks whether two objects are one in memory, for
a result that is unique in the same sense.
-/

namespace Telos

/-- A unique result about `a` and `b`: `same ()` if they are one object in memory,
and else `other ()`. -/
@[inline] def ifSamePtr {α γ : Type} [Subsingleton γ] (a b : α) (same other : Unit → γ) : γ :=
  withPtrAddr a (fun ka => withPtrAddr b (fun kb => if ka == kb then same () else other ())
    fun _ _ => Subsingleton.elim _ _) fun _ _ => Subsingleton.elim _ _

/-- A cache of `f`, by the address of its arguments, which it keeps alive. -/
structure PtrMemo {α β : Type} (f : α → β) where
  private table : Squash (Std.HashMap USize ((a : α) × { b : β // b = f a })) := Squash.mk {}

namespace PtrMemo

variable {α β σ : Type} {f : α → β}

instance : Subsingleton (PtrMemo f) :=
  ⟨fun ⟨s⟩ ⟨t⟩ => congrArg PtrMemo.mk (Subsingleton.elim s t)⟩

instance (a : α) : Subsingleton { b : β // b = f a } :=
  ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩

/-- A step of a computation whose state and result are unique is unique. -/
theorem state_eq {γ : Type} [Subsingleton σ] [Subsingleton γ] (x y : StateM σ γ) : x = y :=
  funext fun s => show (x s : γ × σ) = y s from
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[inline] private def insertAt (m : PtrMemo f) (key : USize) (a : α) (r : { b : β // b = f a }) : PtrMemo f :=
  ⟨Squash.lift m.table fun m => Squash.mk (m.insert key ⟨a, r⟩)⟩

/-- `m` knowing the result of `a`. -/
def insert (m : PtrMemo f) (a : α) (r : { b : β // b = f a }) : PtrMemo f :=
  withPtrAddr a (fun key => insertAt m key a r) fun _ _ => Subsingleton.elim _ _

/-- The result of `f a`: the one remembered in the state's cache `table`, or else
`compute ()`, which is then remembered. `same u` decides `u = a`, at once for
objects that are the same in memory (`withPtrEqDecEq`). -/
@[inline] def memo [Subsingleton σ] (table : σ → PtrMemo f) (update : σ → (PtrMemo f → PtrMemo f) → σ)
    (a : α) (same : (u : α) → Decidable (u = a))
    (compute : Unit → StateM σ { b : β // b = f a }) : StateM σ { b : β // b = f a } :=
  withPtrAddr a (fun key s =>
    let hit : Squash (Option { b : β // b = f a }) := Squash.lift (table s).table fun m =>
      Squash.mk <| match m.get? key with
        | some ⟨u, r⟩ => match same u with
          | isTrue h => some (h ▸ r)
          | isFalse _ => none
        | none => none
    Squash.lift (β := { b : β // b = f a } × σ) hit fun
      | some r => (r, s)
      | none =>
        let (r, s) := compute () s
        (r, update s fun m => insertAt m key a r))
    fun _ _ => state_eq _ _

end PtrMemo

/-- The pairs known to be in the relation `P`, by their addresses; the cache
keeps them alive. -/
structure PtrPairs {α : Type} (P : α → α → Prop) where
  private table : Squash (Std.HashMap (USize × USize) ((a : α) × { b : α // P a b })) := Squash.mk {}

namespace PtrPairs

variable {α γ σ : Type} {P : α → α → Prop}

instance : Subsingleton (PtrPairs P) :=
  ⟨fun ⟨s⟩ ⟨t⟩ => congrArg PtrPairs.mk (Subsingleton.elim s t)⟩

@[inline] private def insertAt (m : PtrPairs P) (key : USize × USize) (a b : α) (h : P a b) : PtrPairs P :=
  ⟨Squash.lift m.table fun m => Squash.mk (m.insert key ⟨a, b, h⟩)⟩

/-- A unique result about the pair `a`, `b`: `same ()` if they are one object in
memory, `known h` if the state's cache has the pair, and else `compute ()`, after
which the pair is remembered if the result shows `P a b` (`holds`). -/
@[inline] def memo [Subsingleton σ] [Subsingleton γ]
    (table : σ → PtrPairs P) (update : σ → (PtrPairs P → PtrPairs P) → σ) (a b : α)
    (eqA : (u : α) → Decidable (u = a)) (eqB : (v : α) → Decidable (v = b))
    (same : Unit → γ) (known : P a b → γ) (compute : Unit → StateM σ γ)
    (holds : γ → Option (PLift (P a b))) : StateM σ γ :=
  withPtrAddr a (fun ka => withPtrAddr b (fun kb s =>
    if ka == kb then (same (), s) else
    let hit : Squash (Option (PLift (P a b))) := Squash.lift (table s).table fun m =>
      Squash.mk <| match m.get? (ka, kb) with
        | some ⟨u, v, h⟩ => match eqA u with
          | isTrue ha => match eqB v with
            | isTrue hb => some ⟨ha ▸ hb ▸ h⟩
            | isFalse _ => none
          | isFalse _ => none
        | none => none
    Squash.lift (β := γ × σ) hit fun
      | some h => (known h.down, s)
      | none =>
        let (r, s) := compute () s
        match holds r with
        | some h => (r, update s fun m => insertAt m (ka, kb) a b h.down)
        | none => (r, s))
    fun _ _ => PtrMemo.state_eq _ _) fun _ _ => PtrMemo.state_eq _ _

end PtrPairs

end Telos
