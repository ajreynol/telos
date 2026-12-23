/-!
# The table of applications of the equality engine

`Lookup` finds an application of the engine from the classes of its parts
(cvc5's `d_applicationLookup`, `src/theory/uf/equality_engine.h`). A congruence
looks up every use of the smaller class, so it is a hash table with open
addressing in one array of numbers, which reads no other object.

Entries are removed only on backtracking, the newest first. This keeps linear
probing simple: no older entry was placed by passing over a newer one, so the
slot of the newest can just be cleared.
-/

namespace Telos.Solver.Uf.EE

/-- The kind of an application node (`FunctionApplicationType`). -/
inductive AppType where
  | equality
  | uninterpreted
  | interpreted
  /-- A proper prefix `f(t₁, …, tᵢ)` of an application of `f` to more arguments.
  It is not the application itself: an n-ary `f` may have the term `f(t₁, …, tᵢ)`
  too, which may be equal to a term `g(s₁, …, sⱼ)`, and then the congruence of
  `f(t₁, …, tᵢ, t)` and `g(s₁, …, sⱼ, t)` would be unsound (cvc5 #13437). -/
  | prefixUninterpreted
  /-- The same, of an interpreted application. -/
  | prefixInterpreted
  deriving DecidableEq, Inhabited, Repr

structure Lookup where
  /-- The slot `i` is the key at `2i`, or `0` if it is empty, and the value at
  `2i + 1`. The number of slots is a power of two. -/
  slots : Array Nat := #[]
  /-- The slots filled, in order (`d_applicationLookups`). -/
  log : Array Nat := #[]
  deriving Inhabited

namespace Lookup

/-- The key of the application of the class `a` to the class `b`: a nonzero
number, different for each while there are less than `2 ^ 29` nodes. -/
@[inline] def key (t : AppType) (a b : Nat) : Nat :=
  let c : UInt64 := match t with
    | .equality => 1
    | .uninterpreted => 2
    | .interpreted => 3
    | .prefixUninterpreted => 4
    | .prefixInterpreted => 5
  ((a.toUInt64 <<< 32) ||| (b.toUInt64 <<< 3) ||| c).toNat

/-- The first slot to try for the key `k`, of `n`. -/
@[inline] def start (k n : Nat) : Nat :=
  (((k.toUInt64 * 0x9E3779B1) >>> 32) &&& (n.toUInt64 - 1)).toNat

/-- The slot of the key `k`, or the empty one where it belongs, from the slot
`i` on, of `n`. Some slot is empty. -/
partial def probe (slots : Array Nat) (k n i : Nat) : Nat :=
  let x := slots[2 * i]!
  if x == k || x == 0 then i
  else
    let i := i + 1
    probe slots k n (if i == n then 0 else i)

/-- The value of `k` plus one, or `0` if it is not there. -/
def find (l : Lookup) (k : Nat) : Nat :=
  if l.slots.isEmpty then 0 else
  let n := l.slots.size / 2
  let i := probe l.slots k n (start k n)
  if l.slots[2 * i]! == 0 then 0 else l.slots[2 * i + 1]! + 1

/-- Add `k`, which is not there, to a table with room for it. -/
def place (l : Lookup) (k v : Nat) : Lookup :=
  let n := l.slots.size / 2
  let i := probe l.slots k n (start k n)
  { slots := (l.slots.set! (2 * i) k).set! (2 * i + 1) v, log := l.log.push i }

/-- Add `k`, which is not there. A table more than half full is doubled, and
its entries placed again in their order. -/
def insert (l : Lookup) (k v : Nat) : Lookup :=
  if 4 * (l.log.size + 1) ≤ l.slots.size then place l k v else
  let l' : Lookup := { slots := Array.replicate (max 128 (2 * l.slots.size)) 0 }
  place (l.log.foldl (fun l' i => place l' l.slots[2 * i]! l.slots[2 * i + 1]!) l') k v

/-- Remove the entries after the first `n`. -/
def shrink (l : Lookup) (n : Nat) : Lookup :=
  { slots := (l.log.size - n).fold (init := l.slots) fun i _ slots =>
      slots.set! (2 * l.log[l.log.size - 1 - i]!) 0
    log := l.log.shrink n }

end Lookup

end Telos.Solver.Uf.EE
