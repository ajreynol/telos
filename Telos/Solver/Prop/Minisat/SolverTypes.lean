/-!
# SAT solver basics

The types of MiniSat (`src/prop/minisat/core/SolverTypes.h`, `mtl/`), as cvc5
uses them: variables, literals, three-valued values, and MiniSat's own sort and
heap, whose orders the search follows.

The SAT layer (`Telos/Solver/Sat/`) knows nothing of telos's terms: it is the
part of the engine that a verified CDCL(T) solver will replace
(`docs/theory-engine-plan.md`, Stage 6).
-/

namespace Telos.Solver.Minisat

/-- A variable: its index. -/
abbrev Var := Nat

/-- A literal, as MiniSat encodes it: `2 * var + sign`, the sign `1` for the
negation. -/
structure Lit where
  ofNat ::
  x : Nat
  deriving BEq, Hashable, Inhabited, Repr, DecidableEq

namespace Lit

/-- `lit_Undef`. Below `2 ^ 32`, so that it compiles to a scalar: a larger
literal is parsed from a string (`lean_cstr_to_nat`) each time it is
evaluated. No literal reaches it (`2 * v + 1` for fewer than `2 ^ 31 - 1`
variables). -/
def undef : Lit := ⟨4294967295⟩

def mk (v : Var) (sign : Bool := false) : Lit := ⟨2 * v + (if sign then 1 else 0)⟩

@[inline] def var (p : Lit) : Var := p.x / 2

@[inline] def sign (p : Lit) : Bool := p.x % 2 == 1

/-- `~p`. -/
@[inline] def neg (p : Lit) : Lit := ⟨p.x ^^^ 1⟩

instance : LT Lit := ⟨fun a b => a.x < b.x⟩
instance (a b : Lit) : Decidable (a < b) := inferInstanceAs (Decidable (a.x < b.x))

end Lit

/-- `lbool`: true, false or undefined. -/
inductive LBool where
  | tt
  | ff
  | undef
  deriving BEq, Inhabited, Repr, DecidableEq

namespace LBool

def ofBool (b : Bool) : LBool := if b then .tt else .ff

/-- `v ^ sign`. -/
@[inline] def xor (v : LBool) (sign : Bool) : LBool :=
  match v, sign with
  | .tt, true => .ff
  | .ff, true => .tt
  | v, _ => v

end LBool

/-- `selectionSort`, as MiniSat's (`mtl/Sort.h`). -/
def selectionSort {α : Type} [Inhabited α] (lt : α → α → Bool) (a : Array α) (lo n : Nat) :
    Array α := Id.run do
  let mut a := a
  for i in [0:n - 1] do
    let mut best := i
    for j in [i + 1:n] do
      if lt a[lo + j]! a[lo + best]! then best := j
    let tmp := a[lo + i]!
    a := (a.set! (lo + i) a[lo + best]!).set! (lo + best) tmp
  return a

/-- MiniSat's `sort` (`mtl/Sort.h`): selection sort up to 15 elements, else a
quicksort on the middle element. The order of equal elements is MiniSat's. -/
partial def sortRange {α : Type} [Inhabited α] (lt : α → α → Bool) (a : Array α) (lo n : Nat) :
    Array α :=
  if n ≤ 15 then selectionSort lt a lo n
  else Id.run do
    let pivot := a[lo + n / 2]!
    let mut a := a
    let mut i : Int := -1
    let mut j : Int := n
    repeat
      i := i + 1
      while lt a[lo + i.toNat]! pivot do i := i + 1
      j := j - 1
      while lt pivot a[lo + j.toNat]! do j := j - 1
      if i ≥ j then break
      let tmp := a[lo + i.toNat]!
      a := (a.set! (lo + i.toNat) a[lo + j.toNat]!).set! (lo + j.toNat) tmp
    let a' := sortRange lt a lo i.toNat
    return sortRange lt a' (lo + i.toNat) (n - i.toNat)

def sort {α : Type} [Inhabited α] (lt : α → α → Bool) (a : Array α) : Array α :=
  sortRange lt a 0 a.size

/-- MiniSat's binary heap of variables (`mtl/Heap.h`), ordered by activity:
the most active first (`VarOrderLt`). -/
structure Heap where
  heap : Array Nat := #[]
  /-- The position of each variable in `heap`, `-1` if it is not there. -/
  indices : Array Int := #[]
  deriving Inhabited

namespace Heap

def left (i : Nat) : Nat := 2 * i + 1
def right (i : Nat) : Nat := 2 * (i + 1)
def parent (i : Nat) : Nat := (i - 1) / 2

def size (h : Heap) : Nat := h.heap.size
def empty (h : Heap) : Bool := h.heap.isEmpty

def inHeap (h : Heap) (n : Nat) : Bool := n < h.indices.size && h.indices[n]! ≥ 0

/-- The order: `x` before `y` if it is more active. -/
@[inline] def lt (act : FloatArray) (x y : Nat) : Bool := act[x]! > act[y]!

-- (the loops are tail calls with the arrays as arguments: a `while` loop
-- allocates its state at each iteration)

/-- `percolateUp`'s loop: `x` moves up from `i`. -/
partial def upLoop (act : FloatArray) (x : Nat) (heap : Array Nat) (indices : Array Int)
    (i : Nat) : Heap :=
  let p := parent i
  if i != 0 && lt act x heap[p]! then
    let hp := heap[p]!
    upLoop act x (heap.set! i hp) (indices.set! hp i) p
  else { heap := heap.set! i x, indices := indices.set! x i }

def percolateUp (act : FloatArray) (h : Heap) (i : Nat) : Heap :=
  let { heap, indices } := h
  upLoop act heap[i]! heap indices i

/-- `percolateDown`'s loop: `x` moves down from `i`. -/
partial def downLoop (act : FloatArray) (x : Nat) (heap : Array Nat) (indices : Array Int)
    (i : Nat) : Heap :=
  if left i < heap.size then
    let child := if right i < heap.size && lt act heap[right i]! heap[left i]! then right i
      else left i
    if !lt act heap[child]! x then { heap := heap.set! i x, indices := indices.set! x i }
    else
      let hc := heap[child]!
      downLoop act x (heap.set! i hc) (indices.set! hc i) child
  else { heap := heap.set! i x, indices := indices.set! x i }

def percolateDown (act : FloatArray) (h : Heap) (i : Nat) : Heap :=
  let { heap, indices } := h
  downLoop act heap[i]! heap indices i

def decrease (act : FloatArray) (h : Heap) (n : Nat) : Heap :=
  let i := h.indices[n]!.toNat
  percolateUp act h i

-- (`insert` and `removeMin` take the heap apart first: an array still in `h`
-- would be shared, and copied by its update)
def insert (act : FloatArray) (h : Heap) (n : Nat) : Heap :=
  let { heap, indices } := h
  let indices := if indices.size < n + 1 then
      indices ++ Array.replicate (n + 1 - indices.size) (-1) else indices
  let indices := indices.set! n heap.size
  let heap := heap.push n
  percolateUp act { heap, indices } (heap.size - 1)

def removeMin (act : FloatArray) (h : Heap) : Nat × Heap :=
  let { heap, indices } := h
  let x := heap[0]!
  let last := heap.back!
  let heap := heap.set! 0 last
  let indices := (indices.set! last 0).set! x (-1)
  let heap := heap.pop
  let h' : Heap := { heap, indices }
  (x, if heap.size > 1 then percolateDown act h' 0 else h')

def build (act : FloatArray) (h : Heap) (ns : Array Nat) : Heap := Id.run do
  let mut indices := h.indices
  for v in h.heap do indices := indices.set! v (-1)
  let mut heap : Array Nat := #[]
  for i in [0:ns.size] do
    indices := indices.set! ns[i]! i
    heap := heap.push ns[i]!
  let mut h : Heap := { heap, indices }
  let mut i : Int := heap.size / 2 - 1
  while i ≥ 0 do
    h := percolateDown act h i.toNat
    i := i - 1
  return h

end Heap

end Telos.Solver.Minisat
