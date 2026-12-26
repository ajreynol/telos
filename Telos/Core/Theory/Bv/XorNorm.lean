import Telos.Core.Theory.Bv.ExtractConcat

/-!
# Exclusive or

cvc5's `XorSimplify`, `XorZero` and `XorOnes`: the constants of a `bvxor`
combined, pairs of equal terms removed, and negations of terms taken as a
constant. CPC takes a step for each (`aci_norm`, `evaluate`,
`bv-xor-simplify-*`, `bv-xor-ones`), over the whole term.

Two terms are equal if they are the same sum: a constant and the terms that
occur an odd number of times. The side condition compares the sums of the two
sides, which looks only at their children; its soundness is in
`verification/TelosProofs/Core/Theory/Bv/XorNorm.lean`.
-/

namespace Telos.XorNorm

open ExtractConcat (width?)

/-- A constant, and terms, all added by `bvxor`. -/
abbrev Sum (w : Nat) := BitVec w × List Node

/-- Add a term to a sum: twice is not at all. -/
def toggle (x : Node) (xs : List Node) : List Node := if x ∈ xs then xs.erase x else x :: xs

def notNode (x : Node) : Node := .app (.kind .BITVECTOR_NOT) #[x]

/-- `x` for the node `(bvnot x)`. -/
def negated? (n : Node) : Option Node :=
  match n with
  | .app (.kind .BITVECTOR_NOT) cs => cs[0]?.filter fun x => n = notNode x
  | _ => none

/-- A child of a `bvxor` as a sum. -/
def leaf (w : Nat) (c : Node) : Option (Sum w) :=
  if width? c = some w then
    match c with
    | .const (.bitVector _ v) => some (BitVec.ofInt w v, [])
    | c => match negated? c with
      | some x => if width? x = some w then some (BitVec.allOnes w, [x]) else none
      | none => some (0#w, [c])
  else none

def sum (w : Nat) : List Node → Option (Sum w)
  | [] => some (0#w, [])
  | c :: cs => match leaf w c, sum w cs with
    | some (k, xs), some (l, ys) => some (k ^^^ l, xs.foldr toggle ys)
    | _, _ => none

/-- A `bvxor`, or another term, as a sum. -/
def ofXor (w : Nat) (n : Node) : Option (Sum w) :=
  match n with
  | .app (.kind .BITVECTOR_XOR) cs => if 2 ≤ cs.size then sum w cs.toList else none
  | n => leaf w n

/-- A term, which may be the negation of a `bvxor`, as a sum. -/
def ofNode (w : Nat) (n : Node) : Option (Sum w) :=
  match negated? n with
  | some x => (ofXor w x).map fun (k, xs) => (~~~k, xs)
  | none => ofXor w n

/-- `m` may also be a child of `n` that is left alone, as in
`(bvxor #b0 (bvxor a b))`: then it is one term, also if it is a `bvxor`. -/
def check (n m : Node) : Bool :=
  match width? n with
  | none => false
  | some w => width? m = some w &&
    match ofNode w n with
    | some (k, xs) => [ofNode w m, leaf w m].any fun s => match s with
      | some (l, ys) => k = l && (xs.foldr toggle ys).isEmpty
      | none => false
    | none => false

def Ok (n m : Node) : Prop := check n m = true

instance (n m : Node) : Decidable (Ok n m) := by unfold Ok; infer_instance

end Telos.XorNorm
