import Telos.Core.Theory.Bv.ExtractConcat

/-!
# Merging the extracts of a concatenation

cvc5's `ConcatExtractMerge`: adjacent extracts of one term, of adjacent bits, in
a concatenation are one extract. CPC merges one pair at a time
(`bv-concat-extract-merge`), each a step over the whole term. And cvc5's
`ExtractWhole`: an extract of all the bits of a term is the term.

The side conditions look only at the children and their widths; their soundness
is in `verification/TelosProofs/Core/Theory/Bv/ConcatMerge.lean`.
-/

namespace Telos.ConcatMerge

open ExtractConcat

/-- `(hi, lo, x)` for the node `((_ extract hi lo) x)`. -/
def asExtract? (c : Node) : Option (Nat × Nat × Node) :=
  match c with
  | .app (.indexed .BITVECTOR_EXTRACT is) cs =>
    match is[0]?, is[1]?, cs[0]? with
    | some hi, some lo, some x =>
      if c = extractNode hi.toNat lo.toNat x then some (hi.toNat, lo.toNat, x) else none
    | _, _, _ => none
  | _ => none

/-- The extract that `(concat c d)` is, if they are extracts of adjacent bits of
one term. -/
def mergeTwo (c d : Node) : Option Node :=
  match asExtract? c, asExtract? d with
  | some (hi, mid, x), some (mid', lo, y) =>
    let e := extractNode hi lo x
    if mid = mid' + 1 ∧ lo ≤ mid' ∧ mid ≤ hi ∧ x = y ∧ (width? x).isSome ∧ (width? e).isSome
    then some e else none
  | _, _ => none

/-- `c` before the merged terms `ds`. -/
def mergeCons (c : Node) (ds : List Node) : List Node :=
  match ds with
  | [] => [c]
  | d :: ds => match mergeTwo c d with
    | some e => e :: ds
    | none => c :: d :: ds

def merge (cs : List Node) : List Node := cs.foldr mergeCons []

/-- The merged concatenation of `cs`, if there is something to merge. -/
def rhs? (cs : Array Node) : Option Node :=
  if 2 ≤ cs.size ∧ ∀ c ∈ cs.toList, (width? c).isSome then
    let ds := merge cs.toList
    if ds.length < cs.size then join ds else none
  else none

def Ok (cs : Array Node) (n m : Node) : Prop :=
  n = .app (.kind .BITVECTOR_CONCAT) cs ∧ rhs? cs = some m ∧ n.sameCheckedType m = true

instance (cs : Array Node) (n m : Node) : Decidable (Ok cs n m) := by unfold Ok; infer_instance

def WholeOk (n m : Node) : Prop :=
  ∃ w, width? m = some (w + 1) ∧ n = extractNode w 0 m ∧ n.sameCheckedType m = true

instance (n m : Node) : Decidable (WholeOk n m) :=
  match h : width? m with
  | some (w + 1) => decidable_of_iff (n = extractNode w 0 m ∧ n.sameCheckedType m = true)
      ⟨fun h' => ⟨w, h, h'⟩, fun ⟨w', h₁, h₂⟩ => by
        rw [h] at h₁; obtain rfl : w = w' := by simpa using h₁
        exact h₂⟩
  | some 0 | none => isFalse fun ⟨_, h₁, _⟩ => by rw [h] at h₁; simp at h₁

end Telos.ConcatMerge
