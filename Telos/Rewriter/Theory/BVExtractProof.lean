import Telos.Rewriter.Theory.BVNorm
import Telos.Core.Proof.Emit

/-!
# The CPC proofs of the rewriter's semantic bit-vector steps

`SemProc.bvExtractConcat` is one step (`Telos/Core/Theory/Bv/ExtractConcat.lean`).
Its CPC proof, made only when a proof is asked for, has a step by
`bv-extract-concat-1`, `-2` or `-3` for each child from the last, and an
`aci_norm` step that flattens the nested concatenations of `-2`. That of
`SemProc.bvConcatMerge` has one by `bv-concat-extract-merge` for each pair.
That of `SemProc.bvXorNorm` is found by the search cvc5's
`MacroRewriteElaborator` does (`BvNorm.reach`).
-/

namespace Telos.BvExtractProof

open Proof

/-- The rewrite of an extract of a concatenation of `j` children, by CPC's rules. -/
def byRules (n : Node) : Nat → Option (Rw n)
  | 0 | 1 => none
  | j + 1 => do
    let r ← ["bv-extract-concat-1", "bv-extract-concat-2", "bv-extract-concat-3"].findSome? (byRule · n)
    return match r.1.getKind with
      | .BITVECTOR_CONCAT => r.next fun m => Rw.congrArg m 0 fun c => byRules c j
      | _ => r.next fun m => byRules m j

def emit (cs : Array Node) (n k : Node) : EmitM Nat := do
  let some r := byRules n cs.size | throw "bvExtractConcat: no proof"
  let some r := (if r.1 == k then some r else r.next? (checkBy .aci_norm · k))
    | throw "bvExtractConcat: the proof has another result"
  closeChain n (← emitChain r.2)

/-- The merges of the extracts of a concatenation of `j` children. -/
def mergesByRules (n : Node) : Nat → Rw n
  | 0 => .id n
  | j + 1 => match byRule "bv-concat-extract-merge" n with
    | some r => r.trans (mergesByRules r.1 j)
    | none => .id n

def emitMerge (cs : Array Node) (n k : Node) : EmitM Nat := do
  let r := mergesByRules n cs.size
  if r.1 != k then throw "bvConcatMerge: the proof has another result"
  closeChain n (← emitChain r.2)

def emitWhole (n k : Node) : EmitM Nat := do
  let some r := byRule "bv-extract-whole" n | throw "bvExtractWhole: no proof"
  if r.1 != k then throw "bvExtractWhole: the proof has another result"
  closeChain n (← emitChain r.2)

/-- A proof of `(= n k)` for two exclusive ors of the same sum. A term and its
negation cancel to a constant in `k`, as in cvc5's `XorSimplify`, but to a
negation by CPC's rules: `n` is `(bvnot x)`, which `(bvxor 1…1 x)` is too, by
`bv-xor-ones`; the proof goes on from there, with a pair less. -/
partial def emitXor (n k : Node) : EmitM Nat := do
  if let some r := BvNorm.reach k (n.getChildren.size + 2) n then
    if r.1 == k then return ← closeChain n (← emitChain r.2)
  let some r := ["bv-xor-simplify-2", "bv-xor-simplify-3"].findSome? (byRule · n)
    | throw "bvXorNorm: no proof"
  let .app (.kind .BITVECTOR_NOT) #[x] := r.1 | throw "bvXorNorm: not a negation"
  let some w := BvNorm.width? n | throw "bvXorNorm: not a bit-vector"
  let xs := if x.getKind == .BITVECTOR_XOR then x.getChildren else #[x]
  let m := Node.mkNode .BITVECTOR_XOR (#[BvNorm.mkBv w (-1)] ++ xs)
  let some s := byRule "bv-xor-ones" m | throw "bvXorNorm: no ones"
  if s.1 != r.1 then throw "bvXorNorm: another negation"
  let p₁ ← closeChain n (← emitChain r.2)
  let p₂ ← push ⟨.symm, [], [← closeChain m (← emitChain s.2)], .step⟩
  push ⟨.trans, [], [p₁, p₂, ← emitXor m k], .step⟩

end Telos.BvExtractProof

namespace Telos

/-- The proofs of the rewriter's steps that have no CPC commands. -/
def rewriterExt : Proof.Ext where
  semantic p n k := match p with
    | .bvExtractConcat _ _ cs => BvExtractProof.emit cs n k
    | .bvConcatMerge cs => BvExtractProof.emitMerge cs n k
    | .bvExtractWhole => BvExtractProof.emitWhole n k
    | .bvXorNorm => BvExtractProof.emitXor n k
    | _ => throw "a semantically justified step has no CPC proof"
  tri := Proof.Ext.none.tri

end Telos
