import Telos.Rewriter.Theory.Common
import Telos.Core.Proof.Emit

/-!
# The CPC proofs of the steps on extracts and concatenations

`SemProc.bvExtractConcat` is one step (`Telos/Core/Theory/Bv/ExtractConcat.lean`).
Its CPC proof, made only when a proof is asked for, has a step by
`bv-extract-concat-1`, `-2` or `-3` for each child from the last, and an
`aci_norm` step that flattens the nested concatenations of `-2`. That of
`SemProc.bvConcatMerge` has one by `bv-concat-extract-merge` for each pair.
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

end Telos.BvExtractProof

namespace Telos

/-- The proofs of the rewriter's steps that have no CPC commands. -/
def rewriterExt : Proof.Ext where
  semantic p n k := match p with
    | .bvExtractConcat _ _ cs => BvExtractProof.emit cs n k
    | .bvConcatMerge cs => BvExtractProof.emitMerge cs n k
    | .bvExtractWhole => BvExtractProof.emitWhole n k
    | _ => throw "a semantically justified step has no CPC proof"
  tri := Proof.Ext.none.tri

end Telos
