import Telos.Rewriter.Theory.BVNorm
import Telos.Rewriter.Rules.Replay

/-!
# The CPC proofs of the rewriter's semantic bit-vector steps

`SemProc.bvExtractConcat` is one step (`Telos/Core/Theory/Bv/ExtractConcat.lean`).
Its CPC proof, made only when a proof is asked for, has a step by
`bv-extract-concat-1`, `-2` or `-3` for each child from the last, and an
`aci_norm` step that flattens the nested concatenations of `-2`. That of
`SemProc.bvConcatMerge` has one by `bv-concat-extract-merge` for each pair.
Those of `SemProc.bvXorNorm` and `SemProc.bvBitNorm` are found by the search
cvc5's `MacroRewriteElaborator` does (`BvNorm.reach`). That of `SemProc.bvWord` is the
CPC rule of the same name.
-/

namespace Telos.BvNorm

open Node

/-- The constants of a bitwise application grouped into one child, by
`aci_norm`, and evaluated (as cvc5's `ensureProofForSimplify` does). -/
def groupConsts (m : Node) : Option (Rw m) := do
  let k := m.getKind
  let cs := m.getChildren.toList
  let consts := cs.filter (·.isConst)
  let others := cs.filter (!·.isConst)
  if consts.length < 2 || others.isEmpty then none
  let grouped := mkNode k ((mkNode k consts.toArray) :: others).toArray
  let r ← byAci m grouped
  r.next? fun g => Rw.congrArg g 0 byEvaluate

/-- The RARE rules that simplify a bitwise application. -/
def bitwiseRules : Kind → List String
  | .BITVECTOR_AND => ["bv-and-simplify-1", "bv-and-simplify-2"]
  | .BITVECTOR_OR => ["bv-or-simplify-1", "bv-or-simplify-2"]
  | .BITVECTOR_XOR => ["bv-xor-simplify-1", "bv-xor-simplify-2", "bv-xor-simplify-3",
      "bv-xor-duplicate", "bv-xor-ones"]
  | _ => []

/-- A certificate that `cur` rewrites to `target`: `aci_norm` or `absorb`
directly, or after evaluating a variable-free `cur`, grouping the constants or
applying a simplification rule. -/
partial def reach (target : Node) : Nat → (cur : Node) → Option (Rw cur)
  | 0, _ => none
  | fuel + 1, cur =>
    if cur == target then some (Rw.id cur) else
    firstOf [fun _ => byAci cur target, fun _ => byAbsorb cur target,
      fun _ => if cur.vars.isEmpty && !cur.isConst then (byEvaluate cur).bind (·.next? (reach target fuel))
        else none,
      fun _ => (groupConsts cur).bind (·.next? (reach target fuel)),
      fun _ => (firstOf ((bitwiseRules cur.getKind).map fun r _ => rewriteBy r cur)).bind
        (·.next? (reach target fuel))]

end Telos.BvNorm

namespace Telos.BvExtractProof

open Proof

/-- The rewrite of an extract of a concatenation of `j` children, by CPC's rules. -/
def byRules (n : Node) : Nat → Option (Rw n)
  | 0 | 1 => none
  | j + 1 => do
    let r ← ["bv-extract-concat-1", "bv-extract-concat-2", "bv-extract-concat-3"].findSome? (rewriteBy · n)
    return match r.1.getKind with
      | .BITVECTOR_CONCAT => r.next fun m => Rw.congrArg m 0 fun c => byRules c j
      | _ => r.next fun m => byRules m j

def emit (cs : Array Node) (n k : Node) : EmitM Nat := do
  let some r := byRules n cs.size | throw "bvExtractConcat: no proof"
  let some r := (if r.1 == k then some r else r.next? (byAci · k))
    | throw "bvExtractConcat: the proof has another result"
  closeChain n (← emitChain r.2)

/-- The merges of the extracts of a concatenation of `j` children. -/
def mergesByRules (n : Node) : Nat → Rw n
  | 0 => .id n
  | j + 1 => match rewriteBy "bv-concat-extract-merge" n with
    | some r => r.trans (mergesByRules r.1 j)
    | none => .id n

def emitMerge (cs : Array Node) (n k : Node) : EmitM Nat := do
  let r := mergesByRules n cs.size
  if r.1 != k then throw "bvConcatMerge: the proof has another result"
  closeChain n (← emitChain r.2)

def emitWhole (n k : Node) : EmitM Nat := do
  let some r := rewriteBy "bv-extract-whole" n | throw "bvExtractWhole: no proof"
  if r.1 != k then throw "bvExtractWhole: the proof has another result"
  closeChain n (← emitChain r.2)

/-- Reconstruct list arguments and arithmetic premises only for proof output.
For rules matching a literal, also expand the literal on the input and undo
the expansion of the zero suffix on the output. -/
private def emitMatched (name : String) (n k : Node) : EmitM Nat := do
  let some rule := findRule? name | throw s!"unknown rule {name}"
  let some (l, cmds, r) := rule.firstMatch n none (fun mt => do
    let l ← toSymbolic n (← rule.lhs.instantiate mt.1 (sym := true))
    let r ← toSymbolic k (← rule.rhsNode mt.1)
    return (l, (← rule.cmds mt).1, r))
    | throw s!"{name}: no match for the certified equation"
  let lhs ← emitChain l.2
  let fact ← emitCmds cmds
  let rhs ← emitChain r.2
  if rhs.isEmpty then closeChain n (lhs.push fact)
  else
    let back ← push ⟨.symm, [], [← closeChain k rhs], .step⟩
    closeChain n ((lhs.push fact).push back)

/-- The bitwise proof search can itself use XOR with all ones. -/
private def bitwiseExt : Ext := { Ext.none with
  semantic := fun p n k => match p with
    | .bvWord (.xorOnes ..) => emitMatched "bv-xor-ones" n k
    | _ => Ext.none.semantic p n k }

/-- A proof of `(= n k)` for two exclusive ors of the same sum. A term and its
negation cancel to a constant in `k`, as in cvc5's `XorSimplify`, but to a
negation by CPC's rules: `n` is `(bvnot x)`, which `(bvxor 1…1 x)` is too, by
`bv-xor-ones`; the proof goes on from there, with a pair less. -/
partial def emitXor (n k : Node) : EmitM Nat := do
  if let some r := BvNorm.reach k (n.getChildren.size + 2) n then
    if r.1 == k then return ← closeChain n (← emitChainWith bitwiseExt r.2)
  let some r := ["bv-xor-simplify-2", "bv-xor-simplify-3"].findSome? (rewriteBy · n)
    | throw "bvXorNorm: no proof"
  let .app (.kind .BITVECTOR_NOT) #[x] := r.1 | throw "bvXorNorm: not a negation"
  let some w := BvNorm.width? n | throw "bvXorNorm: not a bit-vector"
  let xs := if x.getKind == .BITVECTOR_XOR then x.getChildren else #[x]
  let m := Node.mkNode .BITVECTOR_XOR (#[BvNorm.mkBv w (-1)] ++ xs)
  let p₁ ← closeChain n (← emitChain r.2)
  let p₂ ← push ⟨.symm, [], [← emitMatched "bv-xor-ones" m r.1], .step⟩
  push ⟨.trans, [], [p₁, p₂, ← emitXor m k], .step⟩

def emitBits (n k : Node) : EmitM Nat := do
  let some r := BvNorm.reach k (n.getChildren.size + 2) n | throw "bvBitNorm: no proof"
  closeChain n (← emitChainWith bitwiseExt r.2)

/-- The CPC rule of a `WordRule`. Match the folding performed by `RuleSpec.apply`
on the result. A symbolic result can still have constant `int_to_bv` subterms. -/
private def emitWordResult (n k : Node) (r : Option (Rw n)) : EmitM Nat := do
  let some r := r | throw "bvWord: no proof"
  let p ← closeChain n (← emitChain r.2)
  if r.1 == k then return p
  let s := foldIntToBv k
  if s.1 != r.1 then throw "bvWord: the proof has another result"
  let q ← push ⟨.symm, [], [← closeChain k (← emitChain s.2)], .step⟩
  push ⟨.trans, [], [p, q], .step⟩

private def pullUpName (op : BitOp) (split : PullUp) : String :=
  let name := match op with
    | .and => "bv-and-concat-pullup"
    | .or => "bv-or-concat-pullup"
    | .xor => "bv-xor-concat-pullup"
  match split with
  | .last => name
  | .first => name ++ "2"
  | .three => name ++ "3"

def emitWord (w : WordRule) (n k : Node) : EmitM Nat :=
  match w with
  | .pullUp op split .. => emitMatched (pullUpName op split) n k
  | .xorOnes .. => emitMatched "bv-xor-ones" n k
  | .mulPow2 neg .. => emitMatched (if neg then "bv-mult-pow2-2" else "bv-mult-pow2-1") n k
  | .repeatEliminate .. => push ⟨.bv_repeat_elim, [.node (Node.eqNode n k)], [], .step⟩
  | .negated op x y =>
    let rule : Eo.CRule := match op with
      | .and => .bv_nand_eliminate
      | .or => .bv_nor_eliminate
      | .xor => .bv_xnor_eliminate
    push ⟨rule, [.node x, .node y], [], .step⟩
  | .slicing .. => emitWordResult n k (checkBy .bv_bitwise_slicing n k)
  | .extractNot .. => emitWordResult n k (rewriteBy "bv-extract-not" n)
  | .extractExtract .. => emitWordResult n k (rewriteBy "bv-extract-extract" n)
  | .subEliminate .. => emitWordResult n k (rewriteBy "bv-sub-eliminate" n)
  | .zeroExtend .. => emitWordResult n k (rewriteBy "bv-zero-extend-eliminate" n)
  | .shlConst .. => emitWordResult n k (rewriteBy "bv-shl-by-const-1" n)
  | .lshrConst .. => emitWordResult n k (rewriteBy "bv-lshr-by-const-1" n)
  | .ashrConst .. => emitWordResult n k (rewriteBy "bv-ashr-by-const-1" n)

end Telos.BvExtractProof

namespace Telos

/-- The proofs of the rewriter's steps that have no CPC commands. -/
def rewriterExt : Proof.Ext where
  semantic p n k := match p with
    | .bvExtractConcat _ _ cs => BvExtractProof.emit cs n k
    | .bvConcatMerge cs => BvExtractProof.emitMerge cs n k
    | .bvExtractWhole => BvExtractProof.emitWhole n k
    | .bvXorNorm => BvExtractProof.emitXor n k
    | .bvBitNorm _ => BvExtractProof.emitBits n k
    | .bvWord w => BvExtractProof.emitWord w n k
    | _ => throw "a semantically justified step has no CPC proof"
  tri := Proof.Ext.none.tri

end Telos
