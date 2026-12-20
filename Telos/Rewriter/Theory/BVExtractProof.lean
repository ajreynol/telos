import Telos.Rewriter.Theory.BVNorm
import Telos.Rewriter.Rules.Emit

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

open Proof

/-- Match a single step of a semantic proof on nodes. A rule may produce an
ill-typed intermediate result even if its arithmetic premises hold, e.g.
extracting through the first bit above the low word. Try the next match in
that case. Only emit the proof once the search reaches its target. -/
def matchRule (n : Node) (name : String) : Option (Node × EmitM Nat) := do
  let r ← findRule? name
  r.firstMatch n none fun mt => do
    let m ← r.rhsNode mt.1 <|> do
      -- Cancelling the only two operands leaves the XOR identity.
      guard (n.getChildren.size == 2)
      let zero := mkBv (← n.checkedWidth) 0
      match r.rule with
      | .bv_xor_simplify_1 => some zero
      | .bv_xor_simplify_2 | .bv_xor_simplify_3 => some (mkNode .BITVECTOR_NOT #[zero])
      | _ => none
    guard (n.sameCheckedType m)
    let lhs ← if r.lhs.hasBvLit then toSymbolic n (← r.lhs.instantiate mt.1 (sym := true))
      else some (Rw.id n)
    let rhs := if hasIntToBv m then foldIntToBv m else Rw.id m
    return (rhs.1, do
      let pre ← emitChain lhs.2
      let fact ← r.emit mt
      closeChain n ((pre.push fact) ++ (← emitChain rhs.2)))

/-- Search on nodes, retaining only how to emit the successful chain. -/
def reach (target : Node) : Nat → Node → Option (EmitM (Array Nat))
  | 0, _ => none
  | fuel + 1, cur => do
    if cur == target then return pure #[]
    if let some r := byAci cur target <|> byAbsorb cur target then return emitChain r.2
    let via (step : Option (Rw cur)) := do
      let r ← step
      let tail ← reach target fuel r.1
      return (do return (← emitChain r.2) ++ (← tail) : EmitM (Array Nat))
    if cur.vars.isEmpty && !cur.isConst then
      if let some p := via (byEvaluate cur) then return p
    if let some p := via (groupConsts cur) then return p
    (bitwiseRules cur.getKind).findSome? fun name => do
      let (m, fact) ← matchRule cur name
      let tail ← reach target fuel m
      return (do return #[← fact] ++ (← tail) : EmitM (Array Nat))

end Telos.BvNorm

namespace Telos.BvExtractProof

open Proof

/-- Peel the low word. For a slice crossing the boundary, continue in
the high child and lift its proof through the binary concatenation. -/
private def byRules (n : Node) : Nat → EmitM (Node × Nat)
  | 0 | 1 => throw "bvExtractConcat: no proof"
  | j + 1 => do
    -- Rule 1 lands inside the last operand. Stop even when that
    -- operand is itself a concatenation.
    if let some (m, fact) := BvNorm.matchRule n "bv-extract-concat-1" then
      return (m, ← fact)
    let some (m, emitStep) := ["bv-extract-concat-2", "bv-extract-concat-3"].findSome?
        (BvNorm.matchRule n) | throw "bvExtractConcat: no match"
    let p ← emitStep
    if j < 2 then return (m, p)
    let .app (.kind .BITVECTOR_CONCAT) #[hi, lo] := m | do
      let (k, q) ← byRules m j
      return (k, ← closeChain n #[p, q])
    let (k, q) ← byRules hi j
    let refl ← push ⟨.refl, [.node lo], [], .step⟩
    let lifted ← congStep m (.kind .BITVECTOR_CONCAT) [q, refl]
    return (.mkNode .BITVECTOR_CONCAT #[k, lo], ← closeChain n #[p, lifted])

def emit (cs : Array Node) (n k : Node) : EmitM Nat := do
  let (m, p) ← byRules n cs.size
  if m == k then return p
  let some r := byAci m k | throw "bvExtractConcat: the proof has another result"
  closeChain n (#[p] ++ (← emitChain r.2))

def emitMerge (cs : Array Node) (n k : Node) : EmitM Nat := do
  let mut cur := n
  let mut facts := #[]
  for _ in [:cs.size] do
    if cur == k then break
    let some (m, fact) := BvNorm.matchRule cur "bv-concat-extract-merge" | throw "bvConcatMerge: no match"
    facts := facts.push (← fact)
    cur := m
  if cur != k then throw "bvConcatMerge: the proof has another result"
  closeChain n facts

def emitWhole (n k : Node) : EmitM Nat := do
  let some r := rewriteByNodes "bv-extract-whole" n | throw "bvExtractWhole: no proof"
  if r.1 != k then throw "bvExtractWhole: the proof has another result"
  closeChain n (← emitChain r.2)

/-- Reconstruct list arguments and arithmetic premises only for proof output.
For rules matching a literal, also expand the literal on the input and undo
the expansion of the zero suffix on the output. -/
private def emitMatched (name : String) (n k : Node) : EmitM Nat := do
  let some rule := findRule? name | throw s!"unknown rule {name}"
  let some (l, mt, r) := rule.firstMatch n none (fun mt => do
    let l ← toSymbolic n (← rule.lhs.instantiate mt.1 (sym := true))
    let r ← toSymbolic k (← rule.rhsNode mt.1)
    return (l, mt, r))
    | throw s!"{name}: no match for the certified equation"
  let lhs ← emitChain l.2
  let fact ← rule.emit mt
  let rhs ← emitChain r.2
  if rhs.isEmpty then closeChain n (lhs.push fact)
  else
    let back ← push ⟨.symm, [], [← closeChain k rhs], .step⟩
    closeChain n ((lhs.push fact).push back)

/-- A proof of `(= n k)` for two exclusive ors of the same sum. A term and its
negation cancel to a constant in `k`, as in cvc5's `XorSimplify`, but to a
negation by CPC's rules: `n` is `(bvnot x)`, which `(bvxor 1…1 x)` is too, by
`bv-xor-ones`; the proof goes on from there, with a pair less. -/
partial def emitXor (n k : Node) : EmitM Nat := do
  if let some r := BvNorm.reach k (n.getChildren.size + 2) n then
    return ← closeChain n (← r)
  let some (neg, fact) := ["bv-xor-simplify-2", "bv-xor-simplify-3"].findSome? (BvNorm.matchRule n)
    | throw "bvXorNorm: no proof"
  let .app (.kind .BITVECTOR_NOT) #[x] := neg | throw "bvXorNorm: not a negation"
  let some w := BvNorm.width? n | throw "bvXorNorm: not a bit-vector"
  let xs := if x.getKind == .BITVECTOR_XOR then x.getChildren else #[x]
  let m := Node.mkNode .BITVECTOR_XOR (#[BvNorm.mkBv w (-1)] ++ xs)
  let p₁ ← fact
  let p₂ ← push ⟨.symm, [], [← emitMatched "bv-xor-ones" m neg], .step⟩
  push ⟨.trans, [], [p₁, p₂, ← emitXor m k], .step⟩

def emitBits (n k : Node) : EmitM Nat := do
  let some r := BvNorm.reach k (n.getChildren.size + 2) n | throw "bvBitNorm: no proof"
  closeChain n (← r)

/-- The CPC rule of a `WordRule`. Match the folding performed by `RuleSpec.applyNodes`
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
  | .slicing .. => push ⟨.bv_bitwise_slicing, [.node (Node.eqNode n k)], [], .step⟩
  | .extractNot .. => emitWordResult n k (rewriteByNodes "bv-extract-not" n)
  | .extractExtract .. => emitWordResult n k (rewriteByNodes "bv-extract-extract" n)
  | .subEliminate .. => emitWordResult n k (rewriteByNodes "bv-sub-eliminate" n)
  | .zeroExtend .. => emitWordResult n k (rewriteByNodes "bv-zero-extend-eliminate" n)
  | .shlConst .. => emitWordResult n k (rewriteByNodes "bv-shl-by-const-1" n)
  | .lshrConst .. => emitWordResult n k (rewriteByNodes "bv-lshr-by-const-1" n)
  | .ashrConst .. => emitWordResult n k (rewriteByNodes "bv-ashr-by-const-1" n)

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
