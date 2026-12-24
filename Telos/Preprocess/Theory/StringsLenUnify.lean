import Telos.Core.Node.CheckedType
import Telos.Rewriter.Rewrite
import Telos.Rewriter.Theory.Strings

/-!
# Length-based unification of string equalities

cvc5's `rewriteViaStrEqLenUnifyPrefix` (`STR_EQ_CONJ_LEN_ENTAIL`), a case of
`rewriteStrEqualityExt`: for `(= x (str.++ y₁ … yₙ))` where the lengths entail
`(str.len x) ≤ Σᵢ∈K (str.len yᵢ)` for a subset `K` of the components
(`StringsEntail::inferEqsFromContains`, by `ArithEntail::inferZerosInSumGeq`),
the other components are empty:
`(and (= x (str.++ yᵢ…)ᵢ∈K) (= yⱼ "")ⱼ∉K)`.

cvc5 elaborates it with two trusted subgoals (`MACRO_STR_EQ_LEN_UNIFY_PREFIX`).
Telos uses `Certified.lenUnify` with certified inequalities and rewrites.
Only the proof exporter constructs the two implications and applies
`bool-dual-impl-eq`:
- under the equality, for each `yⱼ` that is empty: the length entailment of the
  components but `yⱼ`, `(>= Σᵢ≠ⱼ (str.len yᵢ) (str.len x))`, proven by
  `ArithEntail.proveGeq`, with `(str.len x)` replaced by the length of the
  concatenation (congruence), rewrites to `(not (>= (str.len yⱼ) 1))`, which
  is the negation of the rewrite of `(> (str.len yⱼ) 0)`; with
  `string_length_pos`, `yⱼ` is empty. Then the concatenation, with the empty
  components replaced, rewrites to that of the others;
- under the conjunction, the same replacement gives the equality back.

Also `rewriteViaStrEqLenUnify`'s split (`SPLIT_EQ*`, `strEqLenUnify`): a semantic
step (`SemProc.strSplit`, `Telos/Core/Theory/Strings/StrSplit.lean`), proven an equivalence
once, so no checker runs; `strSplitE` prints its CPC proof, as cvc5 elaborates
`MACRO_STR_EQ_LEN_UNIFY`.
-/

namespace Telos.Preprocess

open Node StringsRewriter Proof

def lenNode (t : Node) : Node := mkNode .STRING_LENGTH #[t]

/-- The sum of the terms: `0`, the term, or their `+`. -/
def lenSum : List Node → Node
  | [] => .const (.integer 0)
  | [a] => a
  | ts => mkNode .ADD ts.toArray

/-- `ArithEntail::inferZerosInSumGeq` on the lengths of the components `cs`
(by position): the positions kept, and those whose lengths can be zero while
`Σ ≥ (str.len x)` still holds; `none` if it does not hold at all. -/
def inferZeros (x : Node) (cs : List Node) : Option (List Nat × List Nat) := do
  let lx := lenNode x
  let sumOf (ps : List Nat) : Node := lenSum (ps.map fun p => lenNode cs[p]!)
  let all := List.range cs.length
  if !ArithEntail.check2 (sumOf all) lx then none
  let mut keep := all
  let mut zeros : List Nat := []
  let mut i := 0
  while i < keep.length do
    let p := keep[i]!
    let rest := keep.eraseIdx i
    if ArithEntail.check2 (sumOf rest) lx then
      zeros := zeros ++ [p]
      keep := rest
    else i := i + 1
  return (keep, zeros)

/-- Prove the bound on `x`, and isolate the marked component by rewriting
the same bound on `y` and its negated positivity test to the same formula. -/
private def isolate (x y : Node) (z : Node × Node) :
    Option (Certified (LenUnify.bound z.2 x) mkTrue ×
      Certified (LenUnify.bound z.2 y) (notNode (LenUnify.positive z.1))) := do
  let g ← ArithEntail.proveGeq (LenUnify.bound z.2 x)
  if hg : g.1 = mkTrue then
    let r := rewriteCert (LenUnify.bound z.2 y)
    let p := notNode (LenUnify.positive z.1)
    let s ← Rw.congrArg p 0 fun t => some (rewriteCert t)
    if he : s.1 = r.1 then
      if ht : p.checkedType.isSome then
        return (hg ▸ g.2, r.2.trans (.symm ht (he ▸ s.2) (.refl p)))
    none
  else none

/-- `STR_EQ_CONJ_LEN_ENTAIL` with the concatenation on side `1-i`.
The heuristic selects positions. A certificate is required for each one. -/
def strEqLenUnifyPrefixAt (n : Node) (i : Nat) : Option (Rw n) := do
  let #[a, b] := n.getChildren | none
  let (x, y) := if i == 0 then (a, b) else (b, a)
  if y.getKind != .STRING_CONCAT then none
  let cs := y.getChildren.toList
  let (keep, zeros) ← if x == LenUnify.empty then some ([], List.range cs.length) else inferZeros x cs
  if zeros.isEmpty then none
  let kept := StringsEntail.mkConcat (keep.map fun p => cs[p]!)
  let parts := cs.mapIdx fun j t =>
    (t, if zeros.contains j then
      some (lenSum ((cs.eraseIdx j).map lenNode)) else none)
  let c : LenUnify := ⟨x, parts, kept, i != 0⟩
  if hn : n = c.lhs then
    if hc : c.check = true then
      let y := c.y
      let rs ← c.zeros.mapM fun z => do
        let proofs ← isolate x y z
        return (⟨z, proofs⟩ : (z : Node × Node) × (Certified (LenUnify.bound z.2 x) mkTrue ×
          Certified (LenUnify.bound z.2 y) (notNode (LenUnify.positive z.1))))
      let k := rewriteCert c.masked
      if hk : k.1 = c.kept then
        if hz : rs.map (·.1) = c.zeros then
          have size : rs.size = c.zeros.size := by simpa using congrArg Array.size hz
          have same (j : Nat) (hj : j < c.zeros.size) :
              (rs[j]'(size ▸ hj)).1 = c.zeros[j] := by
            have he := congrArg (·[j]?) hz
            simpa [Array.getElem?_eq_getElem (size ▸ hj : j < rs.size),
              Array.getElem?_eq_getElem hj] using he
          let cert := Certified.lenUnify c hc
            (fun j hj => (same j hj) ▸ (rs[j]'(size ▸ hj)).2.1)
            (fun j hj => (same j hj) ▸ (rs[j]'(size ▸ hj)).2.2)
            (hk ▸ k.2) (.refl c.rhs)
          return ⟨c.rhs, hn.symm ▸ cert⟩
    none
  else none

/-- `rewriteViaStrEqLenUnifyPrefix`: the concatenation on the right, then on
the left. -/
def strEqLenUnifyPrefix (n : Node) : Option (Rw n) :=
  (strEqLenUnifyPrefixAt n 0).orElse fun _ => strEqLenUnifyPrefixAt n 1

/-- The split of `rewriteViaStrEqLenUnify`: the components of the two sides and
the first prefixes, by the number of components, `(i, j)` whose lengths are
entailed equal, in cvc5's order of search. The components are the given ones
(`SPLIT_EQ`), unless a prefix ends inside of a constant when it is stripped by
the length of the other: that constant is then in two pieces
(`SPLIT_EQ_STRIP_R`, `SPLIT_EQ_STRIP_L`). -/
def lenUnifySplit (v₀ v₁ : List Node) : Option (List Node × List Node × Nat × Nat) := Id.run do
  let mut startRhs := 0
  for i in [0:v₀.length + 1] do
    let pfx₀ := v₀.take i
    let len₀ := lenNode (StringsEntail.mkConcat pfx₀)
    for j in [startRhs:v₁.length + 1] do
      if (i == 0 && j == 0) || (i == v₀.length && j == v₁.length) then continue
      let pfx₁ := v₁.take j
      let len₁ := lenNode (StringsEntail.mkConcat pfx₁)
      if ArithEntail.checkEq len₀ len₁ then return some (v₀, v₁, i, j)
      else if ArithEntail.check2 len₁ len₀ true then
        if let some (pre, rest, c) := stripSymbolicLength pfx₁ true len₀ then
          if c == ArithEntail.zero then return some (v₀, pre ++ rest ++ v₁.drop j, i, pre.length)
        break
      else if ArithEntail.check2 len₀ len₁ true then
        if let some (pre, rest, c) := stripSymbolicLength pfx₀ true len₁ then
          if c == ArithEntail.zero then return some (pre ++ rest ++ v₀.drop i, v₁, pre.length, j)
        startRhs := j + 1
  return none

/-- `rewriteViaStrEqLenUnify` (`SPLIT_EQ*`): `(= (str.++ x₁ … xₙ) (str.++ y₁ … yₘ))`
is `(and (= P₀ P₁) (= S₀ S₁))` for the prefixes `P₀ = x₁ … xᵢ`, `P₁ = y₁ … yⱼ`
of lengths entailed equal and the suffixes `S₀`, `S₁`: a semantic step
(`SemProc.strSplit`, `Telos/Core/Theory/Strings/StrSplit.lean`), whose side condition asks
for the lengths' equality for a reason read off the components
(`StrSplit.lenEq`); a split that cvc5 finds by more arithmetic is not taken.
Before it, a constant that the split cuts is put in two pieces (`regroup`).
(Only the splits with non-empty prefixes and suffixes.) -/
def strEqLenUnify (n : Node) : Option (Rw n) := do
  let #[a, b] := n.getChildren | none
  if a.getKind != .STRING_CONCAT || b.getKind != .STRING_CONCAT then none
  let v₀ := a.getChildren.toList
  let v₁ := b.getChildren.toList
  let (w₀, w₁, i, j) ← lenUnifySplit v₀ v₁
  let r ← Rw.congrArg n 0 fun c => regroup c (StringsEntail.mkConcat w₀)
  let r ← r.next? fun k => Rw.congrArg k 1 fun c => regroup c (StringsEntail.mkConcat w₁)
  let m := StrSplit.target w₀ w₁ i j
  r.next? fun k =>
    if h : SemProc.check (.strSplit i j) k m = true then
      some ⟨m, .semantic (.strSplit i j) (SemProc.check_ok h) (.refl m)⟩
    else none

/-- The CPC proof of `(= n m)` for a `SemProc.strSplit` step, as cvc5
elaborates `MACRO_STR_EQ_LEN_UNIFY`: each side regrouped as `(str.++ P S)`
(`aci_norm`); then, under the regrouped equality, `concat_unify` with the
length equality (`ArithEntail.proveEq`) gives `(= P₀ P₁)`, and `concat_eq` the
suffixes; under the conjunction, congruence gives it back;
`bool-dual-impl-eq`. -/
def strSplitE (i j : Nat) (n m : Node) : EmitM Nat := do
  let #[a, b] := n.getChildren | throw "strSplit: not an equality"
  let v₀ := a.getChildren.toList
  let v₁ := b.getChildren.toList
  let p₀ := StrSplit.cat (v₀.take i)
  let s₀ := StrSplit.cat (v₀.drop i)
  let p₁ := StrSplit.cat (v₁.take j)
  let s₁ := StrSplit.cat (v₁.drop j)
  let g₀ := mkNode .STRING_CONCAT #[p₀, s₀]
  let g₁ := mkNode .STRING_CONCAT #[p₁, s₁]
  let ceq := eqNode g₀ g₁
  if m != mkNode .AND #[eqNode p₀ p₁, eqNode s₀ s₁] then throw "strSplit: another conjunction"
  -- the regrouping, `(= n ceq)`
  let ra ← if a == g₀ then push ⟨.refl, [.node a], [], .step⟩
    else push ⟨.aci_norm, [.node (eqNode a g₀)], [], .step⟩
  let rb ← if b == g₁ then push ⟨.refl, [.node b], [], .step⟩
    else push ⟨.aci_norm, [.node (eqNode b g₁)], [], .step⟩
  let rg ← congStep n (.kind .EQUAL) [ra, rb]
  let leq := eqNode (lenNode p₀) (lenNode p₁)
  -- forward: under `ceq`, the conjunction
  let h ← push ⟨.refl, [.node ceq], [], .assume⟩
  let some lr := ArithEntail.proveEq leq | throw "a length equality without a proof"
  if lr.1 != mkTrue then throw "a length equality that is not true"
  let lt ← closeChain leq (← emitChain lr.2)
  let lf ← push ⟨.true_elim, [], [lt], .step⟩
  let u ← push ⟨.concat_unify, [.node mkFalse], [h, lf], .step⟩
  let us ← push ⟨.symm, [], [u], .step⟩
  let rs ← push ⟨.refl, [.node s₀], [], .step⟩
  let e ← congStep (mkNode .STRING_CONCAT #[p₁, s₀]) (.kind .STRING_CONCAT) [us, rs]
  let e₂ ← push ⟨.trans, [], [e, h], .step⟩
  let sfx ← push ⟨.concat_eq, [.node mkFalse], [e₂], .step⟩
  let conj ← push ⟨.and_intro, [], [u, sfx], .step⟩
  let impl₁ ← push ⟨.scope, [], [conj], .pop⟩
  -- backward: under the conjunction, `ceq`
  let h₂ ← push ⟨.refl, [.node m], [], .assume⟩
  let e₀ ← push ⟨.and_elim, [.node (.const (.integer 0))], [h₂], .step⟩
  let e₁ ← push ⟨.and_elim, [.node (.const (.integer 1))], [h₂], .step⟩
  let c ← congStep g₀ (.kind .STRING_CONCAT) [e₀, e₁]
  let impl₂ ← push ⟨.scope, [], [c], .pop⟩
  let both ← push ⟨.and_intro, [], [impl₁, impl₂], .step⟩
  let d := mkNode .AND #[mkNode .IMPLIES #[ceq, m], mkNode .IMPLIES #[m, ceq]]
  let some dr := byRule "bool-dual-impl-eq" d | throw "no bool-dual-impl-eq"
  let de ← closeChain d (← emitChain dr.2)
  let cm ← push ⟨.eq_resolve, [], [both, de], .step⟩
  push ⟨.trans, [], [rg, cm], .step⟩

end Telos.Preprocess
