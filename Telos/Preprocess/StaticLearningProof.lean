import Telos.Preprocess.ConjProof
import Telos.Rewriter.Theory.Arith

/-! CPC proofs for the conditional lemmas checked by `StaticLearn`.
These steps are built only during proof export. -/

namespace Telos.Preprocess

open Node Proof

/-- `(r X Y)` from the fact `f` of `(r X₀ Y₀)`, with `X₀ - Y₀ = X - Y`. -/
private def normRelE (f : Nat) (from_ to_ : Node) : EmitM Nat := do
  match from_.getChildren, to_.getChildren with
  | #[x₀, y₀], #[x, y] =>
    let real := Arith.isReal x
    let pn ← stepN .arith_poly_norm
      [.node (Arith.scaledEq real 1 1 (mkNode .SUB #[x₀, y₀]) (mkNode .SUB #[x, y]))] []
    let e ← stepN .arith_poly_norm_rel [.node (eqNode from_ to_)] [pn]
    stepE .eq_resolve [] [f, e]
  | _, _ => throw "normRel"

/-- A true relation between numerals, by `evaluate`. -/
private def numeralFactE (r : Node) : EmitM Nat := do
  let e ← stepN .evaluate [.node r] []
  stepE .true_elim [] [e]

/-- `(>= b m)` from the fact `f` of `(>= b k)`, `k ≥ m` (`geq`), or `(<= b m)`
from `(<= b k)`, `k ≤ m`: by `arith_sum_ub` with `(<= m k)` (or `(<= k m)`). -/
private def weakenE (geq : Bool) (f : Nat) (b k m : Node) : EmitM Nat := do
  if geq then
    -- `(<= k b)`, then `(<= m b)` by transitivity, then `(>= b m)`
    let e ← stepN .arith_elim_leq [.node k, .node b] []
    let e ← stepE .symm [] [e]
    let f' ← stepE .eq_resolve [] [f, e]
    let z ← numeralFactE (mkNode .LEQ #[m, k])
    let s ← stepE .arith_sum_ub [] [z, f']
    let le ← normRelE s (mkNode .LEQ #[mkNode .ADD #[m, k], mkNode .ADD #[k, b]]) (mkNode .LEQ #[m, b])
    let e ← stepN .arith_elim_leq [.node m, .node b] []
    stepE .eq_resolve [] [le, e]
  else
    let z ← numeralFactE (mkNode .LEQ #[k, m])
    let s ← stepE .arith_sum_ub [] [f, z]
    normRelE s (mkNode .LEQ #[mkNode .ADD #[b, k], mkNode .ADD #[k, m]]) (mkNode .LEQ #[b, m])

/-- Lift the comparison into both branches, prove each comparison from
a numeral or an assumed bound, then collapse the two true branches. -/
private def iteBoundE (a conc : Node) : EmitM Nat := do
  let .app (.kind rel) #[.app (.kind .ITE) #[c, x, y], m] := conc | throw "ite bound"
  let lower := rel == .GEQ
  let facts ← conjunctsE (← assumeE a) a
  let lift ← stepN (if lower then .arith_geq_ite_lift else .arith_leq_ite_lift)
    [.node c, .node x, .node y, .node m] []
  let bound (b : Node) : EmitM Nat := do
    if StaticLearn.fits lower b m then
      return ← stepN .evaluate [.node (mkNode rel #[b, m])] []
    let some (.app _ #[_, k], p) := facts.find? (fun f => StaticLearn.fact lower b m f.1)
      | throw "missing branch bound"
    let w ← if k == m then pure p else weakenE lower p b k m
    stepE .true_intro [] [w]
  let lifted := iteNode c (mkNode rel #[x, m]) (mkNode rel #[y, m])
  let branches ← congStep lifted (.kind .ITE) [← closeChain c #[], ← bound x, ← bound y]
  let done ← stepN .ite_eq_branch [.node c, .node mkTrue] []
  let eq ← stepE .trans [] [lift, branches, done]
  scopeE (← stepE .true_elim [] [eq])

/-- `(= a d)` from the facts `(= x₁ y₁)` and `(= x₂ y₂)`, by `symm` and
`trans`. -/
private def eqChainE (a d : Node) (e₁ e₂ : Node × Nat) : EmitM Nat := do
  if a == d then return ← closeChain a #[]
  let oriented (e : Node × Nat) : EmitM (List (Node × Node × Nat)) := do
    match e.1 with
    | .app (.kind .EQUAL) #[x, y] => return [(x, y, e.2), (y, x, ← stepE .symm [] [e.2])]
    | _ => throw "diamond"
  let o₁ ← oriented e₁
  let o₂ ← oriented e₂
  for (u, v, p) in o₁ ++ o₂ do
    for (u', v', p') in o₁ ++ o₂ do
      if p != p' && u == a && v == u' && v' == d then
        return ← stepE .trans [] [p, p']
  throw "diamond: no chain"

/-- The proof of a diamond lemma `(=> (or D₁ D₂) (= a d))`: each `Dᵢ`, a
conjunction of two equalities, gives `(= a d)` by transitivity, so
`(=> Dᵢ (= a d))` (`scope`); with the disjunction, resolution gives
`(= a d)`. -/
private def diamondLemmaE (L : Node) : EmitM Nat := do
  let .app (.kind .IMPLIES) #[n, g] := L | throw "diamond shape"
  let .app (.kind .OR) #[D₁, D₂] := n | throw "diamond shape"
  let .app (.kind .EQUAL) #[a, d] := g | throw "diamond shape"
  let pn ← assumeE n
  let impl (D : Node) : EmitM Nat := do
    let pd ← assumeE D
    let cs ← conjunctsE pd D
    let some e₁ := cs[0]? | throw "diamond"
    let some e₂ := cs[1]? | throw "diamond"
    scopeE (← eqChainE a d e₁ e₂)
  let i₁ ← impl D₁
  let i₂ ← impl D₂
  let c₁ ← stepE .implies_elim [] [i₁]
  let c₂ ← stepE .implies_elim [] [i₂]
  -- `(or D₁ D₂)`, `(or (not D₁) g)`: `(or D₂ g)`; with `(or (not D₂) g)`: `g`
  let r₁ ← stepN .resolution [.term (.Boolean true), .node D₁] [pn, c₁]
  let r₂ ← stepN .resolution [.term (.Boolean true), .node D₂] [r₁, c₂]
  let f ← stepE .factoring [] [r₂]
  scopeE f

/-- Export the rewrite from true to the learned implication. -/
def staticLearnE (l : Node) : EmitM Nat := do
  let .app (.kind .IMPLIES) #[a, b] := l | throw "static learning implication"
  let p ← if b.getKind == .EQUAL then diamondLemmaE l else iteBoundE a b
  stepE .symm [] [← stepE .true_intro [] [p]]

end Telos.Preprocess
