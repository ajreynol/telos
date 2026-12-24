import Telos.Rewriter.Strings.ArithEntail

/-! Certifying regular expression membership by inclusion. -/

namespace Telos.StringsRewriter

open Node

/-- `aci_norm`, unless the two nodes are equal. -/
def aci (a b : Node) : Option (Rw a) :=
  if a == b then some (Rw.id a) else byAci a b

def reAllStar : Node := mkNode .REGEXP_STAR #[mkNode .REGEXP_ALLCHAR #[]]
def digRange : Node := mkNode .REGEXP_RANGE #[
  .const (.string ['0'.toNat]), .const (.string ['9'.toNat])]

namespace Inclusion

open StringsInference

/-- Use an already certified rewrite at the corresponding child. -/
def known {a : Node} (r : Rw a) (b : Node) : Option (Rw b) :=
  if h : a = b then some (h ▸ r) else none

/-- From a certified implication and its antecedent, derive the consequent. -/
private def discharge (r : Rw mkTrue) {p : Node} (hp : Certified p mkTrue) : Option (Rw mkTrue) := do
  let #[_, q] := r.1.getChildren | none
  let r ← r.next? fun m => Rw.congrArg m 0 (known (a := p) ⟨mkTrue, hp⟩)
  r.next? (byTemplate .boolImplTrue2 [q])

/-- Defer the membership proof until the inclusion test succeeds. -/
private structure Component where
  x : Node
  regex : Node
  prove : Unit → Option (Certified (mem x regex) mkTrue)

private def component (x r : Node) (f : Unit → Option (Rw (mem x r))) : Component :=
  ⟨x, r, fun _ => do
    let p ← f ()
    if h : p.1 = mkTrue then some (h ▸ p.2) else none⟩

private def generalizeComponent (x : Node) : Component :=
  if let .const (.string w) := x then
    component (.const (.string w)) (mkNode .STRING_TO_REGEXP #[.const (.string w)])
      fun _ => byLiteralInRe w w
  else if let .app (.kind .STRING_ITOS) #[t] := x then
    let star := mkNode .REGEXP_STAR #[digRange]
    match PremiseProver.cert ArithEntail.premiseRw (nonneg t) mkTrue with
    | some p =>
      let g := mkNode .REGEXP_CONCAT #[digRange, star]
      component x g fun _ => byTemplatePrem .strInReFromIntNempDigRange [t] p (mem x g)
    | none => component x star fun _ => byTemplate .strInReFromIntDigRange [t] (mem x star)
  else component x reAllStar fun _ => byTemplate .reInSigmaStar [x] (mem x reAllStar)

/-- Concatenate two proven memberships with the binary `re_concat` lemma. -/
private def join (a b : Component) : Component :=
  let x := mkNode .STRING_CONCAT #[a.x, b.x]
  let g := mkNode .REGEXP_CONCAT #[a.regex, b.regex]
  component x g fun _ => do
    let p := mem a.x a.regex
    let q := mem b.x b.regex
    let u := mem x g
    if h : a.x.checkedType = some .string ∧ ok p q u then
      let r : Rw mkTrue := ⟨lemma p q u, .static (.reConcat a.x a.regex b.x b.regex) ⟨rfl, rfl, h.1, h.2⟩ (.refl _)⟩
      let r ← discharge r (← a.prove ())
      Rw.reverse u (← discharge r (← b.prove ()))
    else none

/-- Keep the binary proof shallow. Regroup to the original flat nodes once. -/
private def combine (cs : List Component) : Option Component := do
  match cs with
  | [] => none
  | [c] => some c
  | a :: b :: rest =>
    let k := (rest.length + 2) / 2
    let l ← combine ((a :: b :: rest).take k)
    let r ← combine ((a :: b :: rest).drop k)
    return join l r
termination_by cs.length
decreasing_by all_goals simp_all; omega

private def membership (cs : List Component) (x g : Node) : Option (Certified (mem x g) mkTrue) := do
  let c ← combine cs
  let p ← c.prove ()
  let r ← Rw.congrArg (mem x g) 0 fun t => aci t c.x
  let r ← r.next? fun m => Rw.congrArg m 1 fun t => aci t c.regex
  if h : r.1 = mem c.x c.regex then some (r.2.trans (h.symm ▸ p)) else none

/-- From membership in G derive that membership in the complement of R
implies membership in the empty language. Simplify the implication to n. -/
private def conclude (n x g r : Node) (p : Certified (mem x g) mkTrue)
    (incl : Rw (ReIncl.node true g r)) : Option (Rw n) := do
  let s := mkNode .REGEXP_COMPLEMENT #[r]
  let a := mem x g
  let b := mem x s
  let u := inter x g s
  if h : x.checkedType = some .string ∧ ok a b u then
    let pr : Rw mkTrue := ⟨lemma a b u, .static (.reInter x g s) ⟨rfl, rfl, h.1, h.2⟩ (.refl _)⟩
    let pr ← discharge pr p
    let pr ← pr.next? fun m => Rw.congrArg m 0 (byTemplate .reInComp [x, r])
    let pr ← pr.next? fun m => Rw.congrArg m 1 fun t => do
      let e ← Rw.congrArg t 1 (known incl)
      e.next? (byTemplate .reInEmpty [x])
    let pr ← pr.next? (byTemplate .boolImplFalse1 [notNode n])
    Rw.reverse n (← pr.next? (byTemplate .boolDoubleNotElim [n]))
  else none

end Inclusion

/-- cvc5's `rewriteViaMacroStrInReInclusion`. Generalize each component to
its literal language, digit strings (nonempty if nonnegative), or all strings.
Check inclusion before proving membership. The scoped string lemmas require
closed premises. -/
def inReInclusion (n : Node) : Option (Rw n) := do
  let #[x, r] := n.getChildren | none
  let comps := if x.getKind == .STRING_CONCAT then x.getChildren.toList else [x]
  if !comps.any (fun c => c.isConst || c.getKind == .STRING_ITOS) then none
  if n.vars.any (·.getKind == .BOUND_VARIABLE) then none
  let cs := comps.map Inclusion.generalizeComponent
  let g := match cs with
    | [c] => c.regex
    | _ => mkNode .REGEXP_CONCAT (cs.map (·.regex)).toArray
  let incl ← byReIncl true (ReIncl.node true g r)
  Inclusion.conclude n x g r (← Inclusion.membership cs x g) incl

end Telos.StringsRewriter
