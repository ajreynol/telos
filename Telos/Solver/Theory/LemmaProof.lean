import Telos.Solver.Theory.Uf.EqProofCpc

/-!
# Proofs of theory lemmas: what the theories share

The certificates of the theories' lemmas (each theory's `LemmaProof.lean`) are
`EqProof`s of `(lem, true)` from no assumptions. What they have in common:
- an implication `(=> h F)` is proven under the assumption `h` (`implies`):
  the proof under the assumption is an `EqProof` from it, and `EqProof.implies`
  closes it, checked on nodes (its CPC proof, closed by `scope`, is only
  printed);
- a case split `(or x (not x))` is a static step (`split`), with `aci_norm`
  for the reverse order in `byNormalForm`;
- two formulas are related by their rewrites, or by their normal forms, with
  arithmetic equalities normalized (`sameForm`, `byNormalForm`), or as an
  integer equality and its copy between reals (`sameCast`);
- the lemma the SAT solver gets is rewritten (cvc5's `TheoryPreprocessor`), and
  oriented as cvc5's node ids would: `forFormula` relates the two by `rw`, when
  they have the same rewrite. The clauses of the formula are then justified by
  `SatProof.Just.lemma`.

cvc5 proves its lemmas as each theory's inference manager sends them, with
proofs on; these certificates are telos's own, by the same CPC rules.
-/

open Eo

namespace Telos.Solver.LemmaProof

/-- A CPC proof of one step of rule `r` with argument `F`, from no premises
(rules such as the datatypes rules take their conclusion as their argument). -/
def ruleStep (r : CRule) (F : Node) : CCmd := .step r (.cons F.toEo .nil) .nil

/-- A CPC proof of one step of rule `r` with the term argument `x`. -/
def argStep (r : CRule) (x : Node) : CCmd := .step r (.cons x.toEo .nil) .nil

/-- An implication `(=> h F)` proven by `q` under `h`: `EqProof.implies`, when
`q` proves what `F` gives as an assumption from `h`. -/
def implies (h F : Node) (q : EqProof) : Option EqProof :=
  if EqProof.check #[h] q != some (EqProof.assumptionEq F) then none else
  some (.implies h F q)

/-! ## Relating formulas -/

/-- `t` with its arithmetic equalities in normal form
(`Arith.normalizeEquality`: the rewriter only orients them), below Boolean
connectives, and a proof of `(t, t')` if it differs. -/
partial def normEqualities (t : Node) : Node × Option EqProof :=
  match t with
  | .app (.kind .EQUAL) #[_, _] =>
    match Arith.normalizeEquality t with
    | some r => (r.1, some (EqProof.ofRw r))
    | none => below t
  | .app (.kind .NOT) _ | .app (.kind .AND) _ | .app (.kind .OR) _ | .app (.kind .IMPLIES) _
  | .app (.kind .ITE) _ => below t
  | _ => (t, none)
where
  below (t : Node) : Node × Option EqProof :=
    match t with
    | .app op cs =>
      let rs := cs.map normEqualities
      if rs.all (·.2.isNone) then (t, none)
      else (.app op (rs.map (·.1)), some (.congAt t (rs.map (·.2))))
    | t => (t, none)

/-- `t` rewritten, with its arithmetic equalities in normal form, and a proof of
`(t, t')`. -/
def normalForm (t : Node) : Node × EqProof :=
  let r := Telos.rewrite t
  match normEqualities r with
  | (_, none) => (r, .rw t)
  | (r', some p) => (Telos.rewrite r', .trans (.rw t) (.trans p (.rw r')))

/-- A proof of `(a, b)`, for formulas with the same rewrite or normal form. -/
def sameForm (a b : Node) : Option EqProof :=
  if Telos.rewrite a == Telos.rewrite b then some (.trans (.rw a) (.symm (.rw b))) else
  let (a', pa) := normalForm a
  let (b', pb) := normalForm b
  if a' == b' then some (.trans pa (.symm pb)) else none

/-- A proof of `(a, b)`, for an equality of integers `a` and its copy between
reals `b` (or conversely): by `arith_poly_norm_rel`. -/
def sameCast (a b : Node) : Option EqProof := do
  let .app (.kind .EQUAL) #[a₁, a₂] := a | none
  let .app (.kind .EQUAL) #[b₁, b₂] := b | none
  let x := Arith.toReal (Node.mkNode .SUB #[a₁, a₂])
  let y := Arith.toReal (Node.mkNode .SUB #[b₁, b₂])
  let r ← Arith.polyNormRel a 1 1 x y b
  if r.1 != b then none
  some (EqProof.ofRw r)

/-- The case split of a Boolean formula, checked on nodes. -/
def split (x : Node) : Option EqProof :=
  let lem := Node.orNode x (Node.notNode x)
  if h : x.smtTypeF = .Bool then
    some (.symm (.ofStatic (.split x) Node.mkTrue lem ⟨rfl, rfl, h⟩))
  else none

/-- A proof of `(t, true)`, for `t` with normal form `true` or a disjunction of
two complementary literals. -/
def byNormalForm (t : Node) : Option EqProof :=
  let (t', p) := normalForm t
  if t' == Node.mkTrue then some p else
  match t' with
  | .app (.kind .OR) #[l, r] =>
    if r == Node.notNode l then (split l).map (.trans p ·)
    else if l == Node.notNode r then
      let ordered := Node.orNode r l
      if h : Aci.Ok t' ordered then
        (split r).map fun q => .trans p (.trans (.ofStatic .aci t' ordered h) q)
      else none
    else none
  | _ => none

/-- A proof of `(F, true)` for the formula `F` given to the SAT solver for the
lemma `lem`, from `p : (lem, true)`: `F` is `lem` rewritten (and oriented), so
the two have the same rewrite. -/
def forFormula (lem F : Node) (p : EqProof) (checked : Bool := false) : Option EqProof :=
  -- (`p`, when its producer has checked it; the certificate is checked again)
  if checked && F == lem then some p else
  let q := if F == lem then p else .trans (.rw F) (.trans (.symm (.rw lem)) p)
  if EqProof.check #[] q == some (F, Node.mkTrue) then some q else none

end Telos.Solver.LemmaProof
