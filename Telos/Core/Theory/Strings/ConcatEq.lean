import Telos.Core.Node.EoNe
import Telos.Core.Theory.Quantifiers.FreeVars

/-!
# `concat_eq` on nodes

CPC's `concat_eq` with the premise `(= s t)`: the sides as `str.++` lists (a
side that is no list is the list of itself), their common prefix (suffix, for
`rev`) stripped, and the rest of each side as a term again: the equality of
those rests. A step that states it on nodes (`StaticProc.concatEq`) proves the
lemma `(=> (= s t) C)` without running Logos.

CPC compares the elements as terms (`__eo_eq`), and the nodes are compared as
nodes. Two equal nodes have the same term; the first two that differ must not
(`Node.eoNe`), or CPC would strip them too. A side is a list when it is an
application of `str.++` (of two elements or more) or the nil of its type
(`nilOf`); any other side must be known to be none (`Node.eoView`). The proof
that the step is a CPC step is in
`verification/TelosProofs/Core/Theory/Strings/ConcatEq.lean`.
-/

open Smtm

namespace Telos.ConcatEq

open Node

/-- The nil of `str.++` for lists of type `T`: the empty string, or the empty
sequence of the element type. -/
def nilOf : SmtType → Option Node
  | .Seq .Char => some (.const (.string []))
  | .Seq E => (TypeNode.ofSmt E).map fun U => .const (.emptySeq U)
  | _ => none

/-- The elements of `s`, of type `T`, as a `str.++` list with the nil `N`:
none for the nil, the children of an application of `str.++` (each of type
`T`), and `s` itself for a term that is no list. `none` when `s` may be a list
otherwise. -/
def elems (T : SmtType) (N s : Node) : Option (List Node) :=
  if s = N then some [] else
  match s with
  | .app (.kind .STRING_CONCAT) cs =>
    if 2 ≤ cs.size ∧ cs.all (fun c => decide (c.smtTypeF = T)) then some cs.toList else none
  | _ =>
    match s.eoView with
    | some (k, _) =>
      if k = .kind .STRING_CONCAT ∨ k = .str [] ∨ k = .emptySeq then none else some [s]
    | none => none

/-- `xs` and `ys` without their common prefix; `none` if their first elements
that differ might have the same CPC term. -/
def strip : List Node → List Node → Option (List Node × List Node)
  | x :: xs, y :: ys =>
    if x = y then strip xs ys
    else if Node.eoNe x y then some (x :: xs, y :: ys) else none
  | xs, ys => some (xs, ys)

/-- The term of a list with the nil `N`: the nil, the one element, or the
application of `str.++`. -/
def mkList (N : Node) : List Node → Node
  | [] => N
  | [x] => x
  | xs => Node.mkNode .STRING_CONCAT xs.toArray

/-- `l` reversed when `rev`. -/
def revIf (rev : Bool) (l : List Node) : List Node := if rev then l.reverse else l

/-- **The conclusion of `concat_eq`** with the premise `(= s t)`, stripping
from the end when `rev`. -/
def conc? (rev : Bool) (s t : Node) : Option Node := do
  let T := s.smtTypeF
  let N ← nilOf T
  if N.smtTypeF ≠ T ∨ t.smtTypeF ≠ T then none
  let xs ← elems T N s
  let ys ← elems T N t
  let (xs', ys') ← strip (revIf rev xs) (revIf rev ys)
  return Node.eqNode (mkList N (revIf rev xs')) (mkList N (revIf rev ys'))

/-- The premise of `concat_eq` for `s` and `t`. -/
def hyp (s t : Node) : Node := Node.eqNode s t

/-- What the step asks besides its conclusion: the premise and the
conclusion are well typed, and the premise is closed. -/
def ok (s t C : Node) : Bool :=
  decide ((hyp s t).smtTypeF = .Bool) && decide (C.smtTypeF = .Bool) && QuantFreeVars.closed (hyp s t)

/-- The lemma `(=> (= s t) C)`. -/
def lemma (s t C : Node) : Node := Node.mkNode .IMPLIES #[hyp s t, C]

/-! ## `concat_unify` -/

/-- The first element of the side `s` as a `str.++` list (the last, for `rev`). -/
def head? (rev : Bool) (s : Node) : Option Node := do
  let T := s.smtTypeF
  let N ← nilOf T
  if N.smtTypeF ≠ T then none
  let xs ← elems T N s
  (revIf rev xs).head?

/-- The second premise of `concat_unify`: `(= (str.len s₁) (str.len t₁))`. -/
def lenEq (s₁ t₁ : Node) : Node :=
  Node.eqNode (Node.mkNode .STRING_LENGTH #[s₁]) (Node.mkNode .STRING_LENGTH #[t₁])

/-- **`concat_unify`** (from the end when `rev`) with the premises `(= s t)` and
`(= (str.len s₁) (str.len t₁))` concludes `(= s₁ t₁)`: `s₁` and `t₁` must be the
first elements of `s` and `t`; the premises and the conclusion well typed, and
the premises closed. -/
def unifyOk (rev : Bool) (s t s₁ t₁ : Node) : Bool :=
  decide (head? rev s = some s₁) && decide (head? rev t = some t₁) &&
    decide ((hyp s t).smtTypeF = .Bool) && decide ((lenEq s₁ t₁).smtTypeF = .Bool) &&
    decide ((Node.eqNode s₁ t₁).smtTypeF = .Bool) &&
    QuantFreeVars.closed (hyp s t) && QuantFreeVars.closed (lenEq s₁ t₁)

/-- The lemma `(=> (= s t) (=> (= (str.len s₁) (str.len t₁)) (= s₁ t₁)))`. -/
def unifyLemma (s t s₁ t₁ : Node) : Node :=
  Node.mkNode .IMPLIES #[hyp s t, Node.mkNode .IMPLIES #[lenEq s₁ t₁, Node.eqNode s₁ t₁]]

end Telos.ConcatEq
