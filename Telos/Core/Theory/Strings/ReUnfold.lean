import Telos.Core.Theory.Strings.ReSigma
import Telos.Core.Theory.Quantifiers.FreeVars

/-!
# Unfolding regular expression membership

The strings solver and its certificates share the conclusions of CPC's
`re_unfold_pos`, `re_unfold_neg` and `re_unfold_neg_concat_fixed`. The rule
and its arguments are only translated to CPC when printing the proof.
-/

namespace Telos.ReUnfold

open Node ReSigma

def empty : Node := .const (.string [])
def indexVar : Node := .boundVar "@var.str_index" .integer

/-- The component at position `i` of the whole concatenation `r`. -/
def component (s r : Node) (i : Nat) : Node :=
  .skolem .RE_UNFOLD_POS_COMPONENT #[s, r, .const (.integer i)]

/-- A literal component contributes its string directly. A nullary
constructor application translates to its operator alone. -/
def literal? : Node → Option Node
  | .app (.kind .STRING_TO_REGEXP) ⟨[x]⟩ => some x
  | .app (.node .APPLY_CONSTRUCTOR f) ⟨[]⟩ => literal? f
  | _ => none
termination_by n => sizeOf n
decreasing_by simp; omega

/-- The strings to concatenate and the memberships of the new skolems. The
index advances even for a literal component. -/
def parts (s r : Node) (i : Nat) (rs : List Node) : List Node × List Node :=
  (rs.zipIdx i).foldr (fun (a, j) (xs, ms) =>
    match literal? a with
    | some x => (x :: xs, ms)
    | none =>
      let k := component s r j
      (k :: xs, membership k a :: ms)) ([], [])

def posCat (s : Node) (rs : List Node) : Option Node :=
  let (xs, ms) := parts s (mkNode .REGEXP_CONCAT rs.toArray) 0 rs
  match xs with
  | x :: y :: ys =>
    if x.smtTypeF = .Seq .Char then
      let eq := eqNode s (mkNode .STRING_CONCAT (x :: y :: ys).toArray)
      some (if ms.isEmpty then eq else mkNode .AND (eq :: ms).toArray)
    else none
  | _ => none

/-- For a star the two end components must be nonempty. -/
def expansion (a : Node) : List Node :=
  let d := mkNode .REGEXP_DIFF #[a, mkNode .STRING_TO_REGEXP #[empty]]
  [d, star a, d]

def pos? (s : Node) : Node → Option Node
  | .app (.kind .REGEXP_CONCAT) ⟨a :: b :: rs⟩ => posCat s (a :: b :: rs)
  | .app (.kind .REGEXP_STAR) ⟨[a]⟩ =>
    (posCat s (expansion a)).map fun c => mkNode .OR #[eqNode s empty, membership s a, c]
  | _ => none

def cat : List Node → Node
  | [x] => x
  | xs => mkNode .REGEXP_CONCAT xs.toArray

def zero : Node := .const (.integer 0)
def sub (a b : Node) : Node := mkNode .SUB #[a, b]
def outside (s i n r : Node) : Node := notNode (membership (mkNode .STRING_SUBSTR #[s, i, n]) r)

/-- Exclude every split at `i`. For a star exclude the empty string separately
and only consider nonempty prefixes, leaving the same star on the suffix. -/
def quantified (s a b : Node) (isStar : Bool) : Node :=
  let i := indexVar
  let bound := mkNode (if isStar then .LEQ else .LT) #[i, zero]
  let q := mkBoundedForall #[i] (mkNode .OR #[bound, mkNode .LT #[len s, i],
    outside s zero i a, outside s i (sub (len s) i) b])
  if isStar then andNode (notNode (eqNode s empty)) q else q

/-- A fixed length at either end determines the split. In reverse order
the suffix comes first in the disjunction. -/
def fixed (s a b : Node) (n : Nat) (rev : Bool) : Node :=
  let k := Node.const (.integer n)
  let d := sub (len s) k
  if rev then orNode (outside s d k a) (outside s zero d b)
  else orNode (outside s zero k a) (outside s k d b)

/-- Prefer a fixed prefix, then a fixed suffix. The flag is the argument of
`re_unfold_neg_concat_fixed`, absent for `re_unfold_neg`. -/
def neg? (s : Node) : Node → Option (Node × Option Bool)
  | .app (.kind .REGEXP_STAR) ⟨[a]⟩ => some (quantified s a (star a) true, none)
  | .app (.kind .REGEXP_CONCAT) ⟨a :: b :: rs⟩ =>
    match fixedLength? a with
    | some n => some (fixed s a (cat (b :: rs)) n false, some false)
    | none =>
      match (a :: b :: rs).reverse with
      | z :: zs =>
        match fixedLength? z with
        | some n => some (fixed s z (cat zs.reverse) n true, some true)
        | none => some (quantified s a (cat (b :: rs)) false, none)
      | [] => none
  | _ => none

def hyp (pos : Bool) (s r : Node) : Node :=
  if pos then membership s r else notNode (membership s r)

def lemma (pos : Bool) (s r c : Node) : Node := mkNode .IMPLIES #[hyp pos s r, c]

def ok (pos : Bool) (s r c : Node) : Bool :=
  decide ((hyp pos s r).smtTypeF = .Bool) && decide (c.smtTypeF = .Bool) &&
    decide (s.smtTypeF ≠ .None) && r.getChildren.all (fun x => decide (x.smtTypeF ≠ .None)) &&
    QuantFreeVars.closed (hyp pos s r)

end Telos.ReUnfold
