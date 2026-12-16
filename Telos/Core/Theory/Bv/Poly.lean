import Telos.Core.Node.SmtTypeFast

/-!
# Polynomial certificates for bit-vector rewrites

Compare the difference of two polynomials modulo the word modulus. An atom
stands for a whole node. Keeping any subterm as an atom is sound, so we can
limit both traversal of shared expressions and expansion of products of sums.
The rewriter can still try the general CPC checker if this test fails.
-/

namespace Telos.BvPoly

open Node

abbrev Monomial := List Node × Int
abbrev Poly := List Monomial

def atom (n : Node) : Poly := [([n], 1)]

def neg (p : Poly) : Poly := p.map fun (xs, c) => (xs, -c)

def mul (p q : Poly) : Poly :=
  p.flatMap fun (xs, a) => q.map fun (ys, b) => (xs ++ ys, a * b)

/-- Expand only small polynomials. In particular, check the size before
forming a Cartesian product. -/
def chain (product : Bool) : List Poly → Option Poly
  | [] => some (if product then [([], 1)] else [])
  | p :: ps => do
    let q ← chain product ps
    if (if product then p.length * q.length else p.length + q.length) > 128 then none
    else some (if product then mul p q else p ++ q)

def expand (w : Nat) (rec : Node → Poly) (n : Node) : Poly :=
  match n with
  | .const (.bitVector _ v) => [([], v)]
  | .app (.kind k) cs =>
    match k, cs.toList with
    | .BITVECTOR_NEG, [x] =>
      if x.smtTypeF = .BitVec w then neg (rec x) else atom n
    | .BITVECTOR_SUB, [x, y] =>
      if x.smtTypeF = .BitVec w ∧ y.smtTypeF = .BitVec w then rec x ++ neg (rec y) else atom n
    | _, _ =>
      if (k = .BITVECTOR_ADD ∨ k = .BITVECTOR_MULT) ∧ 2 ≤ cs.size ∧ cs.size ≤ 256 ∧
          (∀ c ∈ cs.toList, c.smtTypeF = .BitVec w) then
        (chain (k == .BITVECTOR_MULT) (cs.toList.map rec)).getD (atom n)
      else atom n
  | _ => atom n

/-- Split the traversal budget among the children, including repeated
occurrences of a shared node. -/
def ofNode (w : Nat) : Nat → Node → Poly
  | 0, n => atom n
  | fuel + 1, n => expand w (ofNode w (fuel / n.getChildren.size)) n
termination_by budget _ => budget
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self ..)

/-- Combining equal monomials needs only a permutation of their factors.
The order in which the rewriter chose to sort them is irrelevant. -/
def collect (a : Monomial) : Poly → Poly
  | [] => [a]
  | b :: ps =>
    if a.1.Perm b.1 then (b.1, a.2 + b.2) :: ps else b :: collect a ps

def check (n m : Node) : Bool :=
  match n.smtTypeF with
  | .BitVec w =>
    0 < w && m.smtTypeF == .BitVec w &&
      let diff := ofNode w 256 n ++ neg (ofNode w 256 m)
      let modulus := (2 : Int) ^ w
      (diff.foldr collect []).all fun a => a.2 % modulus == 0
  | _ => false

end Telos.BvPoly
