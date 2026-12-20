import Telos.Core.Node.CheckedType
import Telos.Core.Node.Key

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

/-- Combining equal monomials needs only a permutation of their factors.
The order in which the rewriter chose to sort them is irrelevant. -/
def collect (a : Monomial) : Poly → Poly
  | [] => [a]
  | b :: ps =>
    if a.1.Perm b.1 then (b.1, a.2 + b.2) :: ps else b :: collect a ps

/-- Keep repeated multiplication bounded, even for a single monomial. -/
def small (p : Poly) : Bool :=
  p.all fun a => a.1.length ≤ 64 && a.2.natAbs.log2 ≤ 4096

/-- Expand only small polynomials. In particular, check the size before
forming a Cartesian product. For a flattened sum, count distinct terms
after merging each summand, since many children can share a monomial. -/
def chain (product : Bool) : List Poly → Option Poly
  | [] => some (if product then [([], 1)] else [])
  | p :: ps => do
    let q ← chain product ps
    if product then
      if p.length * q.length > 128 || !small q then none else some (mul p q)
    else
      let sum := p.foldr collect q
      if sum.length > 128 then none else some sum

def expand (w : Nat) (rec : Node → Poly) (n : Node) : Poly :=
  match n with
  | .const (.bitVector _ v) => [([], v)]
  | .app (.kind k) cs =>
    match k, cs.toList with
    | .BITVECTOR_NEG, [x] =>
      if x.checkedWidth = some w then neg (rec x) else atom n
    | .BITVECTOR_SUB, [x, y] =>
      if x.checkedWidth = some w ∧ y.checkedWidth = some w then rec x ++ neg (rec y) else atom n
    | _, _ =>
      if (k = .BITVECTOR_ADD ∨ k = .BITVECTOR_MULT) ∧ 2 ≤ cs.size ∧ cs.size ≤ 2048 ∧
          allCheckedAs (.bitVector w) cs.toList = true then
        (chain (k == .BITVECTOR_MULT) (cs.toList.map rec)).getD (atom n)
      else atom n
  | _ => atom n

/-- Visit each shared arithmetic node once, children first. A missing child
can safely stay opaque, so correctness is independent of this traversal. -/
partial def order (roots : List Node) : List Node :=
  ((roots.forM visit).run ({}, #[])).2.2.toList
where
  visit (n : Node) : StateM (Std.HashSet Key × Array Node) Unit := do
    let (seen, _) ← get
    if seen.size ≥ 2048 || seen.contains ⟨n⟩ then return
    modify fun (s, ns) => (s.insert ⟨n⟩, ns)
    match n with
    | .app (.kind k) cs =>
      if (k == .BITVECTOR_MULT || k == .BITVECTOR_ADD || k == .BITVECTOR_SUB ||
          k == .BITVECTOR_NEG) && cs.size ≤ 2048 then
        for c in cs do visit c
    | _ => pure ()
    modify fun (s, ns) => (s, ns.push n)

abbrev Table := Std.HashMap Key Poly

def lookup (t : Table) (n : Node) : Poly := t[Key.mk n]?.getD (atom n)

/-- Collect like terms before sharing a polynomial with its parents. Bound
degree and coefficient size too, since repeated squaring can double either
even when the polynomial consists of a single monomial. -/
def record (w : Nat) (t : Table) (n : Node) : Table :=
  let p := expand w (lookup t) n
  if p.length ≤ 128 && small p then
    t.insert ⟨n⟩ (p.foldr collect [])
  else t

/-- Return the table itself so compiled callers share it across all lookups. -/
def normalize (w : Nat) (roots : List Node) : Table :=
  (order roots).foldl (record w) {}

def vanishes (w : Nat) (p : Poly) : Bool :=
  let modulus := (2 : Int) ^ w
  (p.foldr collect []).all fun a => a.2 % modulus == 0

def check (n m : Node) : Bool :=
  match n.checkedWidth with
  | some w =>
    0 < w && m.checkedWidth == some w &&
      let t := normalize w [n, m]
      vanishes w (lookup t n ++ neg (lookup t m))
  | _ => false

/-- Rewriting an equality preserves the difference of its two sides,
possibly up to sign when the rewriter exchanges the sides. -/
def EqOk (w : Nat) (flip : Bool) (l r a b n m : Node) : Prop :=
  n = eqNode l r ∧ m = eqNode a b ∧ n.checkedBool = true ∧ m.checkedBool = true ∧
    0 < w ∧ allCheckedAs (.bitVector w) [l, r, a, b] = true ∧
    let t := normalize w [l, r, a, b]
    let lhs := lookup t l ++ neg (lookup t r)
    let rhs := if flip then lookup t b ++ neg (lookup t a) else lookup t a ++ neg (lookup t b)
    vanishes w (lhs ++ neg rhs) = true

instance (w : Nat) (flip : Bool) (l r a b n m : Node) : Decidable (EqOk w flip l r a b n m) := by
  unfold EqOk
  infer_instance

end Telos.BvPoly
