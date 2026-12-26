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

/-- The same for equal monomials: it does not depend on the order of the factors. -/
def key (a : Monomial) : UInt64 := a.1.foldl (fun h n => h + n.hash) 0

/-- Add a monomial to a polynomial that starts with those of the same key.
Combining equal monomials needs only a permutation of their factors. The order
in which the rewriter chose to sort them is irrelevant. -/
def collect (a : Monomial) : Poly → Poly
  | [] => [a]
  | b :: ps =>
    if key a != key b then a :: b :: ps
    else if a.1.Perm b.1 then (b.1, a.2 + b.2) :: ps else b :: collect a ps

/-- Combine equal monomials. Sorting puts them next to each other, so that not
every two monomials are compared. -/
def norm (p : Poly) : Poly := (p.mergeSort fun a b => key a ≤ key b).foldr collect []

/-- Keep repeated multiplication bounded, even for a single monomial. -/
def small (p : Poly) : Bool :=
  p.all fun a => a.1.length ≤ 64 && a.2.natAbs.log2 ≤ 4096

/-- Expand only small polynomials: check the size before forming a Cartesian
product. -/
def product : List Poly → Option Poly
  | [] => some [([], 1)]
  | p :: ps => do
    let q ← product ps
    if p.length * q.length > 128 || !small q then none else some (mul p q)

/-- A sum may be long, since many of its children can share a monomial. `record`
limits the number of distinct ones. -/
def sum (ps : List Poly) : Option Poly :=
  if (ps.map List.length).sum > 65536 then none else some ps.flatten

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
      if (k = .BITVECTOR_ADD ∨ k = .BITVECTOR_MULT) ∧ 2 ≤ cs.size ∧ cs.size ≤ 65536 ∧
          allCheckedAs (.bitVector w) cs.toList = true then
        ((if k = .BITVECTOR_MULT then product else sum) (cs.toList.map rec)).getD (atom n)
      else atom n
  | _ => atom n

/-- Visit each shared arithmetic node once, children first, down to `depth`
levels below the roots. A missing child can safely stay opaque, so correctness
is independent of this traversal. -/
partial def order (depth : Nat) (roots : List Node) : List Node :=
  ((roots.forM (visit depth)).run ({}, #[])).2.2.toList
where
  visit (depth : Nat) (n : Node) : StateM (Std.HashSet Key × Array Node) Unit := do
    if depth == 0 then return
    let (seen, _) ← get
    if seen.size ≥ 65536 || seen.contains ⟨n⟩ then return
    modify fun (s, ns) => (s.insert ⟨n⟩, ns)
    match n with
    | .app (.kind k) cs =>
      if (k == .BITVECTOR_MULT || k == .BITVECTOR_ADD || k == .BITVECTOR_SUB ||
          k == .BITVECTOR_NEG) && cs.size ≤ 65536 then
        for c in cs do visit (depth - 1) c
    | _ => pure ()
    modify fun (s, ns) => (s, ns.push n)

abbrev Table := Std.HashMap Key Poly

def lookup (t : Table) (n : Node) : Poly := t[Key.mk n]?.getD (atom n)

/-- Collect like terms before sharing a polynomial with its parents. Bound
degree and coefficient size too, since repeated squaring can double either
even when the polynomial consists of a single monomial. -/
def record (w : Nat) (t : Table) (n : Node) : Table :=
  let p := norm (expand w (lookup t) n)
  if p.length ≤ 8192 && small p then t.insert ⟨n⟩ p else t

/-- Return the table itself so compiled callers share it across all lookups. -/
def normalize (w : Nat) (roots : List Node) (depth : Nat := 65536) : Table :=
  (order depth roots).foldl (record w) {}

def vanishes (w : Nat) (p : Poly) : Bool :=
  let modulus := (2 : Int) ^ w
  (norm p).all fun a => a.2 % modulus == 0

/-- Most rewrites change only the top of a term, which can be large: the terms
are expanded in full only if their top levels do not suffice. -/
def check (n m : Node) : Bool :=
  match n.checkedWidth with
  | some w =>
    0 < w && m.checkedWidth == some w &&
      [3, 65536].any fun depth =>
        let t := normalize w [n, m] depth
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
