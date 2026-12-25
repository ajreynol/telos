import Telos.Core.Node.FastType
import Telos.Core.Node.CheckedType
import Telos.Core.Node.Order
import Telos.Core.Node.NodeOrder
import Telos.Core.Node.DecEq
import Telos.Core.Profile
import Telos.Core.RatFast

/-!
# Polynomial normal forms of arithmetic terms

cvc5's `rewriter::Sum` (`addition.cpp`): the polynomial of an arithmetic term
(`polyOf`) and the term of a polynomial in cvc5's normal form (`Poly.toNode`).
`arithNorm n` is the normal form of `n`.

This code is not trusted, and its results need no run-time check:
`verification/TelosProofs/Core/ArithNorm.lean` proves that `arithNorm n` has the
same polynomial value as `n`, so that CPC's `arith_poly_norm` accepts
`(= n (arithNorm n))` (given the conditions of `ArithNormOk`). It stays below
`Telos.Core.Step.Certified` so that certified rewrites can name it.
-/

namespace Telos.Arith

open Node

/-! ## Polynomials, as cvc5's `rewriter::Sum` -/

-- (no profiling probe: these are asked at each comparison of monomials, where
-- a probe's two closures cost more than the test)
def isInt (n : Node) : Bool := n.typeHint == some .integer

def isReal (n : Node) : Bool := n.typeHint == some .real

/-- cvc5's `LeafNodeComparator`, for non-constant leaves: real terms before
integer terms, variables before other terms, then the term order. -/
def leafLt (a b : Node) : Bool :=
  if a == b then false
  else if isInt a != isInt b then !isInt a
  else if a.isVar != b.isVar then a.isVar
  else Node.lt a b

/-- A monomial: its non-constant factors, sorted by `leafLt`. -/
abbrev Mono := List Node

def sortLeaves (fs : List Node) : List Node :=
  fs.foldr (fun x acc => insert x acc) []
where
  insert (x : Node) : List Node → List Node
    | [] => [x]
    | y :: ys => if leafLt y x then y :: insert x ys else x :: y :: ys

/-- The node cvc5 keys a monomial by (`mkNonlinearMult`). -/
def monoKey : Mono → Node
  | [] => .const (.integer 1)
  | [x] => x
  | xs => mkNode .MULT xs.toArray

/-- cvc5's `LeafNodeComparator` on monomial keys: the constant monomial first,
then by node id (`o`, see `NodeOrder`). -/
def monoLt (a b : Mono) (o : NodeOrder := {}) : Bool :=
  match a, b with
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | _, _ =>
    let ka := monoKey a
    let kb := monoKey b
    let ia := a.all isInt
    let ib := b.all isInt
    if ka == kb then false
    else if ia != ib then !ia
    else if ka.isVar != kb.isVar then ka.isVar
    else o.lt ka kb

/-- A sum of monomials with rational coefficients, none zero. -/
abbrev Poly := List (Mono × Rat)

namespace Poly

/-- Add `c` times the monomial `m`. Monomials are compared by `decide (_ = _)`
(`Node.decEq`), structural equality, rather than the derived `BEq`, whose laws
cannot be proved. -/
def addMono (p : Poly) (m : Mono) (c : Rat) : Poly :=
  if c = 0 then p
  else match p.find? (fun e => decide (e.1 = m)) with
    | some (_, d) =>
      let p := p.filter (fun e => !decide (e.1 = m))
      if c + d = 0 then p else p ++ [(m, c + d)]
    | none => p ++ [(m, c)]

/-- The fold of `addAll`: each monomial's coefficient so far, with the position
of its last nonzero addition, and the next position. -/
def addAllMap (es : List (Mono × Rat)) (h : Std.HashMap Mono (Rat × Nat) × Nat) :
    Std.HashMap Mono (Rat × Nat) × Nat :=
  es.foldl (init := h) fun (h, i) (m, c) =>
    if c = 0 then (h, i) else (h.insert m ((h.getD m (0, 0)).1 + c, i), i + 1)

/-- Add the monomials `es` to `p`, in order, in time `O(n log n)`: what
`addMono` one at a time gives (`TelosTests/PolyAdd.lean`). The coefficients
are summed in a hash map, with the position of each monomial's last nonzero
addition, and the monomials with a nonzero sum come in the order of those
positions, as `addMono` moves a monomial last when it changes. -/
def addAllHash (p : Poly) (es : List (Mono × Rat)) : Poly :=
  let h := (addAllMap (p ++ es) ({}, 0)).1
  ((h.toList.filter (·.2.1 ≠ 0)).mergeSort (fun a b => a.2.2 ≤ b.2.2)).map fun (m, c, _) => (m, c)

/-- Add the monomials `es` to `p`, in order (cvc5's `addToSum`): one at a time
for few, which is faster, else by `addAllHash`, which is not quadratic. -/
def addAll (p : Poly) (es : List (Mono × Rat)) : Poly :=
  if p.length + es.length ≤ 16 then es.foldl (fun acc (m, c) => acc.addMono m c) p
  else addAllHash p es

def add (p q : Poly) : Poly := p.addAll q

def scale (p : Poly) (c : Rat) : Poly :=
  if c = 0 then [] else p.map fun (m, d) => (m, c * d)

/-- The products of the monomials of `p` and `q`, in order. -/
def products (p q : Poly) : List (Mono × Rat) :=
  p.flatMap fun (m₁, c₁) => q.map fun (m₂, c₂) => (sortLeaves (m₁ ++ m₂), c₁ * c₂)

def mul (p q : Poly) : Poly :=
  if p.length * q.length ≤ 16 then
    p.foldl (fun acc (m₁, c₁) =>
      q.foldl (fun acc (m₂, c₂) => acc.addMono (sortLeaves (m₁ ++ m₂)) (c₁ * c₂)) acc) []
  else Poly.addAllHash [] (products p q)

def const (c : Rat) : Poly := if c = 0 then [] else [([], c)]

def constant (p : Poly) : Rat := ((p.find? (·.1 == [])).map (·.2)).getD 0

def removeConstant (p : Poly) : Poly := p.filter (·.1 != [])

/-- What `monoLt` compares of a monomial: its key, whether its factors are all
integers, whether its key is a variable, and the key's id in `o` (if `o` has
ids). -/
structure MonoInfo where
  key : Node
  int : Bool
  var : Bool
  id : Option Nat

def monoInfo (o : NodeOrder) (m : Mono) : MonoInfo :=
  let k := monoKey m
  { key := k, int := m.all isInt, var := k.isVar,
    id := if o.decl.isEmpty && o.ids.isEmpty then none else o.id? k }

/-- `monoLt a b o`, from `monoInfo o a` and `monoInfo o b`. -/
def monoLtInfo (o : NodeOrder) (a b : Mono × MonoInfo) : Bool :=
  match a.1, b.1 with
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | _, _ =>
    let (x, y) := (a.2, b.2)
    if x.key == y.key then false
    else if x.int != y.int then !x.int
    else if x.var != y.var then x.var
    else if o.decl.isEmpty && o.ids.isEmpty then Node.lt x.key y.key
    else NodeOrder.lt.ltIds x.key y.key x.id y.id

/-- The monomials in cvc5's order (`monoLt`); for more than a few, what each is
compared by is computed once. -/
def sorted (p : Poly) (o : NodeOrder := {}) : Poly :=
  if p.length ≤ 8 then p.mergeSort fun a b => !monoLt b.1 a.1 o else
  ((p.map fun e => (e, monoInfo o e.1)).mergeSort fun a b =>
    !monoLtInfo o (b.1.1, b.2) (a.1.1, a.2)).map (·.1)

theorem sorted_perm (p : Poly) (o : NodeOrder) : (p.sorted o).Perm p := by
  unfold sorted
  split
  · exact List.mergeSort_perm p _
  have h := (List.mergeSort_perm (p.map fun e => (e, monoInfo o e.1))
    (fun a b => !monoLtInfo o (b.1.1, b.2) (a.1.1, a.2))).map (·.1)
  simpa [List.map_map, Function.comp_def] using h

/-- The leading (first non-constant) coefficient, in cvc5's order. -/
def leadingCoeff? (p : Poly) (o : NodeOrder := {}) : Option Rat := (((p.sorted o).find? (·.1 != [])).map (·.2))

/-- Whether every leaf is an integer (cvc5's `isIntegral`). -/
def isIntegral (p : Poly) : Bool := p.all fun (m, _) => m.all isInt

end Poly

/-- The polynomial of an arithmetic term (cvc5's `addToSum`, flattening through
`+`, `-`, `*`, unary `-`, `to_real` and division by a constant). -/
def polyOf (n : Node) : Poly :=
  match n with
  | .const (.integer i) => .const i
  | .const (.rational q) => .const q
  | .app (.kind .ADD) cs => Poly.addAll [] (cs.attach.toList.map fun ⟨c, _⟩ => polyOf c).flatten
  | .app (.kind .SUB) ⟨[a, b]⟩ => (polyOf a).add ((polyOf b).scale (-1))
  | .app (.kind .NEG) ⟨[a]⟩ => (polyOf a).scale (-1)
  | .app (.kind .MULT) cs =>
    (cs.attach.toList.map fun ⟨c, _⟩ => polyOf c).foldl Poly.mul (.const 1)
  | .app (.kind .TO_REAL) ⟨[a]⟩ => polyOf a
  | .app (.kind .DIVISION) ⟨[a, .const (.rational q)]⟩ =>
    if q == 0 then [([n], 1)] else (polyOf a).scale (1 / q)
  | .app (.kind .DIVISION) ⟨[a, .const (.integer i)]⟩ =>
    if i == 0 then [([n], 1)] else (polyOf a).scale (1 / (i : Rat))
  | n => [([n], 1)]
termination_by sizeOf n
decreasing_by
  all_goals first
    | (have := Array.sizeOf_lt_of_mem ‹_ ∈ _›; simp_all; omega)
    | (simp_all; omega)

private abbrev PolyOf (n : Node) := { p : Poly // p = polyOf n }
private abbrev PolysOf (ns : List Node) := { ps : List Poly // ps = ns.map polyOf }
private abbrev PolyM := StateM (Std.HashMap Key ((n : Node) × PolyOf n))

private instance (n : Node) : Inhabited (PolyOf n) := ⟨⟨polyOf n, rfl⟩⟩
private instance (ns : List Node) : Inhabited (PolysOf ns) := ⟨⟨ns.map polyOf, rfl⟩⟩

mutual

private partial def polyOfM (n : Node) : PolyM (PolyOf n) := do
  if let some ⟨m, p⟩ := (← get).get? ⟨n⟩ then
    if e : m = n then return e ▸ p
  let result ← match h : n with
    | .app (.kind .ADD) cs => do
      let ⟨ps, hp⟩ ← polysOfM cs.toList
      pure ⟨Poly.addAll [] ps.flatten, by simp [h, polyOf, hp]⟩
    | .app (.kind .SUB) #[a, b] => do
      let ⟨p, hp⟩ ← polyOfM a
      let ⟨q, hq⟩ ← polyOfM b
      pure ⟨p.add (q.scale (-1)), by simp [h, polyOf, hp, hq]⟩
    | .app (.kind .NEG) #[a] => do
      let ⟨p, hp⟩ ← polyOfM a
      pure ⟨p.scale (-1), by simp [h, polyOf, hp]⟩
    | .app (.kind .MULT) cs => do
      let ⟨ps, hp⟩ ← polysOfM cs.toList
      pure ⟨ps.foldl Poly.mul (.const 1), by simp [h, polyOf, hp]⟩
    | .app (.kind .TO_REAL) #[a] => do
      let ⟨p, hp⟩ ← polyOfM a
      pure ⟨p, by simp [h, polyOf, hp]⟩
    | .app (.kind .DIVISION) #[a, .const (.rational q)] =>
      if hq : (q == 0) = false then do
        let ⟨p, hp⟩ ← polyOfM a
        pure ⟨p.scale (1 / q), by simp [h, polyOf, hp, hq]⟩
      else return ⟨polyOf n, rfl⟩
    | .app (.kind .DIVISION) #[a, .const (.integer i)] =>
      if hi : (i == 0) = false then do
        let ⟨p, hp⟩ ← polyOfM a
        pure ⟨p.scale (1 / (i : Rat)), by simp [h, polyOf, hp, hi]⟩
      else return ⟨polyOf n, rfl⟩
    | _ => return ⟨polyOf n, rfl⟩
  modify (·.insert ⟨n⟩ ⟨n, result⟩)
  return result

private partial def polysOfM : (ns : List Node) → PolyM (PolysOf ns)
  | [] => pure ⟨[], rfl⟩
  | n :: ns => do
    let ⟨p, hp⟩ ← polyOfM n
    let ⟨ps, hps⟩ ← polysOfM ns
    return ⟨p :: ps, by simp [hp, hps]⟩

end

private def polyOfShared (n : Node) : PolyOf n :=
  match n.getKind with
  | .ADD | .SUB | .NEG | .MULT | .TO_REAL | .DIVISION => (polyOfM n).run' {}
  | _ => ⟨polyOf n, rfl⟩

/-- Compute `polyOf` once for each shared arithmetic subterm. The cache
retains the polynomial in the same monomial order as `polyOf`. -/
def polyOfCached (n : Node) : Poly := (polyOfShared n).1

@[csimp] theorem polyOf_csimp : @polyOf = @polyOfCached :=
  funext fun n => (polyOfShared n).2.symm

/-- A constant of the given arithmetic type. -/
def constNode (real : Bool) (c : Rat) : Node :=
  if real then .const (.rational c) else .const (.integer c.num)

/-- A leaf of a sum of type `Real` when `real`: integer leaves get `to_real`. -/
def wrapLeaf (real : Bool) (l : Node) : Node := if real && isInt l then mkNode .TO_REAL #[l] else l

/-- The product of factors: the factor itself when there is one. -/
def productNode : List Node → Node
  | [x] => x
  | xs => mkNode .MULT xs.toArray

def monoNode (real : Bool) (fs : Mono) : Node := productNode (fs.map (wrapLeaf real))

/-- `termNode`, with the factors in the order given. -/
def termNodeRaw (real : Bool) : Mono × Rat → Node
  | ([], c) => constNode real c
  | (fs, c) =>
    if real && fs.all isInt then
      -- An integer monomial of a real sum: as cvc5 prints its mixed sums,
      -- `(to_real (* c m))` for an integral `c`, else `(* c (to_real m))`.
      if c.isInt then
        mkNode .TO_REAL #[if c = 1 then productNode fs else
          mkNode .MULT #[constNode false c, productNode fs]]
      else mkNode .MULT #[constNode true c, mkNode .TO_REAL #[productNode fs]]
    else if c = 1 then monoNode real fs else mkNode .MULT #[constNode real c, monoNode real fs]

/-- cvc5's `LeafNodeComparator` on the factors of a monomial: real terms before
integer terms, variables before other terms, then by node id (`o`, without the
ids of terms created during solving, but for skolems: `NodeOrder.ltStable`). -/
def leafLtAt (o : NodeOrder) (a b : Node) : Bool :=
  if a == b then false
  else if isInt a != isInt b then !isInt a
  else if a.isVar != b.isVar then a.isVar
  else o.ltStable a b

/-- The factors of a monomial in cvc5's order (with no node ids, `leafLt`'s, in
which `polyOf` keeps them). -/
def orderLeaves (o : NodeOrder) (fs : Mono) : Mono :=
  if o.decl.isEmpty && o.ids.isEmpty then fs else fs.mergeSort fun a b => !leafLtAt o b a

/-- The term `c * fs` of a sum of type `Real` when `real` (cvc5's `mkMultTerm`),
its factors in cvc5's order. -/
def termNode (real : Bool) (e : Mono × Rat) (o : NodeOrder := {}) : Node :=
  termNodeRaw real (orderLeaves o e.1, e.2)

/-- The node of a sum of terms. -/
def sumNode (real : Bool) : List Node → Node
  | [] => constNode real 0
  | [t] => t
  | ts => mkNode .ADD ts.toArray

/-- The node of a polynomial in cvc5's normal form (`collectSum`, `mkMultTerm`),
of type `Real` when `real`. -/
def Poly.toNodeAt (real : Bool) (p : Poly) (o : NodeOrder := {}) : Node :=
  sumNode real ((p.sorted o).map (termNode real · o))

/-- The node of a polynomial in cvc5's normal form. A real sum of integer leaves
with integral coefficients is an integer sum for cvc5 (`maybeEnsureReal`), so it
is `(to_real (+ (- 3) x))`. -/
def Poly.toNode (real : Bool) (p : Poly) (o : NodeOrder := {}) : Node :=
  if real && p.isIntegral && p.all (·.2.isInt) && p.any (·.1 != []) then
    mkNode .TO_REAL #[p.toNodeAt false o]
  else p.toNodeAt real o

/-- The normal form of an arithmetic term. -/
def arithNorm (n : Node) (o : NodeOrder := {}) : Node := (polyOf n).toNode (isReal n) o

/-- Both sides of a polynomial identity have the same arithmetic sort. -/
def sameArithSort (a b : Node) : Bool :=
  a.checkedType.any fun t =>
    (t == .integer || t == .real) && b.checkedType == some t

def PolyEqOk (a b : Node) : Prop :=
  sameArithSort a b = true ∧ List.Perm (polyOf a) (polyOf b)

instance (a b : Node) : Decidable (PolyEqOk a b) := by unfold PolyEqOk; infer_instance

/-- The conditions under which `(= n m)`, for `m = arithNorm n` and `p = polyOf n`,
is statically known to be an `arith_poly_norm` step, all cheap to decide: `n`
has an arithmetic type, the equation is well typed, and an integer normal form
has integer coefficients. `p` and `m` are arguments so that they are computed
once. -/
def ArithNormOk (n : Node) (p : Poly) (m : Node) : Prop :=
  sameArithSort n m = true ∧ (isReal n = true ∨ p.all (·.2.isInt) = true)

instance (n : Node) (p : Poly) (m : Node) : Decidable (ArithNormOk n p m) := by
  unfold ArithNormOk
  infer_instance

/-! ## Terms made from a scaled polynomial

The rewriter makes the bound `(>= s c)` of `(>= a b)` from the polynomial of
`(- a b)`: scaled, then split into its constant and the rest. So `(- s c)` is
known to have the value of the scaled polynomial, and nothing has to be computed
to check it. -/

/-- `s` is a node of `p`: its normal form, or an integer one under `to_real`. -/
inductive NodeOf (o : NodeOrder) (p : Poly) : Node → Prop where
  | node {real : Bool} (h : (real || p.all (·.2.isInt)) = true) : NodeOf o p (p.toNode real o)
  | toReal (h : p.all (·.2.isInt) = true) : NodeOf o p (mkNode .TO_REAL #[p.toNode false o])

/-- `y` is a difference with the value of `μ * p`: `(- s c)` where `s - c` is
`μ * p` split at its constant, or `(- c s)` where `s - c` is `- μ * p` so split. -/
inductive ScaledDiff (o : NodeOrder) (p : Poly) (μ : Rat) : Node → Prop where
  | sub {real : Bool} {s : Node} (hs : NodeOf o (p.scale μ).removeConstant s)
      (hc : (real || (-(p.scale μ).constant).isInt) = true) :
      ScaledDiff o p μ (mkNode .SUB #[s, constNode real (-(p.scale μ).constant)])
  | flip {real : Bool} {s : Node} (hs : NodeOf o (p.scale (-μ)).removeConstant s)
      (hc : (real || (-(p.scale (-μ)).constant).isInt) = true) :
      ScaledDiff o p μ (mkNode .SUB #[constNode real (-(p.scale (-μ)).constant), s])
  | toReal {y : Node} (h : ScaledDiff o p μ y) : ScaledDiff o p μ (mkNode .TO_REAL #[y])

/-- `(* cx x)`, for a constant `cx`. -/
def scaledNode (real : Bool) (cx : Rat) (x : Node) : Node := mkNode .MULT #[constNode real cx, x]

/-- Two terms have the same polynomial: by computing both, or by the construction
of one from the polynomial of the other. -/
inductive SamePoly (a b : Node) : Prop where
  | perm (h : List.Perm (polyOf a) (polyOf b)) : SamePoly a b
  | scaled {o : NodeOrder} {real : Bool} {cx cy μ : Rat} {x y : Node}
      (ha : a = scaledNode real cx x) (hb : b = scaledNode real cy y)
      (hc : (real || cx.isInt && cy.isInt) = true) (hμ : cx = cy * μ)
      (h : ScaledDiff o (polyOf x) μ y) : SamePoly a b

def isRelation : Kind → Bool
  | .LT | .LEQ | .EQUAL | .GEQ | .GT => true
  | _ => false

/-- `x` is `(- p q)`, or `(to_real (- p q))`. (The nodes are rebuilt from `p` and
`q`: compared with `x`, whose children they are, in constant time.) -/
def isDiffOf (x p q : Node) : Bool :=
  let d := Node.app (.kind .SUB) #[p, q]
  decide (x = d) || decide (x = .app (.kind .TO_REAL) #[d])

/-- The parts of a step of `arith_poly_norm_rel` from `(= (* cx x) (* cy y))` to
`(= (r x₁ x₂) (r y₁ y₂))`. -/
structure RelParts where
  r : Kind
  x₁ : Node
  x₂ : Node
  y₁ : Node
  y₂ : Node
  cx : Node
  x : Node
  cy : Node
  y : Node

/-- The parts of `n`, `m`, `a` and `b`, if they have the shapes of a step of
`arith_poly_norm_rel` with constants `cx` and `cy` (`relPartsOk` checks them). -/
def relParts? (n m a b : Node) : Option RelParts := do
  let .app (.kind r) xs := n | none
  if !isRelation r then none
  let #[x₁, x₂] := xs | none
  let #[y₁, y₂] := m.getChildren | none
  let .app (.kind .MULT) #[cx@(.const _), x] := a | none
  let .app (.kind .MULT) #[cy@(.const _), y] := b | none
  some { r, x₁, x₂, y₁, y₂, cx, x, cy, y }

/-- The coefficients must have the same numeric type so the products
have the same terminator. Both must be nonzero. Inequalities also need
the two signs to agree. -/
def relCoeffsOk (k : Kind) : Node → Node → Bool
  | .const (.integer x), .const (.integer y) =>
    x != 0 && y != 0 && (k == .EQUAL || decide (x < 0) == decide (y < 0))
  | .const (.rational x), .const (.rational y) =>
    x != 0 && y != 0 && (k == .EQUAL || decide (x < 0) == decide (y < 0))
  | _, _ => false

/-- Check the two differences, their coefficients and the relation on nodes. -/
def relPartsOk (n m a b : Node) (p : RelParts) : Bool :=
  isRelation p.r &&
    decide (n = .app (.kind p.r) #[p.x₁, p.x₂]) && decide (m = .app (.kind p.r) #[p.y₁, p.y₂]) &&
    decide (a = .app (.kind .MULT) #[p.cx, p.x]) && decide (b = .app (.kind .MULT) #[p.cy, p.y]) &&
    isDiffOf p.x p.x₁ p.x₂ && isDiffOf p.y p.y₁ p.y₂ &&
    relCoeffsOk p.r p.cx p.cy

/-- `relPartsOk` of the parts of `n`, `m`, `a` and `b`. -/
def relShapeOk (n m a b : Node) : Bool :=
  match relParts? n m a b with
  | some p => relPartsOk n m a b p
  | none => false

/-- The conditions under which `(= n m)` follows from the premise `(= a b)` by
`arith_poly_norm_rel`, with the premise statically known to be an
`arith_poly_norm` step: `a` has an arithmetic type, both equations are well
typed, `a` and `b` have the same telos polynomial, and the step has the
shape that Logos's `arith_poly_norm_rel` program accepts (`relShapeOk`, on the
nodes, without translating them). -/
def ArithRelOk (n m a b : Node) : Prop :=
  (sameArithSort a b = true ∧ SamePoly a b) ∧ (eqNode n m).checkedBool = true ∧ relShapeOk n m a b = true

/-- `ArithRelOk`, decided by computing the polynomials of `a` and `b` (natively,
without Logos's normalizer). -/
def ArithRelCheck (n m a b : Node) : Prop :=
  PolyEqOk a b ∧ (eqNode n m).checkedBool = true ∧ relShapeOk n m a b = true

instance (n m a b : Node) : Decidable (ArithRelCheck n m a b) := by
  unfold ArithRelCheck
  infer_instance

theorem ArithRelCheck.ok {n m a b : Node} (h : ArithRelCheck n m a b) : ArithRelOk n m a b :=
  ⟨⟨h.1.1, .perm h.1.2⟩, h.2⟩

/-- A step from `(>= a b)` to `(>= l r)` has the right shape, if `x` and `y` are
their differences and the coefficients fit. -/
theorem relShapeOk_geq {a b l r x y : Node} {real : Bool} {cx cy : Rat}
    (hx : isDiffOf x a b = true) (hy : isDiffOf y l r = true)
    (hc : relCoeffsOk .GEQ (constNode real cx) (constNode real cy) = true) :
    relShapeOk (mkNode .GEQ #[a, b]) (mkNode .GEQ #[l, r]) (scaledNode real cx x) (scaledNode real cy y) = true := by
  have parts : relParts? (mkNode .GEQ #[a, b]) (mkNode .GEQ #[l, r]) (scaledNode real cx x) (scaledNode real cy y) =
      some ⟨.GEQ, a, b, l, r, constNode real cx, x, constNode real cy, y⟩ := by cases real <;> rfl
  unfold relShapeOk
  rw [parts]
  simp [relPartsOk, hx, hy, hc, isRelation, mkNode, scaledNode]

end Telos.Arith
