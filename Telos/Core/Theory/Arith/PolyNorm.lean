import Cpc.Logos
import Telos.Core.Node.ToEo
import Telos.Core.Node.FastType
import Telos.Core.Node.Order
import Telos.Core.Node.NodeOrder
import Telos.Core.Node.DecEq
import Telos.Core.Profile
import Telos.Core.Native.Arithmetic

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

open Eo Smtm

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

/-- The conditions under which `(= n m)`, for `m = arithNorm n` and `p = polyOf n`,
is statically known to be an `arith_poly_norm` step, all cheap to decide: `n`
has an arithmetic type, the equation is well typed, and an integer normal form
has integer coefficients. `p` and `m` are arguments so that they are computed
once. -/
def ArithNormOk (n : Node) (p : Poly) (m : Node) : Prop :=
  (n.smtType = .Int ∨ n.smtType = .Real) ∧
    __smtx_typeof (__eo_to_smt (eqFormula n m)) = .Bool ∧
    (isReal n = true ∨ p.all (·.2.isInt) = true)

/-- Decided with `smtTypeF`, without translating to Logos (`smtTypeF_eq`). -/
instance (n : Node) (p : Poly) (m : Node) : Decidable (ArithNormOk n p m) :=
  let T := n.smtTypeF
  decidable_of_iff ((T = .Int ∨ T = .Real) ∧ __smtx_typeof_eq T m.smtTypeF = .Bool ∧
      (isReal n = true ∨ p.all (·.2.isInt) = true))
    (by simp only [T, ArithNormOk, Node.typeof_eqFormula, Node.smtTypeF_eq])

/-- The operator of a relation that `arith_poly_norm_rel` relates. -/
def relOp? : Kind → Option UserOp
  | .LT => some .lt
  | .LEQ => some .leq
  | .EQUAL => some .eq
  | .GEQ => some .geq
  | .GT => some .gt
  | _ => none

/-- `x` is `(- p q)`, or `(to_real (- p q))`. (The nodes are rebuilt from `p` and
`q`: compared with `x`, whose children they are, in constant time.) -/
def isDiffOf (x p q : Node) : Bool :=
  let d := Node.app (.kind .SUB) #[p, q]
  decide (x = d) || decide (x = .app (.kind .TO_REAL) #[d])

/-- The parts of a step of `arith_poly_norm_rel` from `(= (* cx x) (* cy y))` to
`(= (r x₁ x₂) (r y₁ y₂))`. -/
structure RelParts where
  r : Kind
  op : UserOp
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
  let op ← relOp? r
  let #[x₁, x₂] := xs | none
  let #[y₁, y₂] := m.getChildren | none
  let .app (.kind .MULT) #[cx@(.const _), x] := a | none
  let .app (.kind .MULT) #[cy@(.const _), y] := b | none
  some { r, op, x₁, x₂, y₁, y₂, cx, x, cy, y }

/-- **Logos's `arith_poly_norm_rel` accepts `(= n m)` from `(= a b)`**, by these
parts: `n` is `(r x₁ x₂)` and `m` is `(r y₁ y₂)` for a relation `r`, `a` is
`(* cx x)` and `b` is `(* cy y)`, with `x` the difference of `x₁` and `x₂`
(maybe under `to_real`) and `y` that of `y₁` and `y₂`. Only the two coefficients
are translated, to check their terminators of `*` and their signs for `r`.
The compiler uses the native arithmetic helpers for these checks
(`relPartsOk_prog`, in `TelosProofs/Core/Theory/Arith/PolyNorm.lean`). -/
def relPartsOk (n m a b : Node) (p : RelParts) : Bool :=
  letI : DecidableEq Term := Node.decTermEq
  decide (relOp? p.r = some p.op) &&
    decide (n = .app (.kind p.r) #[p.x₁, p.x₂]) && decide (m = .app (.kind p.r) #[p.y₁, p.y₂]) &&
    decide (a = .app (.kind .MULT) #[p.cx, p.x]) && decide (b = .app (.kind .MULT) #[p.cy, p.y]) &&
    isDiffOf p.x p.x₁ p.x₂ && isDiffOf p.y p.y₁ p.y₂ &&
    decide (typedNil UserOp.mult p.cx.toEo = typedNil UserOp.mult p.cy.toEo) &&
    decide (__eo_to_q (typedNil UserOp.mult p.cx.toEo) = Term.Rational (NativeArithmetic.native_mk_rational 1 1)) &&
    decide (__is_poly_norm_rel_consts (eoApp2 p.op p.cx.toEo p.cy.toEo) = Term.Boolean true)

/-- `relPartsOk` of the parts of `n`, `m`, `a` and `b`. -/
def relShapeOk (n m a b : Node) : Bool :=
  match relParts? n m a b with
  | some p => relPartsOk n m a b p
  | none => false

/-- The conditions under which `(= n m)` follows from the premise `(= a b)` by
`arith_poly_norm_rel`, with the premise statically known to be an
`arith_poly_norm` step: `a` has an arithmetic type, both equations are well
typed, `a` and `b` have the same telos polynomial up to the order of its
monomials (decided natively, without Logos's normalizer), and the step has the
shape that Logos's `arith_poly_norm_rel` program accepts (`relShapeOk`, decided
on the nodes, without translating them). -/
def ArithRelOk (n m a b : Node) : Prop :=
  (a.smtType = .Int ∨ a.smtType = .Real) ∧
    __smtx_typeof (__eo_to_smt (eqFormula a b)) = .Bool ∧
    List.Perm (polyOf a) (polyOf b) ∧
    __smtx_typeof (__eo_to_smt (eqFormula n m)) = .Bool ∧
    relShapeOk n m a b = true

/-- Decided with `smtTypeF`, without translating to Logos (`smtTypeF_eq`). -/
instance (n m a b : Node) : Decidable (ArithRelOk n m a b) :=
  let T := a.smtTypeF
  decidable_of_iff ((T = .Int ∨ T = .Real) ∧ __smtx_typeof_eq T b.smtTypeF = .Bool ∧
      List.Perm (polyOf a) (polyOf b) ∧ __smtx_typeof_eq n.smtTypeF m.smtTypeF = .Bool ∧
      relShapeOk n m a b = true)
    (by simp only [T, ArithRelOk, Node.typeof_eqFormula, Node.smtTypeF_eq])

def PolyEqOk (a b : Node) : Prop :=
  (a.smtTypeF = .Int ∨ a.smtTypeF = .Real) ∧ (Node.eqNode a b).smtTypeF = .Bool ∧
    List.Perm (polyOf a) (polyOf b)

instance (a b : Node) : Decidable (PolyEqOk a b) := by unfold PolyEqOk; infer_instance

end Telos.Arith
