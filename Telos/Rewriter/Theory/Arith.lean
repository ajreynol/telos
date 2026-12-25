import Telos.Rewriter.Theory.Common
import Telos.Core.Theory.Arith.PolyNorm
import Telos.Rewriter.Rewriter

/-!
# The arithmetic rewriter

A port of the core of cvc5's `ArithRewriter` (`src/theory/arith/arith_rewriter.cpp`
and `src/theory/arith/rewriter/`): polynomial normalization of `+`, `-`, `*`,
unary `-`, `to_real` and division by a constant, and the normalization of `>=`
and `<=` to `(>= sum c)` or `(not (>= sum c))`.

Normal forms are computed here, by unverified code that follows cvc5's `Sum`
(`addition.cpp`), and each uses a native certificate. Proofs use `arith_poly_norm` for terms,
inequalities by `arith_poly_norm_rel` (with an `arith_poly_norm` premise) and the
RARE rules `arith-elim-leq`, `arith-leq-norm` and `arith-int-geq-tighten`. A
normal form without a native justification is discarded.

Differences from cvc5:

* cvc5 builds mixed Int/Real sums, such as `(+ r x)` with `x : Int`; Logos's typing
  rejects them, so an integer leaf of a real sum keeps its `to_real`
  (`(+ r (to_real x))`, which is also how cvc5 prints that sum).
* Monomials are ordered by node ids (`LeafNodeComparator`'s last case) as
  `NodeOrder` approximates them: the order of first occurrence in the input,
  then that of the terms created later (`Cache.created`, `numberDistributed`),
  and telos's structural term order for those without a number.
* The sides of a division are made real only when both are integers
  (`(/ x y)` is `(/ (to_real x) (to_real y))`), and `to_real` is removed from
  them, for a constant denominator, only when both have it.
-/

namespace Telos.Arith

open Node

/-! ## Terms -/

def isArithTerm (n : Node) : Bool :=
  match n.getKind with
  | .ADD | .SUB | .NEG | .MULT | .DIVISION => true
  | _ => false

/-- The factors of a product, through the products and `to_real`s in it, after
those of `acc` (cvc5's `flatten`). -/
partial def flatFactors (acc : Array Node) : Node → Array Node
  | .app (.kind .MULT) cs => cs.foldl flatFactors acc
  | .app (.kind .TO_REAL) #[a] => flatFactors acc a
  | t => acc.push t

/-- The order `o` with the monomials of a product `n` of sums numbered as cvc5's
`distributeMultiplication` creates them: it multiplies a sum by the next one term
by term, in the order of the sums, and by the factors that are not sums last. -/
def numberDistributed (n : Node) (o : NodeOrder) : NodeOrder := Id.run do
  if o.isStructural || n.getKind != .MULT then return o
  let factors := flatFactors #[] n
  if !factors.any (·.getKind == .ADD) then return o
  let mut o := o
  let mut base := Poly.const 1
  let mut sum := Poly.const 1
  for f in factors do
    if f.getKind == .ADD then
      let mut next : Array (Mono × Rat) := #[]
      for s in sum.sorted o do
        for c in f.getChildren do
          for e in Poly.products [s] (polyOf c) do
            o := create o e.1
            next := next.push e
      sum := Poly.addAll [] next.toList
    else base := base.mul (polyOf f)
  for s in sum.sorted o do
    for e in Poly.products base [s] do o := create o e.1
  return o
where
  create (o : NodeOrder) (m : Mono) : NodeOrder := if m.length < 2 then o else o.extend (monoKey m)

/-- The normal form of an arithmetic term. When `ArithNormOk` holds, the step is
justified statically (`StaticProc.arithNorm`). -/
def normalizeTerm (n : Node) (o : NodeOrder := {}) : Option (Rw n) :=
  let p := Profile.time "strategy: arith normal form" (fun _ => "term") fun _ => polyOf n
  let o := numberDistributed n o
  let m := p.toNode (isReal n) o
  if m == n then none
  else if h : Profile.time "static: side conditions" (fun _ => "arith_poly_norm")
      (fun _ => decide (ArithNormOk n p m)) = true then
    -- (`k` is given: otherwise it is `arithNorm n o`, computed again)
    some ⟨m, .static (k := m) (.arithNorm o) ⟨rfl, of_decide_eq_true h⟩ (.refl m)⟩
  else none

/-- `(to_real c)` for a constant `c`: the real constant, by `evaluate`. -/
def rewriteToReal (n : Node) : Option (Rw n) :=
  match n.getChildren with
  | #[.const _] => byEvaluate n
  | _ => none

/-! ## Other operators -/

def intConst? : Node → Option Int
  | .const (.integer i) => some i
  | _ => none

/-- cvc5's `rewriteIntsDivMod`: `div` and `mod` by a nonzero constant are total. -/
def rewriteIntsDivMod (n : Node) : Option (Rw n) :=
  match n.getKind, n.getChildren with
  | .INTS_DIVISION, #[_, .const (.integer d)] =>
    if d == 0 then none else byRule "arith-int-div-total" n
  | .INTS_MODULUS, #[_, .const (.integer d)] =>
    if d == 0 then none else byRule "arith-int-mod-total" n
  | _, _ => none

/-- cvc5's `rewriteIntsDivModTotal`. -/
def rewriteIntsDivModTotal (n : Node) : Option (Rw n) :=
  let isDiv := n.getKind == .INTS_DIVISION_TOTAL
  let name (s : String) := (if isDiv then "arith-int-div-total-" else "arith-int-mod-total-") ++ s
  match n.getChildren with
  | #[t, d] =>
    if intConst? t == some 0 && intConst? d != some 0 then byRule (name "zero-num") n else
    match intConst? d with
    | some 0 => byRule (name "zero") n
    | some 1 => byRule (name "one") n
    | some k =>
      if k < 0 then
        -- `(div_total t (- k))` and `(mod_total t (- k))`, with `(- k)` evaluated.
        (byRule (name "neg") n).bind fun r => r.next? fun m =>
          if isDiv then Rw.congrArg m 0 fun g => Rw.congrArg g 1 byEvaluate
          else Rw.congrArg m 1 byEvaluate
      else if t.isConst then byEvaluate n
      else if !isDiv then
        match t.getKind with
        | .INTS_MODULUS_TOTAL =>
          if t.getChildren[1]? == some d then byRule "arith-mod-over-mod-1" n else none
        | .ADD => byRule "arith-mod-over-mod" n
        | .MULT => byRule "arith-mod-over-mod-mult" n
        | _ => none
      else divOverMod n t d
    | none => if isDiv then divOverMod n t d else none
  | _ => none
where
  /-- `(div_total (mod_total x d) d)` is `0`, for any `d`. -/
  divOverMod (n t d : Node) : Option (Rw n) :=
    if t.getKind == .INTS_MODULUS_TOTAL && t.getChildren[1]? == some d then
      byRule "arith-int-div-total-over-mod" n
    else none

/-- cvc5's `rewriteAbs`, `rewriteExtIntegerOp` and constant division: evaluate
constants; `(to_int (to_real x))` is `x` and `(is_int (to_real x))` is `true`
(cvc5 goes through `(is_int x)`, which Logos's typing rejects). -/
def rewriteOther (n : Node) : Option (Rw n) :=
  match n.getKind, n.getChildren with
  | .ABS, #[.const _] | .TO_INTEGER, #[.const _] | .IS_INTEGER, #[.const _] => byEvaluate n
  -- cvc5's `rewriteExtIntegerOp`, for constants (the rest is not ported).
  | .POW2, #[.const _] | .INTS_LOG2, #[.const _] | .INTS_ISPOW2, #[.const _] => byEvaluate n
  | .TO_INTEGER, #[.app (.kind .TO_REAL) _] => byRule "arith-to-int-elim-to-real" n
  | .IS_INTEGER, #[.app (.kind .TO_REAL) _] => byRule "arith-is-int-elim-to-real" n
  -- cvc5's `postRewriteAtom`: `((_ divisible k) t)` is `(= (mod t k) 0)`
  -- (which gives cvc5's results for a constant `t` and for `k = 1`)
  | .DIVISIBLE, #[_, _] => byRule "arith-divisible-elim" n
  | .DIVISION_TOTAL, #[_, .const (.rational 0)] => byRule "arith-div-total-zero-real" n
  | .DIVISION_TOTAL, #[_, .const (.integer 0)] => byRule "arith-div-total-zero-int" n
  | _, _ => none

/-- cvc5's `rewriteDiv`, for the sides of a division (and of `/_total`), in
cvc5 PR #13170's normal form: a division that remains has real arguments.
Integer sides are made real: `(/ x y)` and `(/ x 0)` are
`(/ (to_real x) (to_real y))` and `(/ (to_real x) (to_real 0))`, by
`arith-div-int-to-real` (resp. `arith-div-total-int-to-real`), and an integer
constant numerator is then evaluated, `(/ 1 y)` being `(/ 1.0 (to_real y))`
(the `(to_real 0)` is evaluated when the children are rewritten again). A
division by a non-zero constant becomes a product (`normalizeTerm`); for
`(/ (to_real x) (to_real 2))` the `to_real`s are first removed, by the same
rules read right to left, as cvc5's `removeToReal` does, so that it is
`(* 1/2 (to_real x))`. A division with one real and one integer side is not
well typed in Logos. -/
def rewriteDivToReal (n : Node) : Option (Rw n) :=
  let rule := if n.getKind == .DIVISION then TRule.arithDivIntToReal else .arithDivTotalIntToReal
  let isZero (y : Node) : Bool := y == .const (.integer 0)
  match n.getChildren with
  | #[.app (.kind .TO_REAL) #[x], .app (.kind .TO_REAL) #[y]] =>
    if y.isConst && !isZero y then
      byTemplateRev rule [x, y] n
    else none
  | #[x, y] =>
    if isInt x && isInt y && (!y.isConst || (isZero y && n.getKind == .DIVISION)) then
      (byTemplate rule [x, y] n).bind fun r =>
        if x.isConst then r.next? fun t => Rw.congrArg t 0 byEvaluate else some r
    else none
  | _ => none

/-! ## Inequalities -/

/-- `(= (* cx (- a b)) (* cy (- s c)))`, the premise of `arith_poly_norm_rel`. -/
def scaledEq (real : Bool) (cx cy : Rat) (x y : Node) : Node :=
  eqNode (mkNode .MULT #[constNode real cx, x]) (mkNode .MULT #[constNode real cy, y])

/-- `(r a b) = (r s c)` by `arith_poly_norm_rel`, where `cy (s - c) = cx (a - b)`
with `cx, cy > 0`. `x` and `y` are `(- a b)` and `(- s c)`, either wrapped in
`to_real` to give them the same type. -/
def polyNormRel (n : Node) (cx cy : Rat) (x y : Node) (target : Node) : Option (Rw n) :=
  let real := isReal x
  let a := scaledNode real cx x
  let b := scaledNode real cy y
  -- The premise `(= a b)` is justified statically when `ArithRelOk` holds.
  if h : Profile.time "static: side conditions" (fun _ => "arith_poly_norm_rel")
      (fun _ => decide (ArithRelCheck n target a b)) = true then
    some ⟨target, .static (.arithRel a b) (of_decide_eq_true h).ok (.refl _)⟩
  else none

def toReal (t : Node) : Node := if isInt t then mkNode .TO_REAL #[t] else t

/-- `(>= a b) = (>= l r)` like `polyNormRel`, for a bound made from the polynomial
of `x`, which is `(- a b)` (or that under `to_real`): `y`, which is `(- l r)`
likewise, has the value of that polynomial times `μ = cx / cy` by construction
(`ScaledDiff`). So no polynomial is computed: only the types and the
coefficients are checked. -/
def scaledGeq {a b l r x y : Node} {o : NodeOrder} {p : Poly} {μ : Rat} (cx cy : Rat)
    (hp : p = polyOf x) (h : ScaledDiff o p μ y) (hx : isDiffOf x a b = true) (hy : isDiffOf y l r = true) :
    Option (Rw (mkNode .GEQ #[a, b])) :=
  let real := isReal x
  let target := mkNode .GEQ #[l, r]
  let u := scaledNode real cx x
  let v := scaledNode real cy y
  if hc : (real || cx.isInt && cy.isInt) = true ∧ cx = cy * μ ∧
      relCoeffsOk .GEQ (constNode real cx) (constNode real cy) = true ∧
      sameArithSort u v = true ∧ (eqNode (mkNode .GEQ #[a, b]) target).checkedBool = true then
    some ⟨target, .static (.arithRel u v) (show ArithRelOk _ target u v from
      ⟨⟨hc.2.2.2.1, .scaled rfl rfl hc.1 hc.2.1 (hp ▸ h)⟩, hc.2.2.2.2, relShapeOk_geq hx hy hc.2.2.1⟩) (.refl _)⟩
  else none

theorem polyOf_toReal (t : Node) : polyOf (toReal t) = polyOf t := by
  unfold toReal
  split
  · simp [mkNode, polyOf]
  · rfl

theorem isDiffOf_sub (a b : Node) : isDiffOf (mkNode .SUB #[a, b]) a b = true := by simp [isDiffOf, mkNode]

theorem isDiffOf_to_real (a b : Node) : isDiffOf (mkNode .TO_REAL #[mkNode .SUB #[a, b]]) a b = true := by
  simp [isDiffOf, mkNode]

theorem isDiffOf_toReal (a b : Node) : isDiffOf (toReal (mkNode .SUB #[a, b])) a b = true := by
  unfold toReal
  split
  · exact isDiffOf_to_real a b
  · exact isDiffOf_sub a b

/-- `(>= c s) = (<= s c) = (not (>= s (+ c 1))) = (not (>= s c+1))`, for an
integer `s` and an integer `c`. -/
def negTail (s : Node) (c : Rat) (t : Node) : Option (Rw t) := do
  let cN := constNode false c
  let r ← byTemplateRev .arithElimLeq [s, cN] t
  let r ← r.next? (byRule "arith-leq-norm")
  r.next? fun t => Rw.congrArg t 0 fun g => Rw.congrArg g 1 byEvaluate

/-- `scaledGeq` for a bound `(>= l r)` between integers: when `a` and `b` are real,
the difference of `l` and `r` is made real. -/
def scaledGeqInt {a b l r : Node} {o : NodeOrder} {p : Poly} {μ : Rat} (cx cy : Rat)
    (hp : p = polyOf (mkNode .SUB #[a, b])) (h : ScaledDiff o p μ (mkNode .SUB #[l, r])) :
    Option (Rw (mkNode .GEQ #[a, b])) :=
  if isReal a then scaledGeq cx cy hp h.toReal (isDiffOf_sub a b) (isDiffOf_to_real l r)
  else scaledGeq cx cy hp h (isDiffOf_sub a b) (isDiffOf_sub l r)

/-- Rewrite `(>= a b)` to cvc5's normal form (`buildIntegerInequality`,
`buildRealInequality`). -/
def normalizeGeq (a b : Node) (o : NodeOrder := {}) : Option (Rw (mkNode .GEQ #[a, b])) := do
  let x := mkNode .SUB #[a, b]
  let ⟨sum, hsum⟩ : { p : Poly // p = polyOf x } :=
    ⟨Profile.time "strategy: arith normal form" (fun _ => "inequality") fun _ =>
      (polyOf a).add ((polyOf b).scale (-1)), by simp [x, mkNode, polyOf, Profile.time]⟩
  let terms := sum.removeConstant
  if terms.isEmpty then
    -- `a - b` is a constant `k`: (>= a b) = (>= 0 (- k)), then evaluate.
    let real := isReal a || !sum.isIntegral
    let zero := constNode real 0
    let cN := constNode real (-sum.constant)
    let r ← polyNormRel (mkNode .GEQ #[a, b]) 1 1 x (mkNode .SUB #[zero, cN]) (mkNode .GEQ #[zero, cN])
    r.next? byEvaluate
  else if sum.isIntegral then
    -- cvc5's normalizeGCDLCM, following the sign of the leading coefficient.
    let lc ← sum.leadingCoeff? o
    let den : Nat := terms.foldl (fun acc (_, c) => Nat.lcm acc c.den) 1
    let num : Nat := terms.foldl (fun acc (_, c) => Nat.gcd acc c.num.natAbs) 0
    let μ : Rat := (den : Rat) / (num : Rat)
    if lc < 0 then
      -- `s - c` is `- μ (a - b)`
      let p := sum.scale (-μ)
      let s := p.removeConstant.toNode false o
      let c := -p.constant
      if h : (p.removeConstant.all (·.2.isInt) && c.isInt) = true then
        -- (>= a b) = (>= c s), then `negTail`
        let r ← scaledGeqInt (l := constNode false c) (r := s) (o := o) (μ := μ) μ.num μ.den hsum
          (.flip (.node (Bool.and_eq_true_iff.1 h).1) (Bool.and_eq_true_iff.1 h).2)
        r.next? (negTail s c)
      else
        -- (>= a b) = (>= (- s) ⌈- c⌉) = (>= ⌊c⌋ s), then `negTail`
        let r ← tighten a b sum hsum μ o
        let ns := (sum.scale μ).removeConstant.toNode false o
        let k := constNode false (-c).ceil
        let fc := constNode false c.floor
        r.next? fun t => do
          let r ← polyNormRel t 1 1 (mkNode .SUB #[ns, k]) (mkNode .SUB #[fc, s]) (mkNode .GEQ #[fc, s])
          r.next? (negTail s c.floor)
    else
      -- `s - c` is `μ (a - b)`
      let p := sum.scale μ
      let c := -p.constant
      if h : (p.removeConstant.all (·.2.isInt) && c.isInt) = true then
        -- (>= a b) = (>= s c)
        scaledGeqInt (l := p.removeConstant.toNode false o) (r := constNode false c) (o := o) (μ := μ) μ.num μ.den
          hsum (.sub (.node (Bool.and_eq_true_iff.1 h).1) (Bool.and_eq_true_iff.1 h).2)
      else tighten a b sum hsum μ o
  else
    -- cvc5's normalizeLCoeffAbsOne: divide by the absolute value of the leading
    -- coefficient.
    let lc := (sum.leadingCoeff? o).getD 1
    let l := if lc < 0 then -lc else lc
    let p := sum.scale (1 / l)
    scaledGeq (l := p.removeConstant.toNode true o) (r := constNode true (-p.constant)) (o := o) (μ := 1 / l)
      l.den l.num hsum (.sub (.node rfl) rfl) (isDiffOf_sub a b) (isDiffOf_sub _ _)
where
  /-- `(>= a b) = (>= (to_real s) c) = (>= s ⌈c⌉)`, where `s - c` is `μ (a - b)`. -/
  tighten (a b : Node) (sum : Poly) (hsum : sum = polyOf (mkNode .SUB #[a, b])) (μ : Rat) (o : NodeOrder) :
      Option (Rw (mkNode .GEQ #[a, b])) := do
    let p := sum.scale μ
    if h : p.removeConstant.all (·.2.isInt) = true then
      let r ← scaledGeq (l := mkNode .TO_REAL #[p.removeConstant.toNode false o]) (r := constNode true (-p.constant))
        (o := o) (μ := μ) μ.num μ.den (hsum.trans (polyOf_toReal _).symm) (.sub (.toReal h) rfl)
        (isDiffOf_toReal a b) (isDiffOf_sub _ _)
      r.next? (byRule "arith-int-geq-tighten")
    else none

/-- cvc5's `postRewriteAtom` for an equality of arithmetic terms: `true` for
equal sides, and the value of an equality of constants. -/
def rewriteEq (n : Node) (o : NodeOrder := {}) : Option (Rw n) :=
  match n.getChildren with
  | #[a, b] =>
    if !(isInt a || isReal a) then none
    else if a == b then byRule "eq-refl" n
    else if a.isConst && b.isConst then byEvaluate n
    else normalizeEq n a b o
  | _ => none
where
  /-- cvc5's `normalizeEquality`, of which the arithmetic rewriter keeps only a
  constant result, or else the orientation: since cvc5 PR #12833, the rewritten
  form of `(= a b)` is one of `true`, `false`, `(= a b)` and `(= b a)`, so that
  rewriting preserves the terms of an equality (for theory combination). The
  full normalization (solving for a term) is cvc5's `ppStaticRewrite` and
  extended rewriter, not its rewriter. -/
  normalizeEq (n a b : Node) (o : NodeOrder) : Option (Rw n) := do
    let sum := Profile.time "strategy: arith normal form" (fun _ => "equality") fun _ =>
      (polyOf a).add ((polyOf b).scale (-1))
    let terms := sum.removeConstant
    let real := isReal a
    let x := mkNode .SUB #[a, b]
    if terms.isEmpty then
      -- `a - b` is a constant `k`: (= a b) = (= 0 (- k)), then evaluate.
      let zero := constNode real 0
      let cN := constNode real (-sum.constant)
      let r ← polyNormRel n 1 1 x (mkNode .SUB #[zero, cN]) (mkNode .EQUAL #[zero, cN])
      r.next? byEvaluate
    else if sum.isIntegral then
      let den : Nat := terms.foldl (fun acc (_, c) => Nat.lcm acc c.den) 1
      let num : Nat := terms.foldl (fun acc (_, c) => Nat.gcd acc c.num.natAbs) 0
      let μ : Rat := (den : Rat) / (num : Rat)
      let scaled := sum.scale μ
      let c := -scaled.constant
      if !c.isInt then
        -- No integer solution: (= a b) = (= (to_real s) c) = false.
        let s := scaled.removeConstant.toNode false o
        let sR := mkNode .TO_REAL #[s]
        let cN := constNode true c
        let r ← polyNormRel n μ.num μ.den (toReal x) (mkNode .SUB #[sR, cN]) (mkNode .EQUAL #[sR, cN])
        r.next? (byRule "arith-int-eq-conflict")
      else
        -- Orient by the sign of the coefficient of least absolute value.
        let m := (scaled.removeConstant.sorted o).foldl (fun best (mono, d) =>
          match best with
          | some (_, e) => if (if d < 0 then -d else d) < (if e < 0 then -e else e)
              then some (mono, d) else best
          | none => some (mono, d)) none
        if (m.map (fun (_, d) => decide (d < 0))).getD false then byRule "eq-symm" n else none
    else
      -- Orient by the sign of the leading coefficient.
      if ((sum.leadingCoeff? o).map (fun d => decide (d < 0))).getD false then byRule "eq-symm" n
      else none

/-- cvc5's `ensureReal`: an integer term as a real one (a constant as a real
constant, anything else under `to_real`). -/
def ensureReal (t : Node) : Node :=
  match t with
  | .const (.integer i) => .const (.rational i)
  | t => toReal t

/-- cvc5's `normalizeEquality` in full (`ArithRewriter::rewriteEqualityExt`), which
the rewriter does not apply (`rewriteEq` keeps only constants and orientation)
but `ppStaticRewrite` does: an equality of integers is solved for its term of
least absolute coefficient, after making the coefficients coprime integers
(`buildIntegerEquality`); one of reals for its leading term, with coefficient
`1` (`buildRealEquality`). Both sides are made real when the equality is between
reals. Certified by `arith_poly_norm_rel`, and by `rewriteEq` when the result is
a constant. -/
def normalizeEquality (n : Node) (o : NodeOrder := {}) : Option (Rw n) := do
  let o := o.extend n
  let #[a, b] := n.getChildren | none
  if n.getKind != .EQUAL || !(isInt a || isReal a) then none
  let sum := (polyOf a).add ((polyOf b).scale (-1))
  let terms := sum.removeConstant.sorted o
  let real := isReal a
  let x := mkNode .SUB #[a, b]
  if a == b || (a.isConst && b.isConst) || terms.isEmpty then return ← rewriteEq n o
  let target? : Option (Node × Rat × Rat) :=
    if sum.isIntegral then
      let den : Nat := terms.foldl (fun acc (_, c) => Nat.lcm acc c.den) 1
      let num : Nat := terms.foldl (fun acc (_, c) => Nat.gcd acc c.num.natAbs) 0
      let μ : Rat := (den : Rat) / (num : Rat)
      let scaled := sum.scale μ
      if !(scaled.constant).isInt then none  -- no integer solution: `rewriteEq`
      else
        let abs (d : Rat) : Rat := if d < 0 then -d else d
        let m? := (scaled.removeConstant.sorted o).foldl (fun best (mono, d) =>
          match best with
          | some (_, e) => if abs d < abs e then some (mono, d) else best
          | none => some (mono, d)) none
        m?.map fun (m, c) =>
          let rest : Poly := scaled.filter (·.1 != m)
          -- `c m + rest = μ (a - b)`: `-c m = rest` for `c < 0`, else `c m = -rest`
          let (l, r, cx) := if c < 0 then (termNode false (m, -c) o, rest.toNode false o, -(den : Rat))
            else (termNode false (m, c) o, (Poly.scale rest (-1)).toNode false o, (den : Rat))
          let (l, r) := if real then (ensureReal l, ensureReal r) else (l, r)
          (mkNode .EQUAL #[l, r], cx, (num : Rat))
    else
      (terms.head?).map fun (m, c) =>
        -- `c m + rest = a - b`: `m = -rest / c`
        let rest : Poly := Poly.scale (sum.filter (·.1 != m)) (-1 / c)
        (mkNode .EQUAL #[termNode true (m, 1) o, rest.toNode true o], 1, c)
  match target? with
  | none => rewriteEq n o
  | some (t, cx, cy) =>
    if t == n then none
    else
      let #[l, r] := t.getChildren | none
      polyNormRel n cx cy x (mkNode .SUB #[l, r]) t

/-- cvc5's `postRewriteAtom` for `>=` and `<=`. -/
def rewriteIneq (n : Node) (o : NodeOrder := {}) : Option (Rw n) :=
  match n with
  | .app (.kind .GEQ) #[a, b] => finish (normalizeGeq a b o)
  | .app (.kind .LEQ) #[a, b] =>
    (byRule "arith-elim-leq" (.app (.kind .LEQ) #[a, b])).bind fun r => (r.next? fun t =>
      match t with
      | .app (.kind .GEQ) #[a, b] => normalizeGeq a b o
      | _ => none) |> finish
  | _ => none
where
  /-- Evaluate a comparison of constants, and drop a rewrite that changes
  nothing. -/
  finish {n : Node} (r : Option (Rw n)) : Option (Rw n) :=
    r.map fun r => r.next fun t =>
      match t.getKind, t.getChildren with
      | .GEQ, #[.const _, .const _] => byEvaluate t
      | .NOT, #[.app (.kind .GEQ) #[.const _, .const _]] =>
        (byEvaluate t)
      | _, _ => none

/-! ## The rewriter -/

def isZero : Node → Bool
  | .const (.integer i) => i == 0
  | .const (.rational q) => q == 0
  | _ => false

def preRewrite (n : Node) : RewriteResponse n :=
  let r : Option (Rw n) := match n.getKind with
    | .GT => byRule "arith-elim-gt" n
    | .LT => byRule "arith-elim-lt" n
    -- cvc5's `rewriteDiv` also runs before the children are rewritten, so
    -- `(/ (to_real x) (to_real 2))` is `(/ x 2)`; by `0` it is left real.
    | .DIVISION | .DIVISION_TOTAL =>
      match n.getChildren with
      | #[.app (.kind .TO_REAL) #[_], .app (.kind .TO_REAL) #[_]] => rewriteDivToReal n
      | _ => none
    -- cvc5's `preRewriteMult`: a product with a zero factor, whose other factors
    -- are then not visited (so their products get no node ids here)
    | .MULT => if n.getChildren.any isZero then normalizeTerm n else none
    | _ => none
  match r with
  | some ⟨m, h⟩ => ⟨.REWRITE_DONE, m, h⟩
  | none => .done n

def postRewrite (n : Node) (o : NodeOrder := {}) : RewriteResponse n :=
  -- (the nodes of `n` the order does not have were created by the rewrites
  -- that built `n`, in the order of their occurrence)
  let o := o.extend n
  -- Rewrites to other operators are rewritten again from the start, as cvc5's
  -- `returnRewrite` does (`REWRITE_AGAIN_FULL`).
  let r : Option (RewriteStatus × Rw n) :=
    if isArithTerm n then
      match (.REWRITE_AGAIN_FULL, ·) <$> (if n.getKind == .DIVISION then rewriteDivToReal n else none) with
      | some r => some r
      | none => (.REWRITE_DONE, ·) <$> normalizeTerm n o
    else match n.getKind with
      | .TO_REAL => (.REWRITE_DONE, ·) <$> rewriteToReal n
      | .GEQ | .LEQ => (.REWRITE_DONE, ·) <$> rewriteIneq n o
      | .EQUAL => (.REWRITE_DONE, ·) <$> rewriteEq n o
      | .INTS_DIVISION | .INTS_MODULUS => (.REWRITE_AGAIN_FULL, ·) <$> rewriteIntsDivMod n
      | .INTS_DIVISION_TOTAL | .INTS_MODULUS_TOTAL =>
        (.REWRITE_AGAIN_FULL, ·) <$> rewriteIntsDivModTotal n
      | .DIVISION_TOTAL =>
        (.REWRITE_AGAIN_FULL, ·) <$> (rewriteDivToReal n).orElse fun _ => rewriteOther n
      | _ => (.REWRITE_AGAIN_FULL, ·) <$> rewriteOther n
  match r with
  | some (st, ⟨m, h⟩) => if m == n then .done n else ⟨st, m, h⟩
  | none => .done n

end Telos.Arith

namespace Telos

/-- The arithmetic rewriter, with the monomials of sums in the order `o`
(cvc5's node ids, `NodeOrder`). -/
def TheoryRewriter.arith (o : NodeOrder := {}) : TheoryRewriter where
  preRewrite := Arith.preRewrite
  postRewrite := fun n => Arith.postRewrite n o

end Telos
