import Telos.Solver.Theory.LemmaProof
import Telos.Solver.Theory.Arith.Nl.NonlinearExtension

/-!
# Certificates of the nonlinear extension's lemmas

A lemma of the nonlinear extension (`Telos/Solver/Theory/Arith/Nl/NonlinearExtension.lean`)
is valid. `prove l` gives an `EqProof` of `(lem, true)` from no assumptions,
by the CPC rule cvc5's proof uses, or by substitution and the rewriter:
- `ARITH_NL_SIGN`, `(=> (= v 0) (= m 0))`: under the assumption, congruence
  substitutes `0` for `v` in `m`, and the rewriter makes the product `0`
  (cvc5's `MACRO_SR_PRED_INTRO`), then `scope`;
- `ARITH_NL_SIGN`, `(=> antec (r m 0))`: `arith_mult_sign`;
- `ARITH_NL_TANGENT_PLANE`: `arith_mult_tangent`;
- `ARITH_NL_INFER_BOUNDS_NT`: `arith_mult_pos` or `arith_mult_neg` on the
  bound as the check states it, related to the lemma by their normal forms
  (cvc5's `MACRO_SR_PRED_TRANSFORM`);
- `ARITH_NL_FACTOR`: the skolem's definition by `skolem_intro`; the factoring
  lemma by substituting the definition, after which its normal form is `true`
  or a literal and its complement;
- `ARITH_NL_FLATTEN_MON`, `EXTT_SIMPLIFY`: under the assumptions, congruence
  substitutes the equalities (to a fixed point), and the two sides have the
  same rewrite;
- the splits, `(or eq (not eq))`: `split`.

- `ARITH_NL_COMPARISON` uses the templates `arith-abs-eq`, `arith-abs-int-gt`
  and `arith-abs-real-gt` to relate the solver's literals to comparisons
  of absolute values. Under the explanation, `EqProof.multAbs` multiplies
  the comparisons with their multiplicities. For a strict conclusion,
  each equality also needs a proof that its left factor is nonzero.
  Rewriting relates the products to the requested conclusion. Printing
  the proof emits `arith_mult_abs_comparison` and closes the scope.

Every proof is checked when it is made (`EqProof.check`); a lemma whose proof
does not check has none.
-/

namespace Telos.Solver.Arith.Nl.LemmaProof

open Arith.Nl

/-- A proof of `(t, t')` that replaces, below `t`, each leaf `x` with a proof
`(x, s)` in `σ` by `s` (by congruence), with `t'`; `none` if nothing
changes. -/
partial def substProof (σ : Node → Option EqProof × Option Node) (t : Node) : Option (EqProof × Node) :=
  match σ t with
  | (some p, some s) => some (p, s)
  | _ =>
    match t with
    | .app op cs =>
      if !op.eoShape.substCongruent then none else
      let rs := cs.map (substProof σ)
      if rs.all Option.isNone then none
      else
        let args := rs.map (·.map (·.1))
        let cs' := (cs.zip rs).map fun (c, r) => (r.map (·.2)).getD c
        some (.congAt t args, .app op cs')
    | _ => none

/-- The assumptions of a lemma `(=> h F)` as proofs: a conjunction's
conjuncts, or `h` itself, each giving what it gives as an assumption. -/
def assumptions (h : Node) : Array (Node × EqProof) :=
  match h with
  | .app (.kind .AND) ls => ls.mapIdx fun i l => (l, .fromTrue (.andElim i (.assume 0)))
  | l => #[(l, .assume 0)]

/-- The substitution of the equalities `(= x s)` among the assumptions. -/
def eqSubst (as : Array (Node × EqProof)) (t : Node) : Option EqProof × Option Node :=
  match as.find? fun (l, _) => match l with
      | .app (.kind .EQUAL) #[x, _] => x == t
      | _ => false with
  | some (.app (.kind .EQUAL) #[_, s], p) => (some p, some s)
  | _ => (none, none)

/-- The stages of substituting the assumptions' equalities in `t`, to a fixed
point or `as.size + 1` rounds: for each, a proof of `(t, rewrite tᵢ)` and
`rewrite tᵢ`, for `tᵢ` the term after `i` rounds. (An equality whose right side
contains its left side, such as `(= x (f x))`, has no fixed point.) -/
def stages (as : Array (Node × EqProof)) (t : Node) : Array (EqProof × Node) := Id.run do
  let mut p : Option EqProof := none
  let mut cur := t
  let mut out : Array (EqProof × Node) := #[]
  for _ in [0:as.size + 2] do
    let q : EqProof := .rw cur
    out := out.push (match p with | some p => .trans p q | none => q, Telos.rewrite cur)
    match substProof (eqSubst as) cur with
    | some (q, c') =>
      p := some (match p with | some p => .trans p q | none => q)
      cur := c'
    | none => break
  return out

/-- `(=> h (= a b))`, by substituting the equalities of `h` in both sides and
rewriting them, until two stages of the sides agree. -/
def bySubst (h a b : Node) : Option EqProof := do
  let as := assumptions h
  let sa := stages as a
  let sb := stages as b
  let some (pa, pb) := sa.findSome? fun (pa, ra) =>
      (sb.find? (·.2 == ra)).map fun (pb, _) => (pa, pb) | none
  LemmaProof.implies h (Node.eqNode a b) (.trans pa (.symm pb))

/-! ## Comparisons (`ArithNlCompareProofGenerator`) -/

/-- `addProduct`: the factors of a side of a comparison. -/
partial def addProduct (n : Node) (acc : Array Node) : Array Node :=
  match n with
  | .app (.kind .TO_REAL) #[a] => addProduct a acc
  | _ => if isNlMult n then acc ++ n.getChildren else if valOf n == some 1 then acc else acc.push n

def stripToReal : Node → Node
  | .app (.kind .TO_REAL) #[a] => a
  | n => n

/-- `isDisequalZero`. -/
def isDiseqZero : Node → Option Node
  | .app (.kind .NOT) #[.app (.kind .EQUAL) #[v, z]] => if valOf z == some 0 then some v else none
  | _ => none

/-- Counts of factors. -/
abbrev Counts := Array (Node × Nat)
def cGet (m : Counts) (v : Node) : Nat := ((m.find? (·.1 == v)).map (·.2)).getD 0
def cSet (m : Counts) (v : Node) (k : Nat) : Counts :=
  match m.findIdx? (·.1 == v) with
  | some i => m.set! i (v, k)
  | none => m.push (v, k)
def cAdd (m : Counts) (v : Node) : Counts := cSet m v (cGet m v + 1)

/-- Check the solver's comparison literal against the corresponding RARE template. -/
private def absRewrite (k : Kind) (a b e : Node) : Option EqProof := do
  let r : TRule ← match k with
    | .EQUAL => some .arithAbsEq
    | .GT => some (if isRealTerm a then .arithAbsRealGt else .arithAbsIntGt)
    | _ => none
  let l := MultAbs.absLit (k == .GT) a b
  if h : r.Ok [a, b] l e then some (.ofStatic (.template r [a, b] false) l e h)
  else none

/-- Prove the guard on a magnitude equality, possibly lifting an integer
disequality to the reals. -/
private def nonzeroProof (f : MultAbs.Factor) (deq : Array (Node × EqProof)) : Option EqProof := do
  if f.x.isConst then return .fromTrue (.rw f.nonzero)
  let (v, p) ← deq.find? fun (v, _) => stripToReal v == stripToReal f.x
  if v == f.x then return p
  let q ← LemmaProof.sameCast (Node.eqNode f.x (ArithRed.zeroOf f.x)) (Node.eqNode v (zeroOf v))
  return .trans q p

/-- A premise of `arith_mult_abs_comparison`. -/
inductive CItem where
  /-- An explanation literal `e`, a comparison `(k |a| |b|)`. -/
  | cmp (e : Node) (k : Kind) (a b : Node) (p : EqProof)
  /-- `(= (abs v) (abs v))`. -/
  | refl (v : Node)
  deriving Inhabited

def CItem.kind : CItem → Kind
  | .cmp _ k _ _ _ => k
  | .refl _ => .EQUAL

/-- The proof of a comparison lemma `(=> h conc)`. -/
def proveCompare (cmpLit? : Node → Option (Kind × Node × Node)) (lem : Node) : Option EqProof := do
  let .app (.kind .IMPLIES) #[h, conc] := lem | none
  -- the premises, and the disequalities to zero
  let mut items : Array CItem := #[]
  let mut deq : Array (Node × EqProof) := #[]
  for (e, p) in assumptions h do
    match cmpLit? e with
    | some (k, a, b) => items := items.push (.cmp e k a b p)
    | none =>
      let v ← isDiseqZero e
      deq := deq.push (v, p)
  let (ck, ca, cb) ← cmpLit? conc
  -- (the factors without `to_real`, as the keys of the counts)
  let cprod0 := (addProduct ca #[]).map stripToReal
  let cprod1 := (addProduct cb #[]).map stripToReal
  let mut m0 : Counts := cprod0.foldl cAdd #[]
  let mut m1 : Counts := cprod1.foldl cAdd #[]
  -- cancel the common factors
  let mut mcancel : Counts := #[]
  for (v, c0) in m0 do
    if m1.any (·.1 == v) then
      let n := min c0 (cGet m1 v)
      mcancel := cSet mcancel v n
      m0 := cSet m0 v (c0 - n)
      m1 := cSet m1 v (cGet m1 v - n)
  let mut eexp : Array Nat := #[]
  for it in items do
    let .cmp _ _ a b _ := it | continue
    let e0 := addProduct a #[]
    let e1 := addProduct b #[]
    if e0.isEmpty then
      let x := stripToReal (← e1[0]?)
      let n := cGet m1 x - cGet m0 x
      m1 := cSet m1 x (cGet m1 x - n)
      eexp := eexp.push n
    else if e1.isEmpty then
      let x := stripToReal e0[0]!
      let n := cGet m0 x - cGet m1 x
      m0 := cSet m0 x (cGet m0 x - n)
      eexp := eexp.push n
    else
      let x := stripToReal e0[0]!
      let y := stripToReal e1[0]!
      let n := min (cGet m0 x) (cGet m1 y)
      m0 := cSet m0 x (cGet m0 x - n)
      m1 := cSet m1 y (cGet m1 y - n)
      eexp := eexp.push n
  for (v, c) in mcancel do m0 := cSet m0 v (cGet m0 v + c)
  for (v, c) in m0 do
    if c > 0 then
      items := items.push (.refl (if isRealTerm ca then castToReal v else v))
      eexp := eexp.push c
  -- a strict conclusion: a strict premise first, the others guarded
  if ck == .GT then
    match (List.range items.size).find? fun i => items[i]!.kind == .GT && eexp[i]! > 0 with
    | some i =>
      if i > 0 then
        let t := items[i]!
        items := (items.set! i items[0]!).set! 0 t
        let te := eexp[i]!
        eexp := (eexp.set! i eexp[0]!).set! 0 te
    | none => none
  -- Build a proof under the explanation, reusing each comparison for
  -- all occurrences of the corresponding factors.
  let strict := ck == .GT
  let mut factors := #[]
  let mut qs := #[]
  for i in [0:items.size] do
    let copies := eexp[i]!
    if copies == 0 then continue
    let (f, q) : MultAbs.Factor × EqProof ← match items[i]! with
      | .cmp e k a b p => do
        let r ← absRewrite k a b e
        pure (⟨a, b, k == .GT, copies⟩, .fromTrue (.trans r p))
      | .refl v =>
        let a := MultAbs.mkAbs v
        pure (⟨v, v, false, copies⟩, .cert a a (.refl a))
    factors := factors.push f
    qs := qs.push q
    if f.needsGuard strict then qs := qs.push (← nonzeroProof f deq)
  let plan : MultAbs.Plan := ⟨strict, factors.toList⟩
  let raw := plan.conclusion
  let target := MultAbs.absLit strict ca cb
  let r ← absRewrite ck ca cb conc
  -- The solver and the product rule may order or group the factors differently.
  let scaled := EqProof.trans (.rw target) (.symm (.rw raw))
  let q := EqProof.trans (.symm r) (.trans scaled (.multAbs plan qs.toList))
  LemmaProof.implies h conc q

/-- **A proof of `(lem, true)`** for the lemma `l`. -/
def proveRaw (cmpLit? : Node → Option (Kind × Node × Node)) (l : Lemma) : Option EqProof := do
  match l.info, l.lem with
  | .compare, lem => proveCompare cmpLit? lem
  | .zero v m, .app (.kind .IMPLIES) #[h, conc@(.app (.kind .EQUAL) #[_, z])] =>
    -- `m[v := 0]` rewrites to `0`
    let (p, m') ← substProof (fun t => if t == v then (some (.assume 0), some (zeroOf v)) else (none, none)) m
    if Telos.rewrite m' != z then none
    LemmaProof.implies h conc (.trans p (.rw m'))
  | .sign antec m, lem =>
    if h : ArithMult.signOk antec m lem then
      some (.cert lem Node.mkTrue (.semantic (.arithMultSign antec m) ⟨h, rfl⟩ (.refl _)))
    else none
  | .tangent a b av bv geq, _ =>
    if h : ArithMult.tangentOk a b av bv geq then
      some (.eqTrue (.ofStatic (.arithMultTangent a b av bv geq)
        (ArithMult.tangentLhs a b av bv geq) (ArithMult.tangentRhs a b av bv geq) ⟨rfl, rfl, h⟩))
    else none
  | .bound mult (.app (.kind k) #[x, y]) pos,
      lem@(.app (.kind .IMPLIES) #[.app (.kind .AND) #[_, _], _]) =>
    if h : ArithMult.boundOk pos k mult x y then
      let tmp := ArithMult.bound pos k mult x y
      let p := EqProof.symm (.ofStatic (.arithMultBound pos k mult x y) Node.mkTrue tmp ⟨rfl, rfl, h⟩)
      if lem == tmp then some p else some (.trans (← LemmaProof.sameForm lem tmp) p)
    else none
  | .split eq, _ => LemmaProof.split eq
  | .factorDef, .app (.kind .EQUAL) #[_, sum] => some (.eqTrue (.purify sum))
  | .factor _ k sum, lem =>
    let pk := EqProof.purify sum
    let (p, lem') ← substProof (fun t => if t == k then (some pk, some sum) else (none, none)) lem
    some (.trans p (← LemmaProof.byNormalForm lem'))
  | .flatten, .app (.kind .IMPLIES) #[h, .app (.kind .EQUAL) #[a, b]] => bySubst h a b
  | .extt, .app (.kind .IMPLIES) #[h, .app (.kind .EQUAL) #[a, b]] => bySubst h a b
  | .extt, .app (.kind .EQUAL) #[a, b] =>
    if Telos.rewrite a == Telos.rewrite b then some (.eqTrue (.trans (.rw a) (.symm (.rw b)))) else none
  | _, _ => none

/-- The proof of `l`, if it checks. -/
def prove (cmpLit? : Node → Option (Kind × Node × Node)) (l : Lemma) : Option EqProof := do
  let p ← proveRaw cmpLit? l
  if EqProof.check #[] p == some (l.lem, Node.mkTrue) then some p else none

end Telos.Solver.Arith.Nl.LemmaProof
