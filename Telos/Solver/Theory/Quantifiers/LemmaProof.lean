import Telos.Solver.Theory.LemmaProof
import Telos.Solver.Theory.Quantifiers.State
import Telos.Solver.Theory.Quantifiers.AlphaEquivalence

/-!
# Certificates of the quantifier lemmas

The lemmas of the quantifiers engine (`Telos/Solver/Theory/Quantifiers/QuantifiersEngine.lean`)
are valid. `prove l` gives an `EqProof` of `(l.lem, true)` from no assumptions:
- an instance `(=> q body)`, `body` the body of `q` with its variables replaced
  by the terms: under `q`, `instantiate` with the terms, then `scope`; then
  the rewrite of the lemma (`LemmaProof.forFormula`);
- a skolemization `(=> (not q) (not body[k]))` for the skolems
  `(@quantifiers_skolemize q i)`: under `(not q)`, `skolemize`, then `scope`;
- dynamic datatype splitting: move the variable first by
  `quant_var_reordering`, then apply `quant-dt-split`;
- a purification `(= k t)` of a ground term of a trigger
  (`QUANTIFIERS_GT_PURIFY`): `skolem_intro`;
- the congruence of two terms the equality engine has disequal
  (`QUANTIFIERS_TDB_DEQ_CONG`): under the equalities of their arguments,
  congruence on nodes (`EqProof.implies`, `EqProof.congAt`);
- an alpha-equivalence `(= q' q)` (`QUANTIFIERS_REDUCE_ALPHA_EQ`): `refl` when
  the two have the same CPC term (they differ in their annotations), else
  `alpha_equiv` of each to its canonical variables, then the order of the
  children of commutative operators by congruence (`aci_norm`, `eq-symm`,
  `arith_poly_norm`, ...) and that of the variables by `quant_var_reordering`
  (`alphaProof`).

Instantiation, skolemization and alpha-equivalence check simultaneous
substitution on nodes. Proof printing expands the certificates into CPC steps.

cvc5 proves these lemmas as its quantifiers engine sends them, with proofs on;
these certificates are telos's own, by the same CPC rules.
-/

namespace Telos.Solver.Quantifiers.LemmaProof

open QuantRewrite (dropPatterns)

/-! ## Alpha-equivalence -/

/-- `n` with the children of its commutative operators sorted, for `n` with
canonical variables. -/
partial def sortComm (n : Node) : Node :=
  match n with
  | .app op cs =>
    let ds := cs.map sortComm
    match op with
    | .kind k => if Quantifiers.isCommKind k then .app op (ds.qsort (Quantifiers.termOrder Node.lt)) else .app op ds
    | _ => .app op ds
  | n => n

/-- A change in the order of the children of a commutative operator. -/
private def permute (n m : Node) (op : Op) (cs : Array Node) : Option (Rw n) :=
  let swap (t : TRule) : Option (Rw n) :=
    if h : t.Ok cs.toList n m then some ⟨m, .static (.template t cs.toList false) h (.refl m)⟩
    else none
  match op with
  | .kind .AND | .kind .OR | .kind .BITVECTOR_AND | .kind .BITVECTOR_OR | .kind .BITVECTOR_XOR =>
    if h : Aci.check n m then some ⟨m, .static .aci h (.refl m)⟩ else none
  | .kind .EQUAL => swap .eqSymm
  | .kind .XOR => swap .boolXorComm
  | .kind .SET_UNION => swap .setsUnionComm
  | .kind .SET_INTER => swap .setsInterComm
  | .kind .ADD | .kind .MULT =>
    if h : Arith.PolyEqOk n m then some ⟨m, .static .arithPoly h (.refl m)⟩ else none
  | .kind .BITVECTOR_ADD | .kind .BITVECTOR_MULT =>
    if h : BvAddSolve.permutationOk n m then some ⟨m, .semantic .bvPermute h (.refl m)⟩ else none
  | _ => none

/-- Pair children by their sorted forms, consuming each occurrence once. -/
private def align (cs ds : Array Node) : Option (Array Node) := do
  let mut mid := #[]
  let mut rest := cs.toList.map fun c => (c, sortComm c)
  for d in ds do
    let s := sortComm d
    let i ← rest.findIdx? (·.2 == s)
    mid := mid.push rest[i]!.1
    rest := rest.eraseIdx i
  return mid

/-- First permute the children into matching positions, then rewrite each pair
by congruence. For a quantifier only the body is a congruence argument. -/
partial def sameSorted (a b : Node) : Option (Rw a) := do
  if a == b then return .id a
  let .app op cs := a | none
  let .app op' ds := b | none
  guard (op == op' && cs.size == ds.size)
  let comm := match op with
    | .kind k => Quantifiers.isCommKind k
    | _ => false
  let mid ← if comm then align cs ds else some cs
  let r ← if mid == cs then some (Rw.id a) else permute a (.app op mid) op cs
  if r.1 == b then return r
  let targets := match op with
    | .kind k => if k.isQuantifier then ds.toList.drop 1 |>.take 1 else ds.toList
    | _ => ds.toList
  let step (x : Node) : StateT (List Node) Option (Rw x) := fun
    | [] => none
    | y :: ys => do return (← sameSorted x y, ys)
  let (s, []) ← (rewriteChildren step r.1).run targets | none
  guard (s.1 == b)
  return r.trans s

private def strip (n : Node) : Option (Rw n) :=
  let m := dropPatterns n
  if m == n then some (.id n) else byQuantRewrite .patterns n m

private def join {q' q : Node} (a : Rw q') (b : Rw q) : EqProof :=
  if a.1 == q then .ofRw a else .trans (.ofRw a) (.symm (.ofRw b))

/-- Rename both formulas to fresh canonical variables, align the bodies, then
reorder the outer declarations. The input rewrites remove patterns. -/
private def renameAndAlign {q' q : Node} (lhs : Rw q') (rhs : Rw q) : Option EqProof := do
  let .app (.kind .FORALL) #[vs', body'] := lhs.1 | none
  let .app (.kind .FORALL) #[vs, body] := rhs.1 | none
  let canon (b decls : Node) : List (Key × Node) :=
    -- Match the database's numbering of the body, then name any unused binders.
    let visit := Quantifiers.canonical Node.lt b *> Quantifiers.canonical Node.lt decls
    let m := (visit.run ({}, {})).2.1
    m.toList.filter fun (k, _) => k.node matches .boundVar ..
  let left := canon body' vs'
  let right := canon body vs
  -- Canonical indices start at zero for each type. Choose a single sequence
  -- of fresh names for the certificate so mixed-type binders print distinctly.
  let vars := (left.map Prod.snd ++ right.map Prod.snd).eraseDups.toArray.qsort Node.lt
  let occupied := (q'.vars ++ q.vars).filterMap fun
    | .boundVar name _ | .var name _ => some name
    | _ => none
  let mut i := 0
  let mut fresh : Std.HashMap Key Node := {}
  for v in vars do
    let .boundVar _ T := v | continue
    while occupied.contains s!"@canon_{i}" do i := i + 1
    fresh := fresh.insert ⟨v⟩ (Quantifiers.canonVar T i)
    i := i + 1
  let rename (r : Node) (bindings : List (Key × Node)) : Option (Rw r) := do
    let pairs := bindings.toArray.qsort fun a b => Node.lt a.1.node b.1.node
    let vs := pairs.toList.map (·.1.node)
    let ts := pairs.toList.map fun (_, v) => fresh.getD ⟨v⟩ v
    match hr : QuantLemma.alpha? r vs ts with
    | some m =>
      if ht : (Node.eqNode r m).smtTypeF = .Bool then
        some ⟨m, .static (.quantAlpha vs ts) ⟨hr, ht⟩ (.refl m)⟩
      else none
    | none => none
  let a := lhs.trans (← rename lhs.1 left)
  let b := rhs.trans (← rename rhs.1 right)
  let .app op #[vs, _] := a.1 | none
  let .app _ #[_, target] := b.1 | none
  let bodies ← sameSorted a.1 (.app op #[vs, target])
  let aligned := a.trans bodies
  let r ← if aligned.1 == b.1 then some aligned else do
    let order ← byQuantRewrite .varReordering aligned.1 b.1
    pure (aligned.trans order)
  return join r b

def alphaProof (q' q : Node) : Option EqProof := do
  if let some r := byQuantRewrite .patterns q' q then return .ofRw r
  let a ← strip q'
  let b ← strip q
  if a.1.getChildren[0]? == b.1.getChildren[0]? then
    if let some r := sameSorted a.1 b.1 then
      return join (a.trans r) b
  renameAndAlign a b

/-- **A proof of `(l.lem, true)`** from no assumptions, for a lemma of the
quantifiers engine. -/
def prove (l : Quantifiers.Lemma) : Option EqProof := do
  if let some (q, ts, lem₀) := l.inst then
    let .app (.kind .IMPLIES) #[_, body] := lem₀ | none
    let ts := ts.toList
    let p ← if hok : QuantLemma.instantiateOk q ts body = true then
      let L := Node.mkNode .IMPLIES #[q, body]
      some (.symm (.ofStatic (.quantInstantiate q ts body) Node.mkTrue L ⟨rfl, rfl, hok⟩))
    else none
    if let some r := LemmaProof.forFormula lem₀ l.lem p then return r
    -- the lemma rewritten at its order
    let o ← l.order
    let r := if l.lem == lem₀ then p else .trans (.rwAt o l.lem) (.trans (.symm (.rwAt o lem₀)) p)
    if EqProof.check #[] r == some (l.lem, Node.mkTrue) then return r
    none
  if let some lhs := l.dsplit then
    let .app (.kind .EQUAL) #[q, rhs] := l.lem | none
    let split ← byQuantRewrite .dtSplit lhs rhs
    let p ← if lhs == q then some (EqProof.ofRw split) else do
      let order ← byQuantRewrite .varReordering q lhs
      pure (.trans (EqProof.ofRw order) (EqProof.ofRw split))
    return .eqTrue p
  -- a purification of a ground term of a trigger, `(= k t)` for the skolem
  -- `k` of `t`: `skolem_intro`
  if l.id == "QUANTIFIERS_GT_PURIFY" then
    let .app (.kind .EQUAL) #[.skolem .PURIFY #[u], _] := l.lem | none
    let p := EqProof.eqTrue (EqProof.purify u)
    if EqProof.check #[] p == some (l.lem, Node.mkTrue) then return p
    none
  -- two congruent terms the equality engine has disequal
  -- (`QUANTIFIERS_TDB_DEQ_CONG`), `(=> ante (= t₁ t₂))` with `ante` the
  -- equalities of their arguments that differ: under `ante`, congruence
  -- (`EqProof.implies`, the deduction step on nodes)
  if l.id == "QUANTIFIERS_TDB_DEQ_CONG" then
    let .app (.kind .IMPLIES) #[ante, conc@(.app (.kind .EQUAL) #[a0, b0])] := l.lem | none
    let .app op as := a0 | none
    let .app op' bs := b0 | none
    if op != op' || as.size != bs.size then none
    let ndiff := ((as.zip bs).filter fun (a, b) => a != b).size
    let mut args : Array (Option EqProof) := #[]
    let mut j := 0
    for (a, b) in as.zip bs do
      if a == b then args := args.push none
      else if ndiff == 1 then args := args.push (some (.assume 0))
      else
        args := args.push (some (.fromTrue (.andElim j (.assume 0))))
        j := j + 1
    let p := EqProof.implies ante conc (.congAt a0 args)
    if EqProof.check #[] p == some (l.lem, Node.mkTrue) then return p
    none
  -- An alpha-equivalence. With aligned binders, prove the equality of the
  -- bodies directly. This also avoids renaming variables below nested binders.
  if l.id == "QUANTIFIERS_REDUCE_ALPHA_EQ" then
    let .app (.kind .EQUAL) #[q', q] := l.lem | none
    let p := EqProof.eqTrue (← alphaProof q' q)
    guard (EqProof.check #[] p == some (l.lem, Node.mkTrue))
    return p
  if let some q := l.skolemize then
    let .app (.kind .IMPLIES) #[h, c] := l.lem | none
    if h != Node.notNode q then none
    if hok : QuantLemma.skolemizeOk q c = true then
      let L := Node.mkNode .IMPLIES #[Node.notNode q, c]
      return .symm (.ofStatic (.quantSkolemize q c) Node.mkTrue L ⟨rfl, rfl, hok⟩)
  none

end Telos.Solver.Quantifiers.LemmaProof
