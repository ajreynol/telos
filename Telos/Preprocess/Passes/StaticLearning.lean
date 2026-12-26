import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Preprocess.Pipeline
import Telos.Preprocess.Options
import Telos.Rewriter.Rewrite

/-!
# The `static-learning` pass

cvc5's `StaticLearning` pass (`src/preprocessing/passes/static_learning.cpp`):
each assertion not seen before is split into its conjuncts (nested `and`s), and
each conjunct is given to the theories' `ppStaticLearn`, in the order of the
theories, which learn lemmas implied by it; the lemmas are added after the last
assertion, rewritten.

Ported learners:

* UF's diamonds (`DiamondsProofGenerator::ppStaticLearn`): for
  `(or (and (= a b) (= b d)) (and (= a f) (= f d)))`, up to the orientation of
  the equalities, the lemma `(=> n (= a d))`;
* arithmetic's (`ArithStaticLearner`, with `--arith-static-learning`), below
  each conjunct, children first: for an `ite` whose condition compares its
  branches (`(ite (>= t e) t e)`, `iteMinMax`), the lemmas that it is at least
  (or at most) both; and for an `ite` whose branches have lower (upper) bounds,
  the lemma that it has the least (greatest) of them (`iteConstant`), under the
  bounds of the branches that are not constants. The bounds are those of
  numerals, of earlier `ite`s, and the lower bounds `(>= x c)` that arithmetic's
  `ppAssert` saw in non-clausal simplification (`ArithStaticLearner::addBound`).
  They last for the whole run, as cvc5's.

Not ported: bit-vectors' (a lemma for sums of two powers of two, which cvc5 adds
without a proof).

cvc5 adds these lemmas as trusted steps (`ARITH_STATIC_LEARN`, `DIAMONDS`).
Telos checks the lemmas on nodes. Conditional lemmas use `StaticLearn`,
and unconditional bounds use the arithmetic and Boolean rewrite rules.
The preprocessor skips any lemma it cannot certify.
-/

namespace Telos.Preprocess

open Node

/-- The state of the pass, and of cvc5's `ArithStaticLearner`. -/
structure SLState where
  /-- `d_minMap`: lower bounds. -/
  minMap : Std.HashMap Key Rat := {}
  /-- `d_maxMap`: upper bounds. -/
  maxMap : Std.HashMap Key Rat := {}
  /-- `StaticLearning::d_cache`: the nodes split so far. -/
  cache : Std.HashSet Key := {}
  /-- The lemmas, in order. -/
  lemmas : Array Node := #[]
  /-- The nodes visited that have a bound variable (`expr::hasBoundVar`). -/
  bound : Std.HashSet Key := {}

/-- The value of a numeral. -/
def numeralValue? : Node → Option Rat
  | .const (.integer n) => some n
  | .const (.rational q) => some q
  | _ => none

/-- `ArithStaticLearner::addBound` of a literal `ppAssert` saw: `(>= x c)` for a
variable `x` is a lower bound, kept if it is tighter. (The other relations do
not occur on rewritten literals.) -/
def SLState.addBound (s : SLState) (l : Node) : SLState :=
  match l with
  | .app (.kind .GEQ) #[x, c] =>
    match x, numeralValue? c with
    | .var .., some v =>
      match s.minMap.get? ⟨x⟩ with
      | some w => if w < v then { s with minMap := s.minMap.insert ⟨x⟩ v } else s
      | none => { s with minMap := s.minMap.insert ⟨x⟩ v }
    | _, _ => s
  | _ => s

/-- Note whether `n`, whose children have been visited, has a bound variable. -/
def SLState.noteBound (s : SLState) (n : Node) : SLState :=
  let has := match n with
    | .boundVar .. => true
    | .app _ cs => !s.bound.isEmpty && cs.any (s.bound.contains ⟨·⟩)
    | _ => false
  if has then { s with bound := s.bound.insert ⟨n⟩ } else s

/-- A numeral of the type of `n` (an integer or a real). -/
def numeralLike (n : Node) (q : Rat) : Node := Arith.constNode (Arith.isReal n) q

/-- `oldSimplifiedKind` of a relation, and `reverseRelationKind`. -/
def reverseRel : Kind → Kind
  | .LT => .GT
  | .LEQ => .GEQ
  | .GEQ => .LEQ
  | .GT => .LT
  | k => k

/-- `ArithStaticLearner::iteMinMax`. -/
def iteMinMax (n : Node) : List Node :=
  match n with
  | .app (.kind .ITE) #[c, t₀, e₀] =>
    match c with
    | .app (.kind k₀) #[cl, cr] =>
      if !(k₀ == .LT || k₀ == .LEQ || k₀ == .GT || k₀ == .GEQ) then [] else
      let (t, e, k) := if t₀ == cr && e₀ == cl then (e₀, t₀, reverseRel k₀) else (t₀, e₀, k₀)
      if t == cl && e == cr then
        match k with
        | .LT | .LEQ => [mkNode .LEQ #[n, t], mkNode .LEQ #[n, e]]
        | _ => [mkNode .GEQ #[n, t], mkNode .GEQ #[n, e]]
      else []
    | _ => []
  | _ => []

/-- `ArithStaticLearner::iteConstant`: the lemmas, and the new bounds of `n`. -/
def iteConstant (s : SLState) (n : Node) : SLState :=
  match n with
  | .app (.kind .ITE) #[_, a, b] =>
    let s := match s.minMap.get? ⟨a⟩, s.minMap.get? ⟨b⟩ with
      | some va, some vb =>
        let m := min va vb
        if (s.minMap.get? ⟨n⟩).all (· < m) then
          let conc := mkNode .GEQ #[n, numeralLike n m]
          let conj := (if a.isConst then [] else [mkNode .GEQ #[a, numeralLike n va]]) ++
            (if b.isConst then [] else [mkNode .GEQ #[b, numeralLike n vb]])
          let lem := match conj with
            | [] => conc
            | [x] => mkNode .IMPLIES #[x, conc]
            | xs => mkNode .IMPLIES #[mkNode .AND xs.toArray, conc]
          { s with minMap := s.minMap.insert ⟨n⟩ m, lemmas := s.lemmas.push lem }
        else s
      | _, _ => s
    match s.maxMap.get? ⟨a⟩, s.maxMap.get? ⟨b⟩ with
    | some va, some vb =>
      let m := max va vb
      if (s.maxMap.get? ⟨n⟩).all (m < ·) then
        let conc := mkNode .LEQ #[n, numeralLike n m]
        let conj := (if a.isConst then [] else [mkNode .LEQ #[a, numeralLike n va]]) ++
          (if b.isConst then [] else [mkNode .LEQ #[b, numeralLike n vb]])
        let lem := match conj with
          | [] => conc
          | [x] => mkNode .IMPLIES #[x, conc]
          | xs => mkNode .IMPLIES #[mkNode .AND xs.toArray, conc]
        { s with maxMap := s.maxMap.insert ⟨n⟩ m, lemmas := s.lemmas.push lem }
      else s
    | _, _ => s
  | _ => s

/-- `ArithStaticLearner::process`. -/
def arithProcess (s : SLState) (n : Node) : SLState :=
  let s := s.noteBound n
  match n with
  | .app (.kind .ITE) #[c, a, b] =>
    if s.bound.contains ⟨n⟩ then s else
    let s := if c.getKind != .EQUAL then { s with lemmas := s.lemmas ++ (iteMinMax n).toArray } else s
    if (s.minMap.contains ⟨a⟩ && s.minMap.contains ⟨b⟩) ||
        (s.maxMap.contains ⟨a⟩ && s.maxMap.contains ⟨b⟩) then iteConstant s n
    else s
  | .const (.integer _) | .const (.rational _) =>
    match numeralValue? n with
    | some v => { s with minMap := s.minMap.insert ⟨n⟩ v, maxMap := s.maxMap.insert ⟨n⟩ v }
    | none => s
  | _ => s

/-- A traversal of `n`, children first, as cvc5's static learners do it (a stack
of nodes, a node processed once its children are). `enter` tells whether to
visit the children of a node. -/
def postOrder (n : Node) (enter : Node → Bool) : Array Node := Id.run do
  let mut work := #[n]
  let mut processed : Std.HashSet Key := {}
  let mut out := #[]
  for _ in [0:10000000] do
    let some m := work.back? | break
    let kids := if enter m then m.getChildren else #[]
    let mut unprocessed := false
    for c in kids do
      if !processed.contains ⟨c⟩ then
        work := work.push c
        unprocessed := true
    if unprocessed then continue
    work := work.pop
    if processed.contains ⟨m⟩ then continue
    processed := processed.insert ⟨m⟩
    out := out.push m
  return out

/-- `ArithStaticLearner::staticLearning`. -/
def arithStaticLearning (s : SLState) (n : Node) : SLState :=
  (postOrder n fun _ => true).foldl arithProcess s

/-- `DiamondsProofGenerator::ppStaticLearn`, on one node. -/
def diamond? (n : Node) : Option Node :=
  (StaticLearn.diamond? n).map fun g => mkNode .IMPLIES #[n, g]

/-- UF's static learning: the diamonds below `n`, children first (not below
binders). -/
def ufStaticLearning (s : SLState) (n : Node) : SLState :=
  (postOrder n fun m => !m.getKind.isQuantifier).foldl (init := s) fun s m =>
    match diamond? m with
    | some l => { s with lemmas := s.lemmas.push l }
    | none => s

/-- `StaticLearning::flattenAnd`: the conjuncts of `n` not seen before. -/
def SLState.flattenAnd (s : SLState) (n : Node) : SLState × Array Node := Id.run do
  let mut visit := #[n]
  let mut cache := s.cache
  let mut out := #[]
  for _ in [0:10000000] do
    let some cur := visit.back? | break
    visit := visit.pop
    if cache.contains ⟨cur⟩ then continue
    cache := cache.insert ⟨cur⟩
    if cur.getKind == .AND then visit := visit ++ cur.getChildren
    else out := out.push cur
  return ({ s with cache }, out)

/-! ## Proofs of the lemmas -/

/-- The min/max rules expect a strict comparison for min. Turn
`(ite (>= b a) a b)` into `(ite (< b a) b a)` under the inequality. -/
private def minMax (l c a b k : Node) : Option (Rw l) := do
  if l.getKind == .GEQ then
    byTemplate (if k == a then .arithMaxGeq1 else .arithMaxGeq2) [a, b] l
  else
    let r ← Rw.congrArg l 0 fun n => do
      let s ← byTemplateRev .iteNotCond [c, b, a] n
      s.next? fun t => Rw.congrArg t 0 (byTemplateRev .arithElimLt [b, a])
    r.next? (byTemplate (if k == b then .arithMinLt1 else .arithMinLt2) [b, a])

/-- Certify a learned formula before rewriting it for the pipeline. `known` are
the rewrites done so far, which have those of most of its terms. -/
def staticLemma (l : Node) (known : CacheMap := {}) : Option (Rw mkTrue) := do
  if l.getKind == .IMPLIES then
    if h : StaticLearn.check l = true then
      return ⟨l, .semantic .staticLearn ⟨rfl, h⟩ (.refl l)⟩
    none
  else
    let .app (.kind r) #[.app (.kind .ITE) #[c, a, b], k] := l | none
    let lift := if r == .GEQ then TRule.arithGeqIteLift else .arithLeqIteLift
    -- a bound of both branches: each comparison rewrites to `true`, whatever
    -- the condition is, which is often large and need not be rewritten
    let branches : Option (Rw l) := do
      let s ← byTemplate lift [c, a, b, k] l
      let holds (m : Node) : Option (Rw m) := some (rewriteCertCached { known := [known] } m).1 |>.filter (·.1 == mkTrue)
      let s ← s.next? fun m => Rw.congrArg m 1 holds
      let s ← s.next? fun m => Rw.congrArg m 2 holds
      s.next? (byTemplate .iteEqBranch [c, mkTrue])
    (branches.orElse fun _ => minMax l c a b k).bind (Rw.reverse mkTrue)

/-- The `static-learning` pass, with the bounds that non-clausal simplification's
`ppAssert` saw, and the rewrite cache `cache`; and the cache after it. -/
def Pipeline.staticLearning {input : Node} (p : Pipeline input) (opts : PPOptions)
    (bounds : Array Node) (o : NodeOrder := {}) (cache : Cache := {}) : Pipeline input × Cache :=
  if Pipeline.inConflict p then (p, cache)
  else
    let s₀ : SLState := bounds.foldl SLState.addBound {}
    let s := (Pipeline.assertions p).foldl (init := s₀) fun s a =>
      if s.cache.contains ⟨a⟩ then s
      else
        let (s, conjs) := s.flattenAnd a
        conjs.foldl (init := s) fun s c =>
          let s := ufStaticLearning s c
          if opts.arithStaticLearning then arithStaticLearning s c else s
    let visit (L : Node) : StateM Cache (Option (Rw mkTrue)) := do
      match staticLemma L (← get).map with
      | some r => return some (r.trans (← (rewriteCertCached · r.1 o opts.strictUserPatterns)))
      | none => return Profile.time "static-learning" (fun _ => s!"unproven: {L.toSmtLib}") fun _ => none
    let (lems, cache) := (s.lemmas.toList.filterMapM visit).run cache
    (Pipeline.pushLemmas p (lems.flatMap splitLemma), cache)

end Telos.Preprocess
