import Telos.Solver.Theory.ProofStepBuffer
import Telos.Preprocess.Theory.StringsStaticRewrite
import Telos.Solver.Theory.Strings.RegexpOperation
import Telos.Solver.Theory.Strings.Reduce

/-!
# Proofs of the core inferences of the theory of strings

A port of the part of cvc5's `InferProofCons` (`src/theory/strings/
infer_proof_cons.cpp`) for the core solver's inferences: `prove id P conc`
gives a proof of `(=> (and P) conc)` (of `(=> p conc)` for one premise),
for the inference `id` with the premises `P` and the conclusion `conc` (`false`
for a conflict). The proof is a certificate (`EqProof`): the conclusion from
the one assumption `(and P)` (`EqProof.implies`), checked on nodes when it is
made (`closeImplies`).

All of the core inferences have the form: a main equality `t = s` between
string terms, equalities that make `t` and `s` agree on a prefix (or a suffix,
`rev`), and possibly a length constraint. As cvc5 does, the proof:
- substitutes the other equalities in the main equality, and rewrites it
  (`convertCoreSubs`, `MACRO_SR_PRED_ELIM`), here by congruence and the
  verified rewriter (`EqProof`);
- strips the common prefix of its sides (`concat_eq`);
- splits the constants at the heads of the sides, as the rule needs
  (`spliceConstants`), by the rewriter (which merges them back);
- applies the rule of the inference (`concat_csplit`, `concat_cprop`,
  `concat_split`, `concat_lprop`, `concat_unify`), its length premise derived
  from the length constraint;
- relates its conclusion to `conc`: the purification skolems of the rule and
  of the solver are of terms with the same rewrite (`skolem_intro`, and the
  rewriter), and the rest by congruence and the rewriter.

The facts are known with their certificates (`ProofStepBuffer`). A rule
applied to known facts is a static step on the nodes that states its lemma
(`concat_eq`, `concat_unify`, `concat_csplit`, `concat_split`,
`string_length_non_empty`, `re_unfold_pos`: `StaticProc.concatEq`, …), used by
modus ponens, or a Boolean step on the nodes (`ProofStepBuffer.andElim`, …); a
constant below a sum of lengths is refuted by the certified arithmetic
entailment (`lengthSumConflict`). CPC commands are built only when printing
a proof.
The choices (which premise is the main equality, its orientation, the
direction) are tried in turn; the first proof that checks is kept.
-/

namespace Telos.Solver.Strings.InferProofCons

open LemmaProof (rwEq)

open Proof ProofStepBuffer

/-! ## Terms -/

def emptyStr : Node := .const (.string [])

def concatList (t : Node) : Array Node :=
  match t with
  | .app (.kind .STRING_CONCAT) cs => cs
  | _ => #[t]

def mkConcat (cs : Array Node) (like : Node := emptyStr) : Node :=
  if h : cs.size = 1 then cs[0] else if cs.isEmpty then Strings.emptyOf like else Node.mkNode .STRING_CONCAT cs

def word? (t : Node) : Option (List Nat) :=
  match t with
  | .const (.string w) => some w
  | .const (.emptySeq _) => some []
  | _ => none

def mkWord (w : List Nat) : Node := .const (.string w)

/-- The head of a concatenation, in the direction. -/
def head? (t : Node) (rev : Bool) : Option Node :=
  let cs := concatList t
  if rev then cs.back? else cs[0]?

/-- `t` with its head (in the direction) replaced by the components `hs`. -/
def replaceHead (t : Node) (hs : Array Node) (rev : Bool) : Node :=
  let cs := concatList t
  if cs.isEmpty then t else
  mkConcat (if rev then cs.pop ++ hs else hs ++ cs.extract 1 cs.size)

/-- `(t, t')` for the rewrite `t'` of `t`, if it differs. -/
def rwProof (t : Node) : RwS (Node × Option EqProof) := do
  let r ← rewriteCertC t
  return if r.1 == t then (t, none) else (r.1, some (.ofRw r))

def compose : Option EqProof → Option EqProof → Option EqProof
  | none, q => q
  | p, none => p
  | some p, some q => some (.trans p q)

/-- A proof of `(a, b)` for nodes with the same rewrite: by the rewriter. -/
def sameRw (a b : Node) : RwS (Option (Option EqProof)) := do
  if a == b then return some none
  else if (← rewriteC a) == (← rewriteC b) then return some (some (.trans (← rwEq a) (.symm (← rwEq b))))
  else return none

/-- `(k, t)` for the purification skolem `k` of `t`. -/
def purifyEq (k : Node) : Option (Node × EqProof) :=
  match k with
  | .skolem .PURIFY #[t] => some (t, EqProof.purify t)
  | _ => none

/-- A proof of `(a, b)`, by the structure of the nodes: purification skolems
of terms with the same rewrite are equal, applications by congruence, and the
rest by the rewriter. -/
partial def bridge (a b : Node) : RwS (Option (Option EqProof)) := do
  if a == b then return some none
  match a, b with
  | .skolem .PURIFY #[_], .skolem .PURIFY #[_] =>
    let some (t, pa) := purifyEq a | return none
    let some (t', pb) := purifyEq b | return none
    let some m ← bridge t t' | return none
    return some (compose (some pa) (compose m (some (.symm pb))))
  | .app op cs, .app op' ds =>
    if op == op' && cs.size == ds.size then
      let mut args : Array (Option EqProof) := #[]
      for (c, d) in cs.zip ds do
        let some q ← bridge c d | return ← sameRw a b
        args := args.push q
      return some (some (.congAt a args))
    else sameRw a b
  | _, _ => sameRw a b

/-- `t` with its purification skolems replaced by those of the rewrites of their
terms, in turn (those of constants by the constants), and a proof of `(t, t')`,
if it differs. -/
partial def normSkolems (t : Node) : RwS (Node × Option EqProof) := do
  match t with
  | .skolem .PURIFY #[u] =>
    let (v, qv) ← normSkolems u
    let (w, qw) ← rwProof v
    if w == u && !w.isConst then return (t, none)
    match purifyEq t with
    | none => return (t, none)
    | some (_, pk) =>
      let q := compose (some pk) (compose qv qw)
      if w.isConst then return (w, q)
      let k := Node.mkPurifySkolem w
      match purifyEq k with
      | none => return (t, none)
      | some (_, pk') => return (k, compose q (some (.symm pk')))
  | .app op cs =>
    if !op.substOk then return (t, none)
    let rs ← cs.mapM normSkolems
    if rs.all (·.2.isNone) then return (t, none)
    else return (.app op (rs.map (·.1)), some (.congAt t (rs.map (·.2))))
  | _ => return (t, none)

/-- A proof of `(a, b)`, for nodes that differ in their purification skolems,
up to the rewrites of their terms. -/
partial def bridgeSkolems (a b : Node) : RwS (Option EqProof) := do
  let direct : RwS (Option EqProof) := do
    let (a', qa) ← normSkolems a
    let (b', qb) ← normSkolems b
    let some m ← sameRw a' b' | return none
    return compose qa (compose m (qb.map .symm))
  match a, b with
  | .app op cs, .app op' ds =>
    if op == op' && cs.size == ds.size && op.substOk then
      let mut args : Array (Option EqProof) := #[]
      for (c, d) in cs.zip ds do
        if c == d then args := args.push none
        else
          let some q ← bridgeSkolems c d | return ← direct
          args := args.push (some q)
      return some (.congAt a args)
    else direct
  | _, _ => direct

/-- `t` with each subterm `x` replaced by `y`, for the known equality `(= x y)`
at index `i` (oriented by `flip`), and its proof. -/
partial def substOne (x y : Node) (p : EqProof) (t : Node) : Option EqProof :=
  if t == x then some p else
  match t with
  | .app _ cs =>
    let args := cs.map (substOne x y p)
    if args.all (·.isNone) then none else some (.congAt t args)
  | _ => none

/-- Whether `x` occurs in `t` (each shared subterm visited once). -/
def occurs (x t : Node) : Bool := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut work := #[t]
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if c == x then return true
    if seen.contains ⟨c⟩ then continue
    seen := seen.insert ⟨c⟩
    work := work ++ c.getChildren
  return false

/-- Whether `t`, as a tree, has at most `n` nodes (counting stops at `n`). -/
def treeSizeAtMost (n : Nat) (t : Node) : Bool := Id.run do
  let mut work := #[t]
  let mut k := 0
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    k := k + 1
    if k > n then return false
    work := work ++ c.getChildren
  return true

/-- The largest term (as a tree) that the substitutions go on with. -/
def substLimit : Nat := 3000

/-- The size of `t` as a tree, up to `n`. -/
def sizeUpTo (n : Nat) (t : Node) : Nat := Id.run do
  let mut work := #[t]
  let mut k := 0
  while !work.isEmpty && k < n do
    let c := work.back!
    work := work.pop ++ match c with
      | .app _ cs => cs
      | _ => #[]
    k := k + 1
  return k

/-- The order in which the equalities `R` are used as a substitution. -/
def substOrder (R : Array Nat) : M (Array Nat) := do
  let k ← get
  if !k.largest then return R
  let size (i : Nat) : Nat := match k.A[i]? with
    | some (.app (.kind .EQUAL) #[x, y]) =>
      if x.isConst then sizeUpTo 100 y else if y.isConst || k.byReplaced then sizeUpTo 100 x else
        max (sizeUpTo 100 x) (sizeUpTo 100 y)
    | _ => 0
  return R.qsort fun i j => size i > size j || (size i == size j && i < j)

/-- `t` and its subterms. -/
def subterms (t : Node) : Std.HashSet Key := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut work := #[t]
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains ⟨c⟩ then continue
    seen := seen.insert ⟨c⟩
    work := work ++ c.getChildren
  return seen

/-- `x` is a skolem, and `y` a term that is neither a skolem, a constant nor a
concatenation. -/
def definesSkolem (x y : Node) : Bool :=
  (purifyEq x).isSome && (purifyEq y).isNone && !y.isConst && y.getKind != .STRING_CONCAT

/-- `(t, t')` for `t'` the rewrite of `t` with the substitution of the known
equalities `R` applied in turn (`SBA_SEQUENTIAL`), made once for each `R` and `t`. -/
partial def substRw (R : Array Nat) (t : Node) : M (Node × Option EqProof) := do
  if let some r := (← get).substs.get? (R, ⟨t⟩) then return r
  let r ← go (← substOrder R)
  modify fun k => { k with substs := k.substs.insert (R, ⟨t⟩) r }
  return r
where go (R : Array Nat) : M (Node × Option EqProof) := do
  let A := (← get).A
  let toSkolem := (← get).toSkolem
  let mut cur := t
  let mut here := subterms t
  let mut acc : Option EqProof := none
  -- in turn, until nothing changes (an equality may bring a term that an
  -- earlier one replaces; one that brings its own left hand side is used once)
  let mut used : Array Nat := #[]
  for _ in [0:R.size + 1] do
    let mut changed := false
    for i in R do
      if used.contains i then continue
      let some (.app (.kind .EQUAL) #[x, y]) := A[i]? | continue
      -- (a constant replaces the other side)
      let (x, y, p) : Node × Node × EqProof :=
        if x.isConst && !y.isConst || toSkolem && definesSkolem x y then (y, x, .symm (.assume i))
        else (x, y, .assume i)
      if !here.contains ⟨x⟩ then continue
      if let some q := substOne x y p cur then
        let some (_, c') := EqProof.check A q | continue
        cur := c'
        here := subterms cur
        acc := compose acc (some q)
        changed := true
        if occurs x y then used := used.push i
        -- (a substitution that grows)
        if !treeSizeAtMost substLimit cur then
          changed := false
          break
    if !changed then break
  let (r, q) ← rwProof cur
  return (r, compose acc q)

/-- Substitute the normal-form equalities in the contexts used by cvc5's
`StringCoreTermContext` for extended-function evaluation. The cache also
breaks cycles in the equalities by retaining an in-progress entry. -/
private partial def extfSubst (eqs : Std.HashMap Key (Node × Nat))
    (minDepth maxDepth depth : Nat) (t : Node) :
    StateM (Std.HashMap (Key × Nat) (Option (Node × EqProof))) (Option (Node × EqProof)) := do
  if depth > maxDepth then return none
  let key : Key × Nat := (⟨t⟩, depth)
  if let some result := (← get)[key]? then return result
  modify (·.insert key none)
  let mut result := none
  if let .app op cs := t then
    if op.substOk then
      let childDepth := match t.getKind with
        | .NOT | .EQUAL | .STRING_CONCAT => depth
        | _ => depth + 1
      let args ← cs.mapM (extfSubst eqs minDepth maxDepth childDepth)
      if args.any Option.isSome then
        let ds := (cs.zip args).map fun (c, p) => (p.map (·.1)).getD c
        result := some (.app op ds, .congAt t (args.map (·.map (·.2))))
  let cur := (result.map (·.1)).getD t
  if depth ≥ minDepth then
    if let some (rhs, i) := eqs.get? ⟨cur⟩ then
      if cur != rhs then
        let step := match result with
          | some (_, p) => EqProof.trans p (.assume i)
          | none => .assume i
        result ← match ← extfSubst eqs minDepth maxDepth depth rhs with
          | some (rhs', p) => pure (some (rhs', .trans step p))
          | none => pure (some (rhs, step))
  modify (·.insert key result)
  return result

private def extfRewrite (A : Array Node) (indices : List Nat) (minDepth maxDepth : Nat) (t : Node) :
    RwS (Node × Option EqProof) := do
  let eqs := indices.foldl (init := ({} : Std.HashMap Key (Node × Nat))) fun eqs i =>
    match A[i]! with
    | .app (.kind .EQUAL) #[lhs, rhs] =>
      if eqs.contains ⟨lhs⟩ then eqs else eqs.insert ⟨lhs⟩ (rhs, i)
    | _ => eqs
  let result := (extfSubst eqs minDepth maxDepth 0 t).run' {}
  let (u, q) ← rwProof ((result.map (·.1)).getD t)
  return (u, compose (result.map (·.2)) q)

private def extfProof (A : Array Node) (n : Nat) (conc : Node) (maxDepth : Nat) : RwS (Option EqProof) := do
  let (atom, pol) := match conc with
    | .app (.kind .NOT) #[a] => (a, false)
    | a => (a, true)
  let (r, p) ← extfRewrite A (List.range n) 0 maxDepth atom
  if r == Node.mkBool pol then return some (← p.getDM (rwEq atom))
  if !pol && r.getKind == .EQUAL then
    if let some q := StringsRewriter.byRuleE rewriteCert "str-eq-len-false" r then
      if q.1 == Node.mkFalse then return compose p (some (EqProof.ofRw q))
  return none

/-! ## The length premises -/

/-- A proof of the literal `L` (`(L, true)`, or `(x, false)` for `L` the
negation of `x`) from a known literal whose atom has the same rewrite, after
the substitution of the known equalities `R`. -/
def deriveLit (R : Array Nat) (L : Node) : M (Option EqProof) := do
  let (atom, pol) := match L with
    | .app (.kind .NOT) #[a] => (a, false)
    | a => (a, true)
  let (ra, qa) ← substRw R atom
  let A := (← get).A
  for i in [0:A.size] do
    let K := A[i]!
    let (katom, kpol) := match K with
      | .app (.kind .NOT) #[a] => (a, false)
      | a => (a, true)
    if kpol != pol then continue
    let (rk, qk) ← substRw R katom
    if rk != ra then continue
    -- `(atom, katom)`, then the known literal
    let q := compose qa (qk.map .symm)
    let lit := atomProof K i
    return some (match q with
      | some q => .trans q lit
      | none => lit)
  return none

/-- The known fact `L`, from the known literals (`deriveLit`), or by the rewriter
alone. -/
def lengthFact (R : Array Nat) (L : Node) : M Nat := do
  let q ← match ← deriveLit R L with
    | some q => pure q
    | none =>
      -- (a literal the rewriter decides, such as the equality of the lengths
      -- of two constants)
      let (atom, pol) := match L with
        | .app (.kind .NOT) #[a] => (a, false)
        | a => (a, true)
      if (← rewriteC atom) != Node.mkBool pol then throw "a length premise that does not follow"
      rwEq atom
  let (F, i) ← litFact q
  if F != L then throw "a length premise of another form"
  return i

/-- `string_length_non_empty` on the known disequality `i`, `(not (= s t))`
for the empty word `t`: a static step on the nodes
(`StaticProc.stringLengthNonEmpty`). -/
def lengthNonEmpty (i : Nat) : M (Node × Nat) := do
  if let some (.app (.kind .NOT) #[.app (.kind .EQUAL) #[s, t]]) := (← get).A[i]? then
    if hok : StringsLemma.nonEmptyOk s t = true then
      let L := Node.mkNode .IMPLIES #[StringsLemma.nonEmptyHyp s t, StringsLemma.nonEmpty s]
      let pL := EqProof.symm (.ofStatic (.stringLengthNonEmpty s t) Node.mkTrue L ⟨rfl, rfl, hok⟩)
      return ← lemmaFact L pL [i]
  throw "string_length_non_empty that the nodes do not decide"

/-- The facts `(not (= (str.len s) 0))` of the known disequalities `(not (= s ""))`
(`string_length_non_empty`). -/
def nonEmptyLengths : M Unit := do
  let A := (← get).A
  for i in [0:A.size] do
    match A[i]! with
    | .app (.kind .NOT) #[.app (.kind .EQUAL) #[s, t]] =>
      if Strings.isEmptyWord t && Strings.isStringLike s then
        let _ ← lengthNonEmpty i
      else if Strings.isEmptyWord s && Strings.isStringLike t then
        -- `(not (= t ""))` first: the two equalities have the same rewrite
        let e := Node.eqNode s t
        let e' := Node.eqNode t s
        if (← rewriteC e) == (← rewriteC e') then
          let (_, j) ← litFact (.trans (← rwEq e') (.trans (.symm (← rwEq e)) (.assume i)))
          let _ ← lengthNonEmpty j
    | _ => pure ()

/-- `concat_eq` (from the end when `rev`) on the known equality `e`: a static
step on the nodes (`StaticProc.concatEq`). -/
def concatEq (rev : Bool) (e : Nat) : M (Node × Nat) := do
  if let some (.app (.kind .EQUAL) #[s, t]) := (← get).A[e]? then
    match hc : ConcatEq.conc? rev s t with
    | some C =>
      if hok : ConcatEq.ok s t C = true then
        let L := ConcatEq.lemma s t C
        let pL := EqProof.symm (.ofStatic (.concatEq rev s t C) Node.mkTrue L ⟨rfl, rfl, hc, hok⟩)
        return ← lemmaFact L pL [e]
    | none => pure ()
  throw "concat_eq that the nodes do not decide"

/-- `concat_unify` (from the end when `rev`) on the known equality `e` and the
known equality of lengths `l`: a static step on the nodes
(`StaticProc.concatUnify`). -/
def concatUnify (rev : Bool) (e l : Nat) : M (Node × Nat) := do
  let A := (← get).A
  if let (some (.app (.kind .EQUAL) #[s, t]),
      some (.app (.kind .EQUAL) #[.app (.kind .STRING_LENGTH) #[s₁], .app (.kind .STRING_LENGTH) #[t₁]])) :=
      (A[e]?, A[l]?) then
    if hok : ConcatEq.unifyOk rev s t s₁ t₁ = true then
      let L := ConcatEq.unifyLemma s t s₁ t₁
      let pL := EqProof.symm (.ofStatic (.concatUnify rev s t s₁ t₁) Node.mkTrue L ⟨rfl, rfl, hok⟩)
      return ← lemmaFact L pL [e, l]
  throw "concat_unify that the nodes do not decide"

/-- `concat_csplit` (from the end when `rev`) on the known equality `e` and the
known `(not (= (str.len u) 0))` `l`: a static step on the nodes
(`StaticProc.concatCsplit`). -/
def concatCsplit (rev : Bool) (e l : Nat) : M (Node × Nat) := do
  let A := (← get).A
  if let (some (.app (.kind .EQUAL) #[t, s]),
      some (.app (.kind .NOT) #[.app (.kind .EQUAL) #[.app (.kind .STRING_LENGTH) #[u], _]])) :=
      (A[e]?, A[l]?) then
    if let some C := ConcatEq.csplit? rev t s u then
      if hok : ConcatEq.csplitOk rev t s u C = true then
        let L := ConcatEq.csplitLemma t s u C
        let pL := EqProof.symm (.ofStatic (.concatCsplit rev t s u C) Node.mkTrue L ⟨rfl, rfl, hok⟩)
        return ← lemmaFact L pL [e, l]
  throw "concat_csplit that the nodes do not decide"

/-- `concat_split` (from the end when `rev`) on the known equality `e` and the
known `(not (= (str.len a) (str.len b)))` `l`: a static step on the nodes
(`StaticProc.concatSplit`). -/
def concatSplit (rev : Bool) (e l : Nat) : M (Node × Nat) := do
  let A := (← get).A
  if let (some (.app (.kind .EQUAL) #[t, s]),
      some (.app (.kind .NOT) #[.app (.kind .EQUAL)
        #[.app (.kind .STRING_LENGTH) #[a], .app (.kind .STRING_LENGTH) #[b]]])) := (A[e]?, A[l]?) then
    if let some C := ConcatEq.split? rev t a b then
      if hok : ConcatEq.splitOk rev t s a b C = true then
        let L := ConcatEq.splitLemma t s a b C
        let pL := EqProof.symm (.ofStatic (.concatSplit rev t s a b C) Node.mkTrue L ⟨rfl, rfl, hok⟩)
        return ← lemmaFact L pL [e, l]
  throw "concat_split that the nodes do not decide"

/-- The membership `i`, `(str.in_re s r)`, unfolded (`re_unfold_pos`): a static
step on the nodes (`StaticProc.reUnfoldPos`). -/
def reUnfoldPos (i : Nat) : M (Node × Nat) := do
  if let some (.app (.kind .STRING_IN_REGEXP) #[s, r]) := (← get).A[i]? then
    match hc : ReUnfold.pos? s r with
    | some c =>
      if hok : ReUnfold.ok true s r c = true then
        let L := ReUnfold.lemma true s r c
        let pL := EqProof.symm (.ofStatic (.reUnfoldPos s r c) Node.mkTrue L ⟨rfl, rfl, hc, hok⟩)
        return ← lemmaFact L pL [i]
    | none => pure ()
  throw "re_unfold_pos that the nodes do not decide"

/-- The known containment literal selects a branch of its eager reduction.
The branch is proved by congruence and the rewrite of an ITE with a constant
condition. -/
def eagerBranch (c : Node) (i : Nat) : M (Node × Nat) := do
  let .app (.kind .STRING_CONTAINS) #[x, y] := c | throw "expected containment"
  let pol := (← get).A[i]? == some c
  let lem := eagerContainsCpc x y
  if h : StringsReduce.sameSeq x y = true ∧ (StringsReduce.Reduce.contains x y).checkedBool ∧ lem.checkedBool then
    let .app (.kind .ITE) #[_, a, b] := lem | throw "expected a conditional reduction"
    let br := if pol then a else b
    let sel := Node.mkNode .ITE #[Node.mkBool pol, a, b]
    let pl : EqProof := .symm (.ofStatic (.stringContains x y) Node.mkTrue lem
      ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩)
    let ps : EqProof := .trans (.symm (.congAt lem #[some (.assume i), none, none])) pl
    return ← litFact (.trans (.trans (← rwEq br) (.symm (← rwEq sel))) ps)
  throw "ill-typed containment"

open StringsInference in
/-- Propagate a strict comparison of the lengths of the first components. -/
def concatLprop (rev : Bool) (e l : Nat) : M (Node × Nat) := do
  let A := (← get).A
  let some (.app (.kind .EQUAL) #[t, s]) := A[e]? | throw "expected equality"
  let some (.app (.kind .GT) #[.app (.kind .STRING_LENGTH) #[a], .app (.kind .STRING_LENGTH) #[b]]) :=
    A[l]? | throw "expected a strict length comparison"
  match hn : ConcatEq.nilFor t with
  | some N =>
    let L := lemma (ConcatEq.hyp t s) (longer a b) (lprop rev N a b)
    if h : ConcatEq.head? rev t = some a ∧ ConcatEq.head? rev s = some b ∧
        (ConcatEq.splitRest rev a b).checkedType = t.checkedType ∧
        ok (ConcatEq.hyp t s) (longer a b) (lprop rev N a b) then
      let p := EqProof.ofStatic (.concatLprop rev t s a b N) Node.mkTrue L ⟨rfl, rfl, h.1, h.2.1, hn, h.2.2⟩
      return ← lemmaFact L (.symm p) [e, l]
    throw "invalid length propagation"
  | none => throw "no empty word"

open StringsInference in
/-- The second component on one side and the first on the other are constants.
Their overlap determines how much of the latter the nonempty component takes. -/
def concatCprop (rev : Bool) (e l : Nat) : M (Node × Nat) := do
  let A := (← get).A
  let some (.app (.kind .EQUAL) #[t, s]) := A[e]? | throw "expected equality"
  let some (.app (.kind .NOT) #[.app (.kind .EQUAL) #[.app (.kind .STRING_LENGTH) #[u], .const (.integer 0)]]) :=
    A[l]? | throw "expected nonzero length"
  let some (.const (.string v)) := second? rev t | throw "expected a second constant"
  let some (.const (.string w)) := ConcatEq.head? rev s | throw "expected a leading constant"
  let C := cprop rev u w v
  if h : ConcatEq.head? rev t = some u ∧ second? rev t = some (.const (.string v)) ∧
      ConcatEq.head? rev s = some (.const (.string w)) ∧ t.checkedType = some .string ∧
      2 ≤ w.length ∧ w.length < 4294967296 ∧ v.length < 4294967296 ∧
      ok (ConcatEq.hyp t s) (ConcatEq.lenNonZero u) C then
    let L := ConcatEq.csplitLemma t s u C
    let p := EqProof.ofStatic (.concatCprop rev t s u w v) Node.mkTrue L
      ⟨rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    return ← lemmaFact L (.symm p) [e, l]
  throw "invalid constant propagation"

open StringsInference in
/-- Split off the first `k` characters of `x` using the nonnegativity and length premises. -/
def decomposeAt (x k : Node) (i j : Nat) : M (Node × Nat) := do
  let L := lemma (nonneg k) (bound x k) (decompose x k)
  if h : StringsReduce.seqArg x = true ∧ k.checkedType = some .integer ∧ ok (nonneg k) (bound x k) (decompose x k) then
    let p := EqProof.ofStatic (.stringDecompose x k) Node.mkTrue L
      ⟨rfl, rfl, h.1, h.2.1, h.2.2⟩
    return ← lemmaFact L (.symm p) [i, j]
  throw "invalid decomposition"

open StringsInference in
/-- Intersect two memberships on the same string, or concatenate the two
memberships in order. -/
def combineMemberships (isInter : Bool) (i j : Nat) : M (Node × Nat) := do
  let A := (← get).A
  let some (.app (.kind .STRING_IN_REGEXP) #[x, r]) := A[i]? | throw "expected a membership"
  let some (.app (.kind .STRING_IN_REGEXP) #[y, s]) := A[j]? | throw "expected a membership"
  if isInter then
    if h : x = y ∧ x.checkedType = some .string ∧ ok (mem x r) (mem x s) (inter x r s) then
      let L := lemma (mem x r) (mem x s) (inter x r s)
      let p := EqProof.ofStatic (.reInter x r s) Node.mkTrue L
        ⟨rfl, rfl, h.2.1, h.2.2⟩
      return ← lemmaFact L (.symm p) [i, j]
  else
    if h : x.checkedType = some .string ∧ ok (mem x r) (mem y s) (concat x r y s) then
      let L := lemma (mem x r) (mem y s) (concat x r y s)
      let p := EqProof.ofStatic (.reConcat x r y s) Node.mkTrue L
        ⟨rfl, rfl, h.1, h.2⟩
      return ← lemmaFact L (.symm p) [i, j]
  throw "invalid membership premises"

/-! ## Splitting constants -/

/-- The known fact `(= t s')`, for `s'` the side `s` of the known equality
`i` with its head constant split after `n` characters (from the end, `rev`):
by the rewriter, which merges them back. -/
def splice (i : Nat) (n : Nat) (rev : Bool) : M (Node × Nat) := do
  let A := (← get).A
  let some (.app (.kind .EQUAL) #[t, s]) := A[i]? | throw "a splice of a non-equality"
  let some h := head? s rev | throw "a splice without a head"
  let some w := word? h | throw "a splice of a non-constant"
  if n == 0 || n ≥ w.length then return (A[i]!, i)
  let (w₁, w₂) := if rev then (w.take (w.length - n), w.drop (w.length - n)) else (w.take n, w.drop n)
  let s' := replaceHead s #[mkWord w₁, mkWord w₂] rev
  let some q ← sameRw s s' | throw "a splice the rewriter does not undo"
  let q := match q with
    | some q => EqProof.trans (.assume i) q
    | none => .assume i
  let (_, _, j) ← eqFact q
  return (Node.eqNode t s', j)

/-! ## The inferences -/

/-- The rule of an inference, and whether it is a conflict of constants. -/
inductive Kind where
  /-- `STRINGS_CTN_POS`, `STRINGS_CTN_NEG_EQUAL`, `STRINGS_CTN_DECOMPOSE`: the
  eager reduction of a `str.contains` of the premises. -/
  | ctn
  /-- `STRINGS_EXTF_EQ_REW`: the last premise, with the substitution of the
  others, by cvc5's extended rewriting of equalities. -/
  | eqRew
  /-- `STRINGS_ARITH_BOUND_CONFLICT`: a length equal to a constant beyond its
  bound. -/
  | bound
  /-- `string_decompose`, from a premise `(>= (str.len x) n)`. -/
  | decompose
  | csplit | cprop | split | lprop | unify | const | eq
  /-- Substitution and rewriting: the main equality rewrites to `false` (a
  conflict), or the conclusion to `true`. -/
  | sr
  /-- Substituting normal forms in the arguments of an extended function. -/
  | extf
  /-- Substituting normal forms at concatenation components of a cycle. -/
  | cycle
  deriving BEq, Inhabited

def kindOf (id : String) : Option Kind :=
  match id with
  | "STRINGS_CTN_POS" | "STRINGS_CTN_NEG_EQUAL" | "STRINGS_CTN_DECOMPOSE" => some .ctn
  | "STRINGS_EXTF" | "STRINGS_EXTF_N" | "STRINGS_EXTF_REW_SAME" => some .extf
  | "STRINGS_I_CYCLE_CONFLICT" => some .cycle
  | "STRINGS_EXTF_EQ_REW" => some .eqRew
  | "STRINGS_ARITH_BOUND_CONFLICT" => some .bound
  | "STRINGS_DEQ_DISL_STRINGS_SPLIT" | "STRINGS_DEQ_DISL_FIRST_CHAR_STRING_SPLIT" => some .decompose
  | "STRINGS_SSPLIT_CST" => some .csplit
  | "STRINGS_SSPLIT_CST_PROP" => some .cprop
  | "STRINGS_SSPLIT_VAR" => some .split
  | "STRINGS_SSPLIT_VAR_PROP" => some .lprop
  | "STRINGS_N_UNIFY" | "STRINGS_F_UNIFY" => some .unify
  | "STRINGS_N_CONST" | "STRINGS_F_CONST" | "STRINGS_N_EQ_CONF" => some .const
  | "STRINGS_N_ENDPOINT_EMP" | "STRINGS_N_ENDPOINT_EQ" | "STRINGS_F_ENDPOINT_EMP"
  | "STRINGS_F_ENDPOINT_EQ" | "STRINGS_N_NCTN" | "STRINGS_F_NCTN" => some .eq
  | _ => some .sr

def len (t : Node) : Node := Node.mkNode .STRING_LENGTH #[t]
def zero : Node := .const (.integer 0)

private partial def lengthSumLower : Node → Option Int
  | .const (.integer i) => some i
  | .app (.kind .STRING_LENGTH) #[_] => some 0
  | .app (.kind .ADD) cs => cs.foldlM (fun acc t => (acc + ·) <$> lengthSumLower t) 0
  | _ => none

/-- Refute a constant `c` (`v`), equal to `r` by `eq`, below the sum `r` of
constants and string lengths: `(>= r lower)`, for the sum `lower` of its
constants, by the certified arithmetic entailment (`ArithEntail.proveGeq`),
then `r` replaced by `c`, which rewrites to `false`. -/
private def lengthSumConflict (r c : Node) (v : Int) (eq : EqProof) : M Nat := do
  let some lower := lengthSumLower r | throw "not a length sum"
  if lower ≤ v then throw "the constant satisfies the length bound"
  let P := Node.mkNode .GEQ #[r, .const (.integer lower)]
  let some rP := ArithEntail.proveGeq P | throw "a length sum without a bound"
  if rP.1 != Node.mkTrue then throw "a length bound that does not hold"
  let some q := substOne r c eq P | throw "a length bound on another sum"
  let some (_, P') := EqProof.check (← get).A q | throw "a substitution that does not check"
  if (← rewriteC P') != Node.mkFalse then throw "a length bound that does not refute the constant"
  let p := EqProof.trans (.symm (EqProof.ofRw rP)) (.trans q (← rwEq P'))
  return (← litFact (.symm p)).2

/-- The known fact `conc` from the known fact `C` (index `j`): by
`bridge`, or for `false`, by the rewriter on `C`. -/
def conclude (C : Node) (j : Nat) (conc : Node) (R : Array Nat := #[]) : M Nat := do
  let pc := atomProof C j
  if conc == Node.mkFalse then
    -- `C` rewrites to `false`
    let (atom, pol) := match C with
      | .app (.kind .NOT) #[a] => (a, false)
      | a => (a, true)
    -- (`(atom, ¬pol)`: by the rewriter, or for an equality of strings by
    -- cvc5's extended equality rewriting, `rewriteStrEqualityExt`, a certified
    -- rewrite)
    let ra ← rewriteC atom
    let pa ← rwEq atom
    let byRw : Option EqProof :=
      if ra == Node.mkBool (!pol) then some pa
      else if pol && atom.getKind == .EQUAL then do
        let r ← Preprocess.strEqualityExt atom
        if r.1 != Node.mkFalse then none
        some (EqProof.ofRw r)
      else none
    let some v := byRw | throw "a conclusion that is not false"
    -- `(true, false)`, as `(false, true)`
    let contra : EqProof := if pol then .trans (.symm pc) v else .trans (.symm v) pc
    let (_, i) ← litFact (.symm contra)
    return i
  let some q ← bridge C conc | do
    -- by the substitution of the premises `R` in both, then rewriting (cvc5's
    -- `applyPredTransform`): `(conc, D)` and `(C, D)`
    -- (or of one of them: the others may change the terms of the skolems)
    for R' in (if R.size > 1 then #[R] ++ R.map (#[·]) else #[R]) do
      if R'.isEmpty then continue
      let (dc, qc) ← substRw R' conc
      let (dC, qC) ← substRw R' C
      if dc == dC then
        let q : Option EqProof := compose qc (qC.map .symm)
        let (F, i) ← litFact (match q with | some q => .trans q pc | none => pc)
        if F != conc then throw "a conclusion of another form"
        return i
    -- by extended equality rewriting (cvc5's `RW_REWRITE_EQ_EXT`), a certified
    -- rewrite: `(= C C')`, with `C'` the conclusion up to rewriting
    let .app (.kind .EQUAL) #[_, _] := C | throw "a conclusion that does not bridge"
    let some r := Preprocess.strEqualityExt C | throw "a conclusion that does not bridge"
    let C' := r.1
    if C' != conc && (← rewriteC C') != (← rewriteC conc) then throw "a conclusion that does not bridge"
    let pEq : EqProof := EqProof.ofRw r
    -- `(conc, C')`, then `(C', C)`, then `C`
    let toC' : EqProof ← if C' == conc then pure (.symm pEq)
      else pure (.trans (← rwEq conc) (.trans (.symm (← rwEq C')) (.symm pEq)))
    let (F, i) ← litFact (.trans toC' pc)
    if F != conc then throw "a conclusion of another form"
    return i
  let q := match q with
    | some q => EqProof.trans (.symm q) pc
    | none => pc
  let (F, i) ← litFact q
  if F != conc then throw "a conclusion of another form"
  return i

/-- `t` with its purification skolems replaced by the terms they purify, in
turn (cvc5's `SkolemManager::getOriginalForm`), and a proof of `(t, t')`,
each skolem's equality by `skolem_intro`; `none` if `t` has none. -/
partial def purifyOriginalM (t : Node) : StateM (Std.HashMap Key (Option (EqProof × Node))) (Option (EqProof × Node)) := do
  if let some r := (← get).get? ⟨t⟩ then return r
  let r ← match t with
    | .skolem .PURIFY #[u] =>
      let pk : EqProof := EqProof.purify u
      match ← purifyOriginalM u with
      | some (q, u') => pure (some (.trans pk q, u'))
      | none => pure (some (pk, u))
    | .app op cs =>
      if !op.substOk then pure none else do
      let rs ← cs.mapM purifyOriginalM
      if rs.all Option.isNone then pure none
      else pure (some (.congAt t (rs.map (·.map (·.1))), .app op ((cs.zip rs).map fun (c, r) => (r.map (·.2)).getD c)))
    | _ => pure none
  modify (·.insert ⟨t⟩ r)
  return r

def purifyOriginal (t : Node) : Option (EqProof × Node) := ((purifyOriginalM t).run {}).1

/-- `conclude`, or else by the original forms of `C` and `conc`, when they have the
same rewrite: their skolems may purify terms that differ only in skolems. -/
def concludeSplit (C : Node) (j : Nat) (conc : Node) (R : Array Nat) : M Nat := do
  tryCatch (conclude C j conc R) fun err => do
    if !(← get).toSkolem then throw err
    let original (t : Node) : Node × Option EqProof := match purifyOriginal t with
      | some (p, u) => (u, some p)
      | none => (t, none)
    let (C', p) := original C
    let (conc', q) := original conc
    if (← rewriteC C') != (← rewriteC conc') then throw err
    let same := EqProof.trans (← rwEq conc') (.symm (← rwEq C'))
    let toC := (compose (compose q (some same)) (p.map .symm)).getD same
    let (F, i) ← litFact (.trans toC (atomProof C j))
    if F != conc then throw err
    return i

/-- `substRw`, with each equality of `R` used once, in the direction whose side
occurs in the term (the premises' orientation is the equality engine's, not
the one the proof needs). -/
def substRwEither (R : Array Nat) (t : Node) : M (Node × Option EqProof) := do
  let R ← substOrder R
  let A := (← get).A
  let mut cur := t
  let mut acc : Option EqProof := none
  let mut used : Array Nat := #[]
  for _ in [0:R.size + 1] do
    let mut changed := false
    for i in R do
      if used.contains i then continue
      let some (.app (.kind .EQUAL) #[x, y]) := A[i]? | continue
      let (x, y, p) : Node × Node × EqProof :=
        -- (a term is replaced by one it has)
        if occurs x y && occurs y cur && !y.isConst then (y, x, .symm (.assume i))
        else if occurs x cur && !x.isConst then (x, y, .assume i)
        else (y, x, .symm (.assume i))
      if x.isConst then continue
      if let some q := substOne x y p cur then
        let some (_, c') := EqProof.check A q | continue
        cur := c'
        acc := compose acc (some q)
        used := used.push i
        changed := true
    if !changed then break
  let (r, q) ← rwProof cur
  return (r, compose acc q)

/-- The largest expanded conclusion (as a tree) that `byOriginalForms` tries:
original forms can be exponentially larger than their skolems, when the terms
of purification skolems contain others. -/
def originalFormLimit : Nat := 400

/-- The conclusion `conc`, from the premises `R` once their purification
skolems and its own are replaced by their terms (as cvc5's proofs by
substitution and rewriting see them), substituted and rewritten. -/
def byOriginalForms (R : Array Nat) (conc : Node) : M Nat := do
  let catom := match conc with
    | .app (.kind .NOT) #[a] => a
    | a => a
  if (purifyOriginal catom).isNone then throw "a conclusion that does not rewrite"
  let A := (← get).A
  -- the premises' equalities, in original form, as known facts
  let mut R' : Array Nat := #[]
  for i in R do
    let some (.app (.kind .EQUAL) #[a, b]) := A[i]? | continue
    match purifyOriginal a, purifyOriginal b with
    | none, none => R' := R'.push i
    | pa, pb =>
      let qa := pa.map (·.1)
      let qb := pb.map (·.1)
      let q : EqProof := match qa, qb with
        | some qa, some qb => .trans (.symm qa) (.trans (.assume i) qb)
        | some qa, none => .trans (.symm qa) (.assume i)
        | none, some qb => .trans (.assume i) qb
        | none, none => .assume i
      let (_, _, j) ← eqFact q
      R' := R'.push j
  let (atom, pol) := match conc with
    | .app (.kind .NOT) #[a] => (a, false)
    | a => (a, true)
  -- only a conclusion about purification skolems needs their original forms
  let some (pq, atom') := purifyOriginal atom | throw "a conclusion that does not rewrite"
  let pc := some pq
  if !treeSizeAtMost originalFormLimit atom' then throw "a conclusion that does not rewrite"
  let (r, q) ← substRw R' atom'
  if r != Node.mkBool pol then throw "a conclusion that does not rewrite"
  let some q := compose pc q | throw "a conclusion that does not rewrite"
  let (F, i) ← litFact q
  if F != conc then throw "a conclusion of another form"
  return i

/-- The known equality `E` (at `e`) between terms whose heads are constants of
different lengths that agree on the shorter, without it: the longer is split
(`splice`), then `concat_eq`, in turn (`fuel` times). -/
partial def stripConstants (E : Node) (e : Nat) (rev : Bool) (fuel : Nat) : M (Node × Nat) := do
  if fuel == 0 then return (E, e)
  let .app (.kind .EQUAL) #[t, s] := E | return (E, e)
  let some wt := (head? t rev).bind word? | return (E, e)
  let some ws := (head? s rev).bind word? | return (E, e)
  let l := min wt.length ws.length
  if l == 0 || wt.length == ws.length then return (E, e)
  let pre (w : List Nat) := if rev then w.drop (w.length - l) else w.take l
  if pre wt != pre ws then return (E, e)
  let (_, e₁) ← splice e l rev
  let (_, _, e₂) ← eqFact (.symm (.assume e₁))
  let (_, e₃) ← splice e₂ l rev
  let (E', e') ← concatEq rev e₃
  stripConstants E' e' rev (fuel - 1)

/-- The known fact `conc` as a part of the known literal `m`, with the
substitution of the known equalities `R` and rewritten (cvc5's `applyPredElim`,
then `convertAndElim`): the rewrite is a conjunction one of whose conjuncts is
`conc` (`and_elim`), or the negation of a disjunction one of whose disjuncts
is the negation of `conc` (`not_or_elim`). The solver sends each part as a
fact of its own (`sendInternalInference`): a `STRINGS_EXTF_D` whose last
premise rewrites to `(not (or (= x "") (str.in_re x R)))` infers
`(not (str.in_re x R))`. -/
def partOfPremise (R : Array Nat) (m : Nat) (conc : Node) : M (Option Nat) := do
  let some src := (← get).A[m]? | return none
  let (atom, pol) := match src with
    | .app (.kind .NOT) #[a] => (a, false)
    | a => (a, true)
  let rc ← rewriteC conc
  let isConc (l : Node) : M Bool := do return l == conc || (← rewriteC l) == rc
  let finish (F : Node) (i : Nat) : M Nat := if F == conc then pure i else conclude F i conc
  for subst in [substRw R, substRwEither R] do
    let (t, qt) ← subst atom
    -- `(t, pol)`, which gives the literal `L`
    let pa : EqProof := match qt with
      | some q => .trans (.symm q) (atomProof src m)
      | none => atomProof src m
    let L := if pol then t else Node.notNode t
    match L with
    | .app (.kind .AND) cs =>
      for h : k in [0:cs.size] do
        if ← isConc cs[k] then
          let (_, j) ← litFact pa
          let (F, i) ← andElim k j
          return some (← finish F i)
    | .app (.kind .NOT) #[.app (.kind .OR) ds] =>
      for h : k in [0:ds.size] do
        let nd := match ds[k] with
          | .app (.kind .NOT) #[a] => a
          | d => Node.notNode d
        if ← isConc nd then
          let (_, j) ← litFact pa
          let (F, i) ← notOrElim k j
          -- (`(not (not d))`, for a disjunct that is a negation)
          let (F, i) ← match F with
            | .app (.kind .NOT) #[.app (.kind .NOT) #[_]] => notNotElim i
            | _ => pure (F, i)
          return some (← finish F i)
    | _ => pure ()
  return none

/-- The steps of the inference from the known premises: the main equality
`m` (oriented by `flip`), in the direction `rev`. The index of `conc`. -/
def coreSteps (k : Kind) (n : Nat) (m : Nat) (flip rev : Bool) (conc : Node) : M Nat := do
  let A := (← get).A
  if k == .ctn then
    let isContains (l : Node) : Bool := match l with
      | .app (.kind .STRING_CONTAINS) _ => true
      | .app (.kind .NOT) #[.app (.kind .STRING_CONTAINS) _] => conc != Node.mkFalse
      | _ => false
    let some i := (List.range n).find? (fun i => isContains A[i]!)
      | throw "no str.contains"
    let atom := match A[i]! with
      | .app (.kind .NOT) #[a] => a
      | a => a
    let (C, j) ← eagerBranch atom i
    if conc == Node.mkFalse then
      -- (`STRINGS_CTN_DECOMPOSE`) a negative `str.contains` that, with this
      -- equality and the premises', rewrites to `true`
      let R := ((List.range n).filter fun i => match A[i]! with
        | .app (.kind .EQUAL) _ => true
        | _ => false).toArray.push j
      for m in [0:n] do
        let .app (.kind .NOT) #[a] := A[m]! | continue
        let (t, qt) ← substRw R a
        if t != Node.mkTrue then continue
        let some qt := qt | continue
        let (_, i) ← litFact (.symm (.trans (.symm qt) (atomProof A[m]! m)))
        return i
      throw "no str.contains that rewrites to true"
    if C == conc then return j
    let some q ← bridgeSkolems C conc | throw "a reduction of another form"
    let (F, i) ← litFact (.trans (.symm q) (atomProof C j))
    if F != conc then throw "a conclusion of another form"
    return i
  if k == .bound then
    for m in (List.range n).reverse do
      let .app (.kind .EQUAL) #[a, b] := A[m]! | continue
      let (x, c, p) : Node × Node × EqProof :=
        if b.isConst then (a, b, .assume m) else (b, a, .symm (.assume m))
      let .const (.integer v) := c | continue
      -- the length, of the term its skolem purifies, rewritten: `(x, r)`
      let (x', q₁) : Node × Option EqProof := match x with
        | .app (.kind .STRING_LENGTH) #[y] => match purifyEq y with
          | some (u, pk) => (Node.mkNode .STRING_LENGTH #[u], some (.congAt x #[some pk]))
          | none => (x, none)
        | _ => (x, none)
      let introduced := ArithEntail.lengthIntroRw x'
      let toConst (q₂ : Option EqProof) := match compose q₁ q₂ with
        | some q => EqProof.trans (.symm q) p
        | none => p
      let bound ← try
        some <$> lengthSumConflict introduced.1 c v (toConst (some (EqProof.ofRw introduced)))
        catch _ => pure none
      if let some i := bound then return i
      let (r, q₂) ← rwProof x'
      let toC := toConst q₂
      -- At least one more, or at most one less, by a certified length bound.
      for lower in [true, false] do
        let d := if lower then Node.mkNode .SUB #[r, .const (.integer (v + 1))]
          else Node.mkNode .SUB #[.const (.integer (v - 1)), r]
        let P := Node.mkNode .GEQ #[d, zero]
        let some rP := ArithEntail.proveGeq P | continue
        let pP := EqProof.ofRw rP
        if (EqProof.check A pP).isNone then continue
        let some qd := substOne r c toC P | continue
        let some (_, P') := EqProof.check A qd | continue
        if (← rewriteC P') != Node.mkFalse then continue
        let (_, i) ← litFact (.symm (.trans (.symm pP) (.trans qd (← rwEq P'))))
        return i
    throw "no length beyond its bound"
  if k == .eqRew then
    for m in (List.range n).reverse do
      let R := ((List.range n).filter fun i => i != m && match A[i]! with
        | .app (.kind .EQUAL) _ => true
        | _ => false).toArray
      let src := A[m]!
      -- A negated predicate conflicts when its atom rewrites to true.
      if let .app (.kind .NOT) #[atom] := src then
        if conc != Node.mkFalse then continue
        let (r, q) ← do
          let (r, q) ← substRw R atom
          if r.isConst then pure (r, q) else substRwEither R atom
        -- (or to an equality whose extended rewrite is that value)
        let (r, q) ← match r with
          | .app (.kind .EQUAL) _ => match Preprocess.strEqualityExt r with
            | some e => do
                let (v, qv) ← rwProof e.1
                pure (v, compose (compose q (some (EqProof.ofRw e))) qv)
            | none => pure (r, q)
          | _ => pure (r, q)
        if r != Node.mkTrue then continue
        let some q := q | continue
        let (_, i) ← litFact (.trans (.symm (atomProof src m)) q)
        return i
      -- A positive predicate, including regex membership, may rewrite to
      -- a conjunction. Its conjuncts are facts of the core inference.
      let substitutions : List (Node → M (Node × Option EqProof)) :=
        [fun t => liftM (extfRewrite A R.toList 1 1 t), substRw R, substRwEither R]
      for subst in substitutions do
        let (t, qt) ← subst src
        let proof := atomProof src m
        let pt : EqProof := match qt with
          | some q => .trans (.symm q) proof
          | none => proof
        -- `(t, true)`, then the extended rewrite of `t`, and its rewrite
        let (c, p) ← match Preprocess.strEqualityExt t with
          | none => pure (t, pt)
          | some r => do
            let q : EqProof := EqProof.ofRw r
            let (c, q') ← rwProof r.1
            let q := match q' with
              | some q' => EqProof.trans q q'
              | none => q
            pure (c, EqProof.trans (.symm q) pt)
        if c == Node.mkFalse then
          -- (`(false, true)`)
          if conc != Node.mkFalse then continue
          let (_, i) ← litFact p
          return i
        let parts := match c with
          | .app (.kind .AND) cs => cs
          | c => #[c]
        let rc ← rewriteC conc
        let mut found : Option Nat := none
        for h : i in [0:parts.size] do
          let l := parts[i]
          if l == conc || (← rewriteC l) == rc then
            found := some i
            break
        if let some k := found then
          let p : EqProof := if parts.size > 1 then .andElim k p else p
          let (F, i) ← litFact p
          if F == conc then return i
          return ← conclude F i conc
        if conc == Node.mkFalse then continue
        -- The inferred fact may use a different representative of a term
        -- that was replaced while rewriting the premise.
        let (target, q) ← subst conc
        if q.isNone then continue
        for h : i in [0:parts.size] do
          let some eq ← sameRw target parts[i] | continue
          let some toPart := compose q eq | continue
          let partProof : EqProof := if parts.size > 1 then .andElim i p else p
          return (← litFact (.trans toPart partProof)).2
    throw "no premise whose extended rewrite is the conclusion"
  if k == .decompose then
    let (x, l) ← match (A[0]? : Option Node) with
      | some (Node.app (.kind .GEQ) #[.app (.kind .STRING_LENGTH) #[x], l]) => pure (x, l)
      | _ => throw "no length premise"
    let P := Node.mkNode .GEQ #[l, zero]
    -- The rewriter, then the certified length-bound procedure.
    let nonneg : EqProof ← if (← rewriteC P) == Node.mkTrue then rwEq P
      else match ArithEntail.proveGeq P with
        | some r => pure (EqProof.ofRw r)
        | none => throw "a length that is not known to be nonnegative"
    let some _ := EqProof.check A nonneg | throw "a length that is not known to be nonnegative"
    let (_, i) ← litFact nonneg
    let (C, j) ← decomposeAt x l i 0
    if C == conc then return j
    let some q ← bridgeSkolems C conc | throw "a decomposition of another form"
    let (F, i) ← litFact (.trans (.symm q) (atomProof C j))
    if F != conc then throw "a conclusion of another form"
    return i
  if k == .extf || k == .cycle then
    if let some q ← extfProof A n conc (if k == .cycle then 0 else 1) then
      let (F, i) ← litFact q
      if F == conc then return i
    if k == .cycle then throw "a cycle whose disequality did not follow by rewriting"
  if (k == .sr || k == .extf) && conc != Node.mkFalse then
    -- the conclusion, with the substitution of the premises, rewrites to `true`
    let R := ((List.range n).filter fun i => match A[i]! with
      | .app (.kind .EQUAL) #[_, _] => true
      | _ => false).toArray
    nonEmptyLengths
    let some q ← deriveLit R conc | do
      let (atom, pol) := match conc with
        | .app (.kind .NOT) #[a] => (a, false)
        | a => (a, true)
      let (r, q) ← do
        let (r, q) ← substRw R atom
        if r == Node.mkBool pol then pure (r, q) else substRwEither R atom
      -- else a part of the last premise, the main one (cvc5's proof of
      -- `STRINGS_EXTF_D`), or by the original forms of the skolems
      let other : M Nat := do
        if 0 < n then
          if let some i ← partOfPremise (R.filter (· != n - 1)) (n - 1) conc then return i
        byOriginalForms R conc
      if r != Node.mkBool pol then return ← other
      let some q := q | return ← other
      let (F, i) ← litFact q
      if F != conc then throw "a conclusion of another form"
      return i
    let (F, i) ← litFact q
    if F != conc then throw "a conclusion of another form"
    return i
  let some (.app (.kind .EQUAL) #[a, b]) := A[m]? | throw "a main equality that is not one"
  let keepVars := (← get).keepVars
  let R := ((List.range n).filter fun i => i != m && match A[i]! with
    | .app (.kind .EQUAL) #[x, _] => Strings.isStringLike x && !(keepVars && x.getKind == .VARIABLE)
    | _ => false).toArray
  nonEmptyLengths
  -- the main equality, with the substitution and rewritten
  let (t, qa) ← substRw R (if flip then b else a)
  let (s, qb) ← substRw R (if flip then a else b)
  let main : EqProof := if flip then .symm (.assume m) else .assume m
  let q := compose (qa.map .symm) (compose (some main) qb)
  let (_, _, e₀) ← eqFact (q.getD main)
  if t == s then throw "a main equality that is trivial"
  if k == .sr then return ← conclude (Node.eqNode t s) e₀ conc R
  -- the common prefix stripped
  let (E, e) ← concatEq rev e₀
  if k == .eq then
    return ← tryCatch (conclude E e conc R) fun err => do
      -- the heads of the same length unified (`concat_unify`), replaced, and
      -- the common end stripped again, as cvc5's proof does (once: each
      -- attempt costs a length derivation and a substitution)
      let mut cur := (E, e)
      for _ in [0:1] do
        let .app (.kind .EQUAL) #[t₁, s₁] := cur.1 | throw err
        let some ht := head? t₁ rev | throw err
        let some hs := head? s₁ rev | throw err
        if ht == hs then throw err
        -- (a constant or a unit against a term, whose length the premises fix,
        -- or two terms whose lengths a premise equates)
        let lenEq := (← get).A.any fun l => l == Node.eqNode (len ht) (len hs) || l == Node.eqNode (len hs) (len ht)
        if (word? ht).isNone && (word? hs).isNone && ht.getKind != .SEQ_UNIT && hs.getKind != .SEQ_UNIT && !lenEq then
          throw err
        let li ← lengthFact R (Node.eqNode (len ht) (len hs))
        let (_, u) ← concatUnify rev cur.2 li
        let some qt := substOne ht hs (.assume u) t₁ | throw err
        let (_, _, e') ← eqFact (.trans (.symm qt) (.assume cur.2))
        cur ← concatEq rev e'
        if let .ok i ← tryCatch (Except.ok <$> conclude cur.1 cur.2 conc R) (fun e => pure (.error e)) then
          return i
      throw err
  -- (constants of different lengths at the heads agree on the shorter)
  let (E, e) ← if k == .const then pure (E, e) else stripConstants E e rev 8
  let .app (.kind .EQUAL) #[t₁, s₁] := E | throw "concat_eq without an equality"
  let some ht := head? t₁ rev | throw "no head"
  let some hs := head? s₁ rev | throw "no head"
  match k with
  | .const =>
    -- constants of the same length at the heads, which differ
    let some wt := word? ht | throw "no constant head"
    let some ws := word? hs | throw "no constant head"
    let l := min wt.length ws.length
    -- `(= t s')`, then `(= s' t)`, then `(= s' t')`
    let (_, e₁) ← splice e l rev
    let (_, _, e₂) ← eqFact (.symm (.assume e₁))
    let (E, e₃) ← splice e₂ l rev
    let .app (.kind .EQUAL) #[x, y] := E | throw "no equality"
    let some hx := head? x rev | throw "no head"
    let some hy := head? y rev | throw "no head"
    let li ← lengthFact R (Node.eqNode (len hx) (len hy))
    let (C, c) ← concatUnify rev e₃ li
    conclude C c conc R
  | .csplit | .cprop =>
    -- the non-constant at the head of `t`, the constant at the head of `s`
    let (e, ht, hs) ← if (word? ht).isSome && (word? hs).isNone then do
        let (_, _, e') ← eqFact (.symm (.assume e))
        pure (e', hs, ht)
      else pure (e, ht, hs)
    let e ← if k == .csplit then pure (← splice e 1 rev).2 else pure e
    let _ := hs
    let li ← lengthFact R (Node.notNode (Node.eqNode (len ht) zero))
    let (C, c) ← if k == .csplit then concatCsplit rev e li
      else concatCprop rev e li
    concludeSplit C c conc R
  | .split =>
    let li ← lengthFact R (Node.notNode (Node.eqNode (len ht) (len hs)))
    let (C, c) ← concatSplit rev e li
    concludeSplit C c conc R
  | .lprop =>
    let li ← lengthFact R (Node.mkNode .GT #[len ht, len hs])
    let (C, c) ← concatLprop rev e li
    conclude C c conc R
  | .unify =>
    let unify (ht hs : Node) (e : Nat) : M Nat := do
      let li ← lengthFact R (Node.eqNode (len ht) (len hs))
      let (C, c) ← concatUnify rev e li
      conclude C c conc R
    tryCatch (unify ht hs e) fun err => do
      -- Substitution and rewriting can join the desired constant with the
      -- adjacent constant. Expose the original boundary before unifying.
      let .app (.kind .EQUAL) #[x, y] := conc | throw err
      let some w := word? x <|> word? y | throw err
      let l := w.length
      let splitLeft := (word? ht).any (·.length > l)
      let splitRight := (word? hs).any (·.length > l)
      if l == 0 || !(splitLeft || splitRight) then throw err
      let e₁ ← if splitRight then (·.2) <$> splice e l rev else pure e
      let (_, _, e₂) ← eqFact (.symm (.assume e₁))
      let (E, e₃) ← if splitLeft then splice e₂ l rev else pure ((← get).A[e₂]!, e₂)
      let .app (.kind .EQUAL) #[t, s] := E | throw err
      let some ht := head? t rev | throw err
      let some hs := head? s rev | throw err
      unify ht hs e₃
  | .eq | .sr | .extf | .cycle | .ctn | .decompose | .eqRew | .bound => throw "unreachable"

/-- The premises as a formula: their conjunction, or the one premise. -/
def premiseFormula (P : Array Node) : Node :=
  if h : P.size = 1 then P[0] else Node.mkNode .AND P

/-- The premises `P` as known facts, from the one assumption
`premiseFormula P`: itself, or each of its conjuncts. -/
def assumePremises (P : Array Node) : M (Array Nat) := do
  if P.size == 1 then return #[← known P[0]! (.assume 0)]
  let mut out := #[]
  for i in [0:P.size] do
    out := out.push (← known P[i]! (.fromTrue (.andElim i (.assume 0))))
  return out

/-- `(=> h conc)` with its certificate, from the known fact `c`, which is
`conc`, proven under the assumption `h` alone (`EqProof.implies`), checked. -/
def closeImplies (h conc : Node) (c : Nat) : M (Node × EqProof) := do
  let k ← get
  if k.A[c]? != some conc then throw "a conclusion of another form"
  let F := Node.mkNode .IMPLIES #[h, conc]
  let p := EqProof.implies h conc (k.pf[c]?.getD (.assume c))
  if EqProof.check #[] p != some (EqProof.assumptionEq F) then throw "a proof that does not check"
  return (F, p)

/-- The intersection inferences (`STRINGS_RE_INTER_INCLUDE`, `_CONF`, `_INFER`),
as cvc5's `InferProofCons`: each membership of the premises as a positive one
(a negative one is a membership in the complement, by their rewrites), over
the first one's string (by the premises' equalities), their intersection by
`re_inter`: `C`, the membership in the intersection, with the certificate of
`(=> (premiseFormula P) C)`. Its rewrite to the conclusion (`false`) is left to
the rewriter (`proveFrom`). -/
def proveReInter (P : Array Node) : RwS (Option (Node × Node × EqProof)) := do
  if P.isEmpty then return none
  let h := premiseFormula P
  let act : M (Node × Node × EqProof) := do
    let facts ← assumePremises P
    -- the premises' equalities, as proofs between their sides
    let eqs : Array (Node × Node × Nat) := (P.zip facts).filterMap fun (l, i) => match l with
      | .app (.kind .EQUAL) #[a, b] => some (a, b, i)
      | _ => none
    let some x := P.findSome? fun l => match l with
        | .app (.kind .STRING_IN_REGEXP) #[a, _] => some a
        | .app (.kind .NOT) #[.app (.kind .STRING_IN_REGEXP) #[a, _]] => some a
        | _ => none
      | throw "no membership"
    let toX (a : Node) : Option EqProof :=
      if a == x then none
      else eqs.findSome? fun (l, r, i) =>
        if l == a && r == x then some (EqProof.assume i)
        else if r == a && l == x then some (.symm (.assume i)) else none
    let mut mems : Array (Node × Nat) := #[]
    for (l, i) in P.zip facts do
      let (a, r, pa) ← match l with
        | .app (.kind .STRING_IN_REGEXP) #[a, r] => pure (a, r, atomProof l i)
        | .app (.kind .NOT) #[.app (.kind .STRING_IN_REGEXP) #[a, r]] =>
          -- `(str.in_re a (re.comp r))`, which has the rewrite of `(not atom)`
          let tgt := Node.mkNode .STRING_IN_REGEXP #[a, Node.mkNode .REGEXP_COMPLEMENT #[r]]
          if (← rewriteC tgt) != (← rewriteC l) then throw "a complement that does not rewrite"
          let notTrue : EqProof := .trans (.congAt l #[some (atomProof l i)]) (.rw (Node.notNode Node.mkFalse))
          let (_, j) ← litFact (.trans (← rwEq tgt) (.trans (.symm (← rwEq l)) notTrue))
          pure (a, Node.mkNode .REGEXP_COMPLEMENT #[r], atomProof tgt j)
        | _ => continue
      let m := Node.mkNode .STRING_IN_REGEXP #[a, r]
      -- over `x`
      let (_, j) ← match toX a with
        | none => litFact pa
        | some q => litFact (.trans (.symm (.congAt m #[some q, none])) pa)
      mems := mems.push (Node.mkNode .STRING_IN_REGEXP #[x, r], j)
    let some (first, j₀) := mems[0]? | throw "no membership"
    let mut cur := (first, j₀)
    for k in [1:mems.size] do
      let (_, jk) := mems[k]!
      cur ← combineMemberships true cur.2 jk
    if (← rewriteC cur.1) != Node.mkFalse then throw "an intersection that is not empty"
    return (cur.1, ← closeImplies h cur.1 cur.2)
  match ← act.runC {} with
  | .ok (r, _) => return some r
  | .error _ => return none

/-- A conflict of an equality `(= t c)` between a concatenation `t` and a
constant `c` that `t`'s constant components do not fit in, in order
(`STRINGS_F_NCTN`, `STRINGS_N_NCTN`), as cvc5's proof: each component in its
own constant's regular expression (`re-in-cstring`) or in `(re.* re.allchar)`
(`re-in-sigma-star`), so `t` in their concatenation (`re_concat`), so `c` (by
the equality), which evaluates to `false`. -/
def proveNctn (P : Array Node) : RwS (Option (Node × EqProof)) := do
  let #[h] := P | return none
  let .app (.kind .EQUAL) #[a, b] := h | return none
  let (t, c, flip) := if a.isConst then (b, a, true) else (a, b, false)
  if !c.isConst || t.getKind != .STRING_CONCAT then return none
  let act : M (Node × EqProof) := do
    let e ← known h (.assume 0)
    let mut mems : Array Nat := #[]
    for x in t.getChildren do
      let (_, j) ← if let .const (.string w) := x then do
          let some r := byLiteralInRe w w | throw "literal membership could not be certified"
          litFact (EqProof.ofRw r)
        else do
          let m := ReSigma.membership x (ReSigma.star ReSigma.allchar)
          if h : TRule.reInSigmaStar.Ok [x] m Node.mkTrue then
            litFact (.ofStatic (.template .reInSigmaStar [x] false) m Node.mkTrue h)
          else throw "invalid sigma-star membership"
      mems := mems.push j
    let some m := mems[0]? | throw "empty concatenation"
    let mut m := m
    for j in mems.extract 1 mems.size do
      m := (← combineMemberships false m j).2
    let some Mt@(.app (.kind .STRING_IN_REGEXP) #[t', R]) := (← get).A[m]? | throw "expected a membership"
    let some align ← sameRw t t' | throw "failed to reassociate concatenation"
    let Mc := Node.mkNode .STRING_IN_REGEXP #[c, R]
    -- `(c, t)`, then the membership of `t`
    let ct : EqProof := if flip then .assume e else .symm (.assume e)
    let (_, j) ← litFact (.trans (.congAt Mc #[compose (some ct) align, none]) (atomProof Mt m))
    let f ← conclude Mc j Node.mkFalse
    closeImplies h Node.mkFalse f
  match ← act.runC {} with
  | .ok (r, _) => return some r
  | .error _ => return none

/-- The inference is one of intersections (`proveReInter`). -/
def isReInter (id : String) : Bool :=
  id == "STRINGS_RE_INTER_INCLUDE" || id == "STRINGS_RE_INTER_CONF" || id == "STRINGS_RE_INTER_INFER"

/-- The inference may have a proof (`prove`). -/
def provable (id : String) (P : Array Node) : Bool :=
  !P.isEmpty && (id == "STRINGS_UNIT_INJ" || (kindOf id).isSome)

/-- **A certificate of `(=> (premiseFormula P) conc)`** for the core inference
`id`: the formula, and a proof of it (`EqProof.implies`), checked. -/
def prove (id : String) (P : Array Node) (conc : Node) : RwS (Option (Node × EqProof)) := do
  -- the injectivity of `seq.unit`
  if id == "STRINGS_UNIT_INJ" then
    let #[h] := P | return none
    let act : M (Node × EqProof) := do
      let p ← known h (.assume 0)
      let .app (.kind .EQUAL) #[.app (.kind .SEQ_UNIT) #[x], .app (.kind .SEQ_UNIT) #[y]] := h
        | throw "expected an equality of units"
      let L := Node.mkNode .IMPLIES #[StringsInference.unitEq x y, Node.eqNode x y]
      if hok : (StringsInference.unitEq x y).checkedBool ∧
          QuantFreeVars.closed (StringsInference.unitEq x y) = true ∧ (Node.eqNode x y).checkedBool then
        let q := EqProof.ofStatic (.seqUnitInj x y) Node.mkTrue L
          ⟨rfl, rfl, hok.1, hok.2.1, hok.2.2⟩
        let (_, c) ← lemmaFact L (.symm q) [p]
        closeImplies h conc c
      else throw "invalid unit equality"
    match ← act.runC {} with
    | .ok (r, _) => return some r
    | .error _ => return none
  if (id == "STRINGS_F_NCTN" || id == "STRINGS_N_NCTN") && conc == Node.mkFalse then
    if let some r ← proveNctn P then return some r
  let some k := kindOf id | return none
  if P.isEmpty then return none
  let h := premiseFormula P
  -- a prefix conflict: each membership in a concatenation gives the equality
  -- of its unfolding (`re_unfold_pos`, then its first conjunct), as cvc5's
  -- proof does; they are known facts after the premises
  let isPrefix := id == "STRINGS_PREFIX_CONFLICT" || id == "STRINGS_PREFIX_CONFLICT_MIN"
  let unfolds : Array (Nat × Bool) := if !isPrefix then #[] else
    (List.range P.size).toArray.filterMap fun i => match P[i]! with
      | m@(.app (.kind .STRING_IN_REGEXP) #[_, .app (.kind .REGEXP_CONCAT) _]) =>
        match Strings.reduceRegExpPos m with
        | some (.app (.kind .AND) _) => some (i, true)
        | some (.app (.kind .EQUAL) _) => some (i, false)
        | _ => none
      | _ => none
  let derived : Array Nat := Id.run do
    let mut out := #[]
    let mut next := P.size
    for (_, isAnd) in unfolds do
      if isAnd then
        out := out.push (next + 1)
        next := next + 2
      else
        out := out.push next
        next := next + 1
    return out
  let total := P.size + unfolds.foldl (fun a (_, isAnd) => a + (if isAnd then 2 else 1)) 0
  let mains := ((List.range P.size).filter fun i => match P[i]! with
    | .app (.kind .EQUAL) #[x, _] => Strings.isStringLike x
    | _ => false) ++ derived.toList
  -- (from the last: the solver gives the equality it infers from after those that
  -- explain it)
  let mains := mains.reverse
  let tries := mains.flatMap fun m => [false, true].flatMap fun rev => [false, true].map fun flip => (k, m, rev, flip)
  -- (substitution and rewriting: for a conflict, each main equality; else once)
  let srTries := if conc == Node.mkFalse then mains.map fun m => (Kind.sr, m, false, false) else [(Kind.sr, 0, false, false)]
  let tries := if k == .sr then srTries
    else if k == .extf then [(k, 0, false, false)]
    else if k == .cycle then (k, 0, false, false) :: srTries
    else if k == .bound then (k, 0, false, false) :: srTries
    else if k == .ctn || k == .decompose || k == .eqRew then [(k, 0, false, false)] else tries ++ srTries
  -- (the second order only for small inferences: an attempt can be costly)
  let orders : List Known := if P.size ≤ 8 then [{}, { largest := true }, { largest := true, byReplaced := true }]
    else [{}]
  let orders := if k == .eq then orders ++ [{ keepVars := true }] else orders
  let orders := if k == .csplit || k == .split then orders ++ [{ largest := true, toSkolem := true }] else orders
  for cfg in orders do
   for (k, m, rev, flip) in tries do
    let act : M (Node × EqProof) := do
      let _ ← assumePremises P
      for (i, isAnd) in unfolds do
        let (_, j) ← reUnfoldPos i
        if isAnd then let _ ← andElim 0 j
      let c ← coreSteps k total m flip rev conc
      closeImplies h conc c
    match ← act.runC cfg with
    | .ok (r, _) => return some r
    | .error _ => pure ()
  return none

/-! ## Using the proofs -/

/-- A proof of `((and l₁ … lₙ), true)` (of `(l₁, true)` for one) from proofs of
each `(lᵢ, true)`: congruence, then the rewrite of `(and true … true)`. -/
def andIntro (P : Array Node) (ps : Array EqProof) : Option EqProof := do
  if P.size != ps.size || P.isEmpty then none
  if h : ps.size = 1 then return ps[0]
  let F := premiseFormula P
  let t := Node.mkNode .AND (P.map fun _ => Node.mkTrue)
  some (.trans (.congAt F (ps.map some)) (.rw t))

/-- A proof of `(C, true)` from one of `(F, true)`, for `F = (=> H C)`, and one
of `(H, true)`: congruence gives `((=> true C), true)`, which has the rewrite
of `C`. -/
def modusPonens (F : Node) (pF pH : EqProof) : RwS (Option EqProof) := do
  let .app (.kind .IMPLIES) #[_, C] := F | return none
  let t := Node.mkNode .IMPLIES #[Node.mkTrue, C]
  if (← rewriteC t) != (← rewriteC C) then return none
  let q : EqProof := .trans (.symm (.congAt F #[some pH, none])) pF
  return some (.trans (.trans (← rwEq C) (.symm (← rwEq t))) q)

/-- A proof of the conclusion of a core inference, from its certificate (`prove`)
and proofs of `(pᵢ, true)` for its premises `P`. -/
def proveFromProof (proof : Option (Node × EqProof)) (P : Array Node) (ps : Array EqProof) :
    RwS (Option EqProof) := do
  let some (F, pF) := proof | return none
  let some pH := andIntro P ps | return none
  modusPonens F pF pH

/-- A proof of `(conc, true)` from proofs of `(pᵢ, true)` for the premises `P`
of the core inference `id`. -/
def proveFrom (id : String) (P : Array Node) (ps : Array EqProof) (conc : Node) : RwS (Option EqProof) := do
  if isReInter id then
    if conc != Node.mkFalse then return none
    let some (C, c) ← proveReInter P | return none
    let some q ← proveFromProof (some c) P ps | return none
    -- `(false, C)`, then `(C, true)`
    return some (.trans (.symm (← rwEq C)) q)
  proveFromProof (← prove id P conc) P ps

/-- The certificate of `(=> h conc)`, for `h` the conjunction of `E`, from a
proof of `(conc, true)` (`(x, false)` for `conc` the negation of `x`) from `E`. -/
def discharge (E : Array Node) (h conc : Node) (q : EqProof) : RwS (Option (Node × EqProof)) := do
  let act : M (Node × EqProof) := do
    let _ ← assumePremises E
    let (F, c) ← litFact q
    if F != conc then throw "a conclusion of another form"
    closeImplies h conc c
  match ← act.runC {} with
  | .ok (r, _) => return some r
  | .error _ => return none

end Telos.Solver.Strings.InferProofCons
