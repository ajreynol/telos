import Telos.Solver.Theory.ProofStepBuffer
import Telos.Preprocess.Theory.StringsStaticRewrite
import Telos.Solver.Theory.Strings.RegexpOperation
import Telos.Solver.Theory.Strings.Reduce

/-!
# Steps of the proofs of the string inferences

The part of cvc5's `InferProofCons` (`strings/infer_proof_cons.cpp`) that
`InferProofCons.lean` builds its proofs of: terms and their rewrites, the
substitution of known equalities, the length premises, the core rules of strings
(`concat_eq`, `concat_unify`, …) on known facts, and the splitting of constants.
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
partial def extfSubst (eqs : Std.HashMap Key (Node × Nat))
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

def extfRewrite (A : Array Node) (indices : List Nat) (minDepth maxDepth : Nat) (t : Node) :
    RwS (Node × Option EqProof) := do
  let eqs := indices.foldl (init := ({} : Std.HashMap Key (Node × Nat))) fun eqs i =>
    match A[i]! with
    | .app (.kind .EQUAL) #[lhs, rhs] =>
      if eqs.contains ⟨lhs⟩ then eqs else eqs.insert ⟨lhs⟩ (rhs, i)
    | _ => eqs
  let result := (extfSubst eqs minDepth maxDepth 0 t).run' {}
  let (u, q) ← rwProof ((result.map (·.1)).getD t)
  return (u, compose (result.map (·.2)) q)

def extfProof (A : Array Node) (n : Nat) (conc : Node) (maxDepth : Nat) : RwS (Option EqProof) := do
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

end Telos.Solver.Strings.InferProofCons
