import Telos.Solver.Theory.Strings.InferProofSteps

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

/-! ## The inferences -/

/-- The rule of an inference, and whether it is a conflict of constants. -/
inductive Kind where
  /-- `STRINGS_F_CONST` again: a conflict of the flat forms. -/
  | flat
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
  if k == .flat then
    -- the heads of the main equality as it is, whose lengths the premises
    -- equate, unified in turn (`concat_unify`), until what is left rewrites to
    -- `false` with the substitution (cvc5's `convertFlatForm`): the
    -- substitution first could join a head with the constant after it
    let (_, _, e₀) ← eqFact main
    let mut cur ← concatEq rev e₀
    for _ in [0:8] do
      let .app (.kind .EQUAL) #[t₁, s₁] := cur.1 | throw "no equality"
      let some ht := head? t₁ rev | throw "no head"
      let some hs := head? s₁ rev | throw "no head"
      -- (the premise itself: a substitution can rewrite it to another form)
      let A := (← get).A
      let li ← match A.findIdx? (· == Node.eqNode (len ht) (len hs)) with
        | some i => pure i
        | none => match A.findIdx? (· == Node.eqNode (len hs) (len ht)) with
          | some i => (·.2.2) <$> eqFact (.symm (.assume i))
          | none => lengthFact R (Node.eqNode (len ht) (len hs))
      let (_, u) ← concatUnify rev cur.2 li
      let some qt := substOne ht hs (.assume u) t₁ | throw "no occurrence of the head"
      let (_, _, e₁) ← eqFact (.trans (.symm qt) (.assume cur.2))
      cur ← concatEq rev e₁
      let .app (.kind .EQUAL) #[t₂, s₂] := cur.1 | throw "no equality"
      -- (or with one premise: `x = c` is lost once `x = y` replaces `x`)
      for R' in #[R] ++ R.map (#[·]) do
        let act : M Nat := do
          let (t₃, q₁) ← substRw R' t₂
          let (s₃, q₂) ← substRw R' s₂
          let rest := (compose (q₁.map .symm) (compose (some (.assume cur.2)) q₂)).getD (.assume cur.2)
          conclude (Node.eqNode t₃ s₃) (← eqFact rest).2.2 conc R
        if let .ok i ← tryCatch (Except.ok <$> act) (fun e => pure (.error e)) then return i
    throw "flat forms that do not conflict"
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
  | .flat | .eq | .sr | .extf | .cycle | .ctn | .decompose | .eqRew | .bound => throw "unreachable"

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

/-- Transitivity of containment (`STRINGS_CTN_TRANS`): `conc`,
`(not (str.contains y z))`, from premises that hold `(str.contains x y)` and
`(not (str.contains x z))` up to their equalities, as cvc5's proof. Assume
`(str.contains y z)`: the eager reductions give `x = k₁ ++ y ++ k₂` and
`y = k₃ ++ z ++ k₄`, by which `(str.contains x z)` rewrites to `true`. The
assumption is then discharged: the refutation is a certificate of
`(=> (and P (str.contains y z)) false)`. -/
def proveCtnTrans (P : Array Node) (conc : Node) : RwS (Option (Node × EqProof)) := do
  let .app (.kind .NOT) #[yz@(.app (.kind .STRING_CONTAINS) #[y, z])] := conc | return none
  if P.isEmpty then return none
  let h' := premiseFormula (P.push yz)
  -- a proof of `(a, b)`, by the known equalities `R`
  let same (R : Array Nat) (a b : Node) : M (Option EqProof) := do
    if a == b then return none
    let (a', qa) ← substRw R a
    let (b', qb) ← substRw R b
    if a' != b' then throw "terms that are not equal by the premises"
    return compose qa (qb.map .symm)
  let refute : M (Node × EqProof) := do
    let facts ← assumePremises (P.push yz)
    let of {α : Type} (f : Node → Option α) : Array (α × Nat) :=
      (P.zip facts).filterMap fun (l, i) => (f l).map (·, i)
    let R := (of fun | .app (.kind .EQUAL) #[_, _] => some () | _ => none).map (·.2)
    let pos := of fun | .app (.kind .STRING_CONTAINS) #[a, b] => some (a, b) | _ => none
    let neg := of fun | .app (.kind .NOT) #[.app (.kind .STRING_CONTAINS) #[a, b]] => some (a, b) | _ => none
    let (.app (.kind .EQUAL) #[_, ty], jy) ← eagerBranch yz (facts.back?.getD 0) | throw "no equality"
    for ((x₁, y₁), i) in pos do
      for ((x₂, z₂), j) in neg do
        try
          let (.app (.kind .EQUAL) #[_, tx], jx) ← eagerBranch (Node.mkNode .STRING_CONTAINS #[x₁, y₁]) i
            | throw "no equality"
          let .app (.kind .STRING_CONCAT) #[_, _, _] := tx | throw "expected a concatenation"
          let inY := EqProof.congAt tx #[none, compose (← same R y₁ y) (some (.assume jy)), none]
          let onX := compose (← same R x₂ x₁) (some (.trans (.assume jx) inY))
          let .app op cs := tx | throw "expected a concatenation"
          let atom := Node.mkNode .STRING_CONTAINS #[x₂, z₂]
          let holds := Node.mkNode .STRING_CONTAINS #[.app op (cs.set! 1 ty), z]
          if (← rewriteC holds) != Node.mkTrue then throw "a containment that does not rewrite to true"
          let v : EqProof := .trans (.congAt atom #[onX, ← same R z₂ z]) (← rwEq holds)
          let (_, k) ← litFact (.trans (.symm (.assume j)) v)
          return ← closeImplies h' Node.mkFalse k
        catch _ => pure ()
    throw "no containments that conflict"
  let .ok ((F, pF), _) ← refute.runC {} | return none
  let h := premiseFormula P
  let act : M (Node × EqProof) := do
    let facts ← assumePremises P
    -- `(=> (and true … (str.contains y z)) false)`, which has the rewrite of `conc`
    let args := (P.zip facts).map fun (l, i) => some (atomProof l i)
    let hs := P.map fun
      | .app (.kind .NOT) #[a] => (Node.notNode a, true)
      | l => (l, false)
    let args := (args.zip hs).map fun (q, (l, isNeg)) =>
      if isNeg then q.map fun q => EqProof.trans (.congAt l #[some q]) (.rw (Node.notNode Node.mkFalse)) else q
    let t := Node.mkNode .IMPLIES #[Node.mkNode .AND ((P.map fun _ => Node.mkTrue).push yz), Node.mkFalse]
    if (← rewriteC t) != (← rewriteC conc) then throw "a refutation of another form"
    let toF := EqProof.congAt F #[some (.congAt h' (args.push none)), none]
    let (C, c) ← litFact (.trans (.trans (← rwEq conc) (.symm (← rwEq t))) (.trans (.symm toF) pF))
    if C != conc then throw "a conclusion of another form"
    closeImplies h conc c
  match ← act.runC {} with
  | .ok (r, _) => return some r
  | .error _ => return none

/-- The inference is one of intersections (`proveReInter`). -/
def isReInter (id : String) : Bool :=
  id == "STRINGS_RE_INTER_INCLUDE" || id == "STRINGS_RE_INTER_CONF" || id == "STRINGS_RE_INTER_INFER"

/-- The inference may have a proof (`prove`). -/
def provable (id : String) (P : Array Node) : Bool :=
  !P.isEmpty && (id == "STRINGS_UNIT_INJ" || (kindOf id).isSome)

/-- The ends of the longest chain of equalities that `P` starts with (from
either side of the first), if it has more than one, and a proof of their
equality from `P`. Substitution cannot join them when two equalities of the
chain define the same term. -/
def equalityChain (P : Array Node) : Option (Node × Node × EqProof) := do
  let .app (.kind .EQUAL) #[a, b] ← P[0]? | none
  let from_ (x : Node) : Nat × Option (Node × EqProof) := Id.run do
    let mut cur := x
    let mut pf : Option EqProof := none
    for h : i in [0:P.size] do
      let .app (.kind .EQUAL) #[u, v] := P[i] | return (i, pf.map (cur, ·))
      let step := if u == cur then some (v, EqProof.assume i) else if v == cur then some (u, .symm (.assume i)) else none
      let some (next, q) := step | return (i, pf.map (cur, ·))
      cur := next
      pf := compose pf (some q)
    return (P.size, pf.map (cur, ·))
  let (n, x, r) := let (m, r) := from_ a; let (n, r') := from_ b; if m < n then (n, b, r') else (m, a, r)
  if n < 2 then none
  let (y, p) ← r
  return (x, y, p)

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
  if id == "STRINGS_CTN_TRANS" then
    if let some r ← proveCtnTrans P conc then return some r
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
  -- without memberships, a minimized conflict starts with a chain of equalities
  let chain := if id == "STRINGS_PREFIX_CONFLICT_MIN" && unfolds.isEmpty then equalityChain P else none
  let derived := if chain.isSome then derived.push P.size else derived
  let total := P.size + unfolds.foldl (fun a (_, isAnd) => a + (if isAnd then 2 else 1)) 0 +
    (if chain.isSome then 1 else 0)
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
  -- (`x = ""` from `(str.++ x y) = ""`: a part of the extended rewrite of the premise)
  let tries := if id == "STRINGS_I_CYCLE_E" then tries ++ [(.eqRew, 0, false, false)]
    else if id == "STRINGS_F_CONST" && conc == Node.mkFalse then
      tries ++ tries.filterMap fun (k, m, rev, flip) => if k == .const then some (.flat, m, rev, flip) else none
    else tries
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
      if let some (x, y, p) := chain then
        let facts ← get
        let _ ← known (Node.eqNode x y) (substFacts facts.A facts.pf p)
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
