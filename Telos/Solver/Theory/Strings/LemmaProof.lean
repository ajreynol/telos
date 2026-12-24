import Telos.Solver.Theory.Strings.InferProofCons

/-!
# Certificates of the strings lemmas

A lemma of the theory of strings is valid. `prove id lem o` gives an `EqProof`
of `(lem, true)` from no assumptions, for the lemmas the theory sends
(`Telos/Solver/Theory/Strings/TheoryStrings.lean`), `o` being the node order in which the
theory rewrote its parts:
- `STRINGS_REGISTER_TERM`, `(and eq ceq)` for `eq` the rewrite of `(= k t)`
  and `ceq` that of `(= (str.len k) l)`, `k` the purification skolem of `t` and
  `l` the rewrite of the length of `t`: `skolem_intro`, congruence for the
  length, and the rewriter (cvc5's `MACRO_SR_PRED_INTRO`);
- `STRINGS_REGISTER_TERM_ATOMIC`, the split of the length of a term,
  and `STRINGS_CODE_INJ`, injectivity for valid character codes, are static
  steps (`StringsLemma`). The lemmas of the skolems of length at least one, or one,
  are not proven (as in cvc5, whose lemma has no proof generator);
- the splits on a literal (`STRINGS_LEN_SPLIT`, `STRINGS_LEN_SPLIT_EMP`,
  `STRINGS_DEQ_LENGTH_SP` and the other splits of disequalities),
  `(or l (not l))`: a static split or the rewriter;
- the eager reductions (`STRINGS_REGISTER_TERM` of a term other than a
  string): a static step (`StringsLemma.eager`), whose CPC is
  `string_eager_reduction`;
- the reductions of the extended functions (`STRINGS_REDUCTION`): a static
  step (`StringsReduce.reduceExtfCpc`) whose CPC is `string_reduction`, its
  skolems of terms not rewritten, bridged to the solver's;
- extensionality (`STRINGS_DEQ_EXTENSIONALITY`): a static step on the nodes
  (`StaticProc.stringExt`, `Telos/Core/Theory/Strings/Ext.lean`), whose CPC is
  `string_ext` under the disequality;
- regular expression unfoldings (`STRINGS_RE_UNFOLD_POS`, `STRINGS_RE_UNFOLD_NEG`):
  static steps with the same conclusions as the solver (`ReUnfold`);
- a core inference sent as a lemma, `(=> h conc)`, uses a node certificate
  (`Telos/Solver/Theory/Strings/InferProofCons.lean`).

`EqProof.check` checks the proofs on nodes. A refutation that needs a
lemma without a certificate leaves the answer `unknown`.
-/

namespace Telos.Solver.Strings.LemmaProof

/-- `(k, t)` for the purification skolem `k` of `t`. -/
def purify? (k : Node) : Option (Node × EqProof) :=
  match k with
  | .skolem .PURIFY #[t] => some (t, EqProof.purify t)
  | _ => none

/-- A proof of `(B, true)` from one `p` of `(A, true)`, for `A` and `B` with
the same rewrite (in the order `o`, or the default one). -/
def viaRw (o : NodeOrder) (A B : Node) (p : EqProof) : Option EqProof :=
  if A == B then some p
  else if Telos.rewrite A o == Telos.rewrite B o then some (.trans (.rwAt o B) (.trans (.symm (.rwAt o A)) p))
  else if Telos.rewrite A == Telos.rewrite B then some (.trans (.rw B) (.trans (.symm (.rw A)) p))
  else none

/-- A proof of `((and l₁ … lₙ), true)` from proofs of each `(lᵢ, true)`:
congruence, then the rewrite of `(and true … true)`. -/
def andIntro (F : Node) (ps : Array EqProof) : Option EqProof := do
  let .app (.kind .AND) ls := F | none
  if ls.size != ps.size then none
  let t := Node.mkNode .AND (ls.map fun _ => Node.mkTrue)
  some (.trans (.congAt F (ps.map some)) (.rw t))

/-- Check a proof of `(lem, true)`. -/
def checked (lem : Node) (p : EqProof) : Option EqProof :=
  if EqProof.check #[] p == some (lem, Node.mkTrue) then some p else none

/-- The purification skolem a side of an equality is. -/
def skolemOfEq? (e : Node) : Option Node :=
  match e with
  | .app (.kind .EQUAL) #[a, b] =>
    match a, b with
    | .skolem .PURIFY _, _ => some a
    | _, .skolem .PURIFY _ => some b
    | _, _ => none
  | _ => none

/-- The term of an eager reduction lemma (`utils::eagerReduce`). -/
def eagerTerm? (lem : Node) : Option Node :=
  match lem with
  | .app (.kind .ITE) #[_, _, .app (.kind .EQUAL) #[t, _]] => some t
  | .app (.kind .AND) #[.app (.kind .OR) #[.app (.kind .EQUAL) #[t, _], _], _] => some t
  | .app (.kind .GEQ) #[t, _] => some t
  | .app (.kind .IMPLIES) #[t@(.app (.kind .STRING_IN_REGEXP) _), _] => some t
  | _ => none

/-- The purification skolems of constants in a node. -/
partial def constPurifies (n : Node) (acc : Array Node := #[]) : Array Node :=
  match n with
  | .skolem .PURIFY #[t] => if t.isConst && !acc.contains n then acc.push n else acc
  | .app _ cs => cs.foldl (fun a c => constPurifies c a) acc
  | _ => acc

/-- A proof of `(lem, true)` for a lemma that, with its purification skolems
of constants replaced by the constants (`skolem_intro`), rewrites to `true`
(the symbolic definitions of `checkExtfEval`). -/
def bySymbolic (lem : Node) : Option EqProof := do
  let mut cur := lem
  let mut acc : Option EqProof := none
  for k in constPurifies lem do
    let (t, pk) ← purify? k
    let some q := InferProofCons.substOne k t pk cur | continue
    let some (_, cur') := EqProof.check #[] q | none
    cur := cur'
    acc := some (match acc with | some a => .trans a q | none => q)
  if Telos.rewrite cur != Node.mkTrue then none
  let p := match acc with | some a => .trans a (.rw cur) | none => .rw cur
  checked lem p

/-- What `prove` does for a lemma: a proof found, or one by a core inference
(`Strings.InferProofCons`), or a reduction whose skolems are bridged (both with the
rewrite cache). -/
inductive Need where
  | proof (p : EqProof)
  | reduction (F : Node) (p : EqProof)
  | implied

def checkedN (lem : Node) (p : EqProof) : Option Need := (checked lem p).map .proof

/-- **A proof of `(lem, true)`** from no assumptions, for the lemma `lem` sent
with the identifier `id`. -/
def proveBase (id : String) (lem : Node) (o : NodeOrder := {}) : Option Need := do
  match id, lem with
  -- an eager reduction (`STRING_EAGER_REDUCTION`)
  | "STRINGS_REGISTER_TERM", l@(.app (.kind .ITE) _) | "STRINGS_REGISTER_TERM", l@(.app (.kind .GEQ) _)
  | "STRINGS_REGISTER_TERM", l@(.app (.kind .AND) #[.app (.kind .OR) _, _])
  | "STRINGS_REGISTER_TERM", l@(.app (.kind .IMPLIES) _) =>
    let t ← eagerTerm? l
    -- a static step on the nodes (`StringsLemma.eager`)
    if h : StringsLemma.eager t = some lem ∧ t.checkedType.isSome ∧ lem.checkedBool then
      checkedN lem (.symm (.ofStatic (.stringEagerReduction t) Node.mkTrue lem
        ⟨rfl, h.1, h.2.1, h.2.2⟩))
    else none
  | "STRINGS_DEQ_EXTENSIONALITY", .app (.kind .IMPLIES) #[.app (.kind .NOT) #[.app (.kind .EQUAL) #[s, t]], _] =>
    -- a static step on the nodes (`StringsExt`)
    let str := s.checkedType == some .string
    if hL : lem = StringsExt.lemma str s t then
      if hok : StringsExt.ok str s t = true then
        checkedN lem (.symm (.ofStatic (.stringExt str s t) Node.mkTrue lem ⟨rfl, hL, hok⟩))
      else none
    else none
  | "STRINGS_RE_UNFOLD_POS", .app (.kind .IMPLIES) #[.app (.kind .STRING_IN_REGEXP) #[s, r], _] =>
    match hc : ReUnfold.pos? s r with
    | some c =>
      if hok : ReUnfold.ok true s r c = true then
        checkedN lem (.symm (.ofStatic (.reUnfoldPos s r c) Node.mkTrue (ReUnfold.lemma true s r c)
          ⟨rfl, rfl, hc, hok⟩))
      else none
    | none => none
  | "STRINGS_RE_UNFOLD_NEG", .app (.kind .IMPLIES)
      #[.app (.kind .NOT) #[.app (.kind .STRING_IN_REGEXP) #[s, r]], _] =>
    match hc : ReUnfold.neg? s r with
    | some (c, fixed) =>
      if hok : ReUnfold.ok false s r c = true then
        checkedN lem (.symm (.ofStatic (.reUnfoldNeg s r c fixed) Node.mkTrue (ReUnfold.lemma false s r c)
          ⟨rfl, rfl, hc, hok⟩))
      else none
    | none => none
  | "STRINGS_CODE_INJ", .app (.kind .OR) #[.app (.kind .EQUAL) #[.app (.kind .STRING_TO_CODE) #[t], _], _,
      .app (.kind .EQUAL) #[_, s']] =>
    if h : lem = StringsLemma.codeInj t s' ∧ t.checkedType.isSome ∧ s'.checkedType.isSome ∧ lem.checkedBool then
      checkedN lem (.symm (.ofStatic (.stringCodeInj t s') Node.mkTrue lem
        ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩))
    else none
  -- a reduction (`STRING_REDUCTION`), its skolems those of CPC's, rewritten
  | "STRINGS_REDUCTION", .app (.kind .AND) cs =>
    let .app (.kind .EQUAL) #[t, _] ← cs.back? | none
    -- a static step on the nodes (`StringsReduce`)
    match hF : Strings.reduceExtfCpc t with
    | none => none
    | some F =>
      if h : StringsReduce.ok t = true ∧ F.checkedBool then
        let p : EqProof := .symm (.ofStatic (.stringReduction t) Node.mkTrue F
          ⟨rfl, hF, h.1, h.2⟩)
        if F == lem then checkedN lem p
        else some (.reduction F p)
      else none
  | "STRINGS_REGISTER_TERM", .app (.kind .AND) #[eq, ceq] =>
    let k ← skolemOfEq? eq
    let (t, pk) ← purify? k
    let p1 ← viaRw o (Node.eqNode k t) eq (.eqTrue pk)
    let lk := Node.mkNode .STRING_LENGTH #[k]
    let lt := Node.mkNode .STRING_LENGTH #[t]
    let pl : EqProof := .congAt lk #[some pk]
    let p2 ← (viaRw o (Node.eqNode lk lt) ceq (.eqTrue pl)).orElse fun _ => do
      -- (the lengths of the proxies of constants as theirs)
      let mut q := pl
      let mut cur := lt
      for c in constPurifies lt do
        let (v, pc) ← purify? c
        let some s := InferProofCons.substOne c v pc cur | continue
        let some (_, cur') := EqProof.check #[] s | none
        cur := cur'
        q := .trans q s
      viaRw o (Node.eqNode lk cur) ceq (.eqTrue q)
    checkedN lem (← andIntro lem #[p1, p2])
  | "STRINGS_REGISTER_TERM_ATOMIC", .app (.kind .OR) #[.app (.kind .AND) #[_, .app (.kind .EQUAL) #[n, e]], _] =>
    if h : lem = StringsLemma.lengthPos n e ∧ StringsLemma.emptyOk n e = true ∧ lem.checkedBool then
      checkedN lem (.symm (.ofStatic (.stringLengthPos n e) Node.mkTrue lem
        ⟨rfl, h.1, h.2.1, h.2.2⟩))
    else none
  -- a split on a literal, `(or l (not l))`: `split` (or the rewriter)
  | "STRINGS_LEN_SPLIT", _ | "STRINGS_LEN_SPLIT_EMP", _ | "STRINGS_DEQ_LENGTH_SP", _
  | "STRINGS_DEQ_LENS_EQ", _ | "STRINGS_DEQ_STRINGS_EQ", _ | "STRINGS_DEQ_DISL_EMP_SPLIT", _
  | "STRINGS_DEQ_DISL_FIRST_CHAR_EQ_SPLIT", _ =>
    match lem with
    | .app (.kind .OR) #[l, .app (.kind .NOT) #[l']] =>
      if l == l' then checkedN lem (← LemmaProof.split l)
      else if Telos.rewrite lem == Node.mkTrue then checkedN lem (.rw lem) else none
    | _ => if Telos.rewrite lem == Node.mkTrue then checkedN lem (.rw lem) else none
  -- a core inference, `(=> h conc)`
  | "STRINGS_EXTF", .app (.kind .IMPLIES) _ | "STRINGS_EXTF_N", .app (.kind .IMPLIES) _ => some .implied
  -- an evaluation without premises
  | "STRINGS_EXTF", l | "STRINGS_EXTF_N", l => (bySymbolic l).map .proof
  | _, .app (.kind .IMPLIES) _ => some .implied
  | _, _ => none

/-- **A proof of `(lem, true)`** from no assumptions, for the lemma `lem` sent
with the identifier `id`. -/
def prove (id : String) (lem : Node) (o : NodeOrder := {}) : RwS (Option EqProof) := do
  match proveBase id lem o with
  | none => return none
  | some (.proof p) => return some p
  | some (.reduction F p) =>
    let some q ← InferProofCons.bridgeSkolems F lem | return none
    return checked lem (.trans (.symm q) p)
  | some .implied =>
    let .app (.kind .IMPLIES) #[h, conc] := lem | return none
    let P := match h with
      | .app (.kind .AND) cs => cs
      | l => #[l]
    let some c ← InferProofCons.prove id P conc | return none
    if c.1 != lem then return none
    -- (`prove` has checked the proof)
    return some c.2

end Telos.Solver.Strings.LemmaProof
