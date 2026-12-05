import Telos.Core.Tri
import Telos.Core.Node.DecEq
import Telos.Core.Node.OfEo
import Telos.Core.Certified
import Telos.Rewriter.Rewrite

/-!
# Equality proofs

A certificate for the equality engine's reasoning: a proof tree whose
conclusions are equations `(a, b)` between nodes, from assumptions that are
literals. It plays the role of cvc5's `eq::EqProof`, and is built from the
equality engine's graph after the fact (`Telos/Solver/EqualityEngine.lean`,
`EE.proveEq`).

`EqProof.check A p` computes the conclusion of `p` from the assumptions `A`, or
fails. It is a small function on nodes, linear in the proof: it never calls
Logos's checker. A conflict is a proof of `(true, false)`
(`EqProof.checkConflict`). If the assumptions are closed Boolean literals, a
conclusion `(a, b)` means that `(= a b)` is well typed and true in every
well-formed model of the assumptions, so a conflict means that the assumptions
are unsatisfiable (`verification/TelosProofs/Solver/EqProof.lean`).

The rules, with the conclusion each gives:
- `assume i`: the `i`-th assumption `l`: `(a, b)` if `l` is `(= a b)`,
  `(x, false)` if it is `(not x)`, and `(l, true)` otherwise;
- `symm p`: `(b, a)` from `p : (a, b)`;
- `trans p q`: `(a, c)` from `p : (a, b)` and `q : (b, c)`;
- `cong src args`: `(t, s)` for `t = (op c₁ … cₙ)` the node at the path `src`
  below an assumption, and `s = (op d₁ … dₙ)`, where `dᵢ = cᵢ` if the `i`-th
  argument proof is `none`, and `p : (cᵢ, dᵢ)` if it is `some p`. The path makes
  `t` a subterm of a well-typed assumption, through operators whose children are
  well typed when they are, so `t` is well typed. `op` must allow congruence
  (`AppShape.substCongruent`), and its children must be well typed when the
  application is (`Op.childrenTypedOfParent`), for the arguments without a
  proof;
- `eqTrue p`: `((= a b), true)` from `p : (a, b)`;
- `valid F cs`: what `F` gives as an assumption, for a formula `F` that the CPC
  proof `cs` proves, as Logos's checker finds when it runs `cs` from the empty
  state. `F` is then valid (Logos's `proven_from_empty_valid`), so this holds
  in every model: it brings theory reasoning, such as a datatypes rule
  (`dt-cons-eq`, `dt-inst`, ...), into the proof;
- `fromTrue p`: what `F` gives as an assumption, from `p : (F, true)`;
- `andElim i p`: `(lᵢ, true)` from `p : ((and l₁ … lₙ), true)`;
- `orElim k p qs`: `(lₖ, true)` from `p : ((or l₁ … lₙ), true)` and, in order,
  proofs `qs` of `(lᵢ, false)` for each `i ≠ k`;
- `congAt t args`: `cong` for the application `t` given as such, rather than by
  a path, when it is well typed (which is then checked);
- `rw t`: `(t, s)` for `s` the rewrite of `t` (`Telos.rewrite`), when `t` is
  well typed. The rewriter is verified (`rewrite_correct`), so this holds in
  every model. It relates a lemma, as a theory states it, to its rewritten form,
  which the SAT solver gets (`Telos/Solver/DtLemma.lean`).
-/

open Eo

namespace Telos.Solver

/-- A path to a subterm: an assumption, and child indices from it. -/
structure SubPath where
  root : Nat
  path : List Nat
  deriving Inhabited, Repr

/-- What `EqProof.check` requires of a step `valid F cs`: Logos's checker,
run on `cs` from the empty state, proves `F`. -/
def ValidOk (F : Node) (cs : List CCmd) : Prop :=
  let cmds := cs.foldr CCmdList.cons CCmdList.nil
  CmdListTranslationOk cmds ∧ __eo_state_is_closed (runFromEmpty cmds) = true ∧
    __eo_state_proven_nth (runFromEmpty cmds) 0 = F.toEo

/-- The check of `valid F cs`: `true` only if `ValidOk F cs`. Its time is a
profiling probe (`solver: Logos checker`), keyed by the rule of the last step. -/
def validCheck (F : Node) (cs : List CCmd) : {b : Bool // b = true → ValidOk F cs} :=
  let cmds := cs.foldr CCmdList.cons CCmdList.nil
  Profile.time "solver: Logos checker" (fun _ => lastRuleName cmds) fun _ =>
  ⟨decide (CmdListTranslationOk cmds) && __eo_state_is_closed (runFromEmpty cmds) &&
      decide (__eo_state_proven_nth (runFromEmpty cmds) 0 = F.toEo), fun h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩⟩

inductive EqProof where
  | assume (i : Nat)
  | symm (p : EqProof)
  | trans (p q : EqProof)
  | cong (src : SubPath) (args : Array (Option EqProof))
  | eqTrue (p : EqProof)
  /-- `valid F cs`, with its check (`validCheck F cs`), which is run at most
  once however often the proof is checked: a theory lemma's proof is checked
  when it is made, and again in the certificate of the refutation. -/
  | validT (F : Node) (cs : List CCmd) (ok : Thunk {b : Bool // b = true → ValidOk F cs})
  | fromTrue (p : EqProof)
  | andElim (i : Nat) (p : EqProof)
  | orElim (k : Nat) (p : EqProof) (qs : List EqProof)
  | congAt (t : Node) (args : Array (Option EqProof))
  | rw (t : Node)
  /-- `t` and its rewrite in the node order `o` (`Telos.rewrite t o`). -/
  | rwAt (o : NodeOrder) (t : Node)
  /-- `(= n m)` by a statically justified step (`StaticProc`): its side
  condition, decided at most once, and no run of Logos's checker. -/
  | staticT (p : StaticProc) (n m : Node) (ok : Thunk {b : Bool // b = true → p.Ok n m})
  /-- `(= n m)` by a certified rewrite (`Certified.equiv`), for a well-typed `n`:
  its steps were checked when it was made, and are not run again. -/
  | cert (n m : Node) (c : Certified n m)
  deriving Inhabited

namespace EqProof

/-- What `F` gives as an assumption, by the CPC proof `cs` (checked at most once). -/
def valid (F : Node) (cs : List CCmd) : EqProof := .validT F cs (Thunk.mk fun _ => validCheck F cs)

/-- `(= n m)` by the static step `p`, whose side condition holds. -/
def ofStatic (p : StaticProc) (n m : Node) (h : p.Ok n m) : EqProof :=
  .staticT p n m (Thunk.pure ⟨true, fun _ => h⟩)

/-- `(= n m)` by the certified rewrite `r` of `n`. -/
def ofRw {n : Node} (r : Rw n) : EqProof := .cert n r.1 r.2

/-- `(= (@purify t) t)`: the static `purify` step (`StaticProc.purify`), reversed,
when `t` is well typed; else `skolem_intro` by Logos's checker. -/
def purify (t : Node) : EqProof :=
  let k := Node.mkPurifySkolem t
  if h : t.smtTypeF ≠ .None then .symm (ofStatic .purify t k ⟨rfl, h⟩)
  else valid (Node.eqNode k t) [.step .skolem_intro (.cons k.toEo .nil) .nil]

end EqProof

/-- A formula with a CPC proof that has been checked (`EqProof.validCheck`). -/
abbrev CheckedValid := {p : Node × List CCmd // ValidOk p.1 p.2}

/-- `(F, cs)`, if `cs` proves `F`. -/
def CheckedValid.check? (F : Node) (cs : List CCmd) : Option CheckedValid :=
  let ok := validCheck F cs
  if h : ok.1 = true then some ⟨(F, cs), ok.2 h⟩ else none

/-- The step `valid F cs`, its check already done. -/
def CheckedValid.proof (c : CheckedValid) : EqProof :=
  .validT c.1.1 c.1.2 (Thunk.pure ⟨true, fun _ => c.2⟩)

namespace EqProof

/-- What an assumption gives. -/
def assumptionEq (l : Node) : Node × Node :=
  match l with
  | .app (.kind .EQUAL) cs => if h : cs.size = 2 then (cs[0], cs[1]) else (l, Node.mkTrue)
  | .app (.kind .NOT) cs => if h : cs.size = 1 then (cs[0], Node.mkFalse) else (l, Node.mkTrue)
  | _ => (l, Node.mkTrue)

/-- The subterm at `path` below `t`, through operators whose children are well
typed when they are. -/
def follow : Node → List Nat → Option Node
  | t, [] => some t
  | .app op cs, i :: is =>
    if op.childrenTypedOfParent then
      match cs[i]? with
      | some c => follow c is
      | none => none
    else none
  | _, _ :: _ => none

/-- The conclusion of `p` from the assumptions `A`. -/
def check (A : Array Node) : EqProof → Option (Node × Node)
  | .assume i => A[i]?.map assumptionEq
  | .symm p => (check A p).map fun (a, b) => (b, a)
  | .trans p q => do
    let (a, b) ← check A p
    let (b', c) ← check A q
    if b == b' then some (a, c) else none
  | .cong src args => do
    let root ← A[src.root]?
    let t ← follow root src.path
    let .app op cs := t | none
    if !op.eoShape.substCongruent || !op.childrenTypedOfParent then none
    if args.size != cs.size then none
    let ds ← checkArgs A cs args.toList 0
    some (t, .app op ds.toArray)
  | .eqTrue p => (check A p).map fun (a, b) => (Node.eqNode a b, Node.mkTrue)
  | .validT F _ ok => if ok.get.1 then some (assumptionEq F) else none
  | .fromTrue p => do
    let (F, t) ← check A p
    if t == Node.mkTrue then some (assumptionEq F) else none
  | .andElim i p => do
    let (F, t) ← check A p
    if t != Node.mkTrue then none
    let .app (.kind .AND) ls := F | none
    if ls.size < 2 then none
    let l ← ls[i]?
    some (l, Node.mkTrue)
  | .orElim k p qs => do
    let (F, t) ← check A p
    if t != Node.mkTrue then none
    let .app (.kind .OR) ls := F | none
    if ls.size < 2 then none
    let l ← ls[k]?
    if checkFalses A (ls.toList.eraseIdx k) qs then some (l, Node.mkTrue) else none
  | .congAt t args => do
    if !decide t.WellTyped then none
    let .app op cs := t | none
    if !op.eoShape.substCongruent || !op.childrenTypedOfParent then none
    if args.size != cs.size then none
    let ds ← checkArgs A cs args.toList 0
    some (t, .app op ds.toArray)
  | .rw t => if decide t.WellTyped then some (t, Telos.rewrite t) else none
  | .rwAt o t => if decide t.WellTyped then some (t, Telos.rewrite t o) else none
  | .staticT _ n m ok => if ok.get.1 then some (n, m) else none
  | .cert n m _ => if decide n.WellTyped then some (n, m) else none
where
  /-- Each proof proves its literal false. -/
  checkFalses (A : Array Node) : List Node → List EqProof → Bool
    | [], [] => true
    | l :: ls, q :: qs => check A q == some (l, Node.mkFalse) && checkFalses A ls qs
    | _, _ => false
  /-- The right-hand sides of the argument proofs, from argument `i` on. -/
  checkArgs (A : Array Node) (cs : Array Node) : List (Option EqProof) → Nat → Option (List Node)
    | [], _ => some []
    | none :: rest, i => do
      let c ← cs[i]?
      let ds ← checkArgs A cs rest (i + 1)
      some (c :: ds)
    | some p :: rest, i => do
      let c ← cs[i]?
      let (a, d) ← check A p
      if a != c then none
      let ds ← checkArgs A cs rest (i + 1)
      some (d :: ds)

private abbrev EoOf (n : Node) := { t : Term // t = n.toEo }
private abbrev EoListOf (ns : List Node) := { ts : List Term // ts = ns.map Node.toEo }
private abbrev EoM := StateM (Std.HashMap Key ((n : Node) × EoOf n))

private instance (n : Node) : Inhabited (EoOf n) := ⟨⟨n.toEo, rfl⟩⟩
private instance (ns : List Node) : Inhabited (EoListOf ns) := ⟨⟨ns.map Node.toEo, rfl⟩⟩

mutual

private partial def toEoM (n : Node) : EoM (EoOf n) := do
  if let some ⟨n', t⟩ := (← get).get? ⟨n⟩ then
    if h : n' = n then return h ▸ t
  let t ← match h : n with
    | .skolem id cs => do
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      pure ⟨id.toEo xs, by simp [h, hx, Node.toEo]⟩
    | .app (.node k f) cs => do
      let ⟨head, hf⟩ ← toEoM f
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      pure ⟨(nodeEoShape k head).toEo xs, by rw [h, Node.toEo_app, hx, hf]; rfl⟩
    | .app op cs => do
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      pure ⟨op.eoShape.toEo xs, by rw [h, Node.toEo_app, hx]⟩
    | _ => pure ⟨n.toEo, rfl⟩
  modify (·.insert ⟨n⟩ ⟨n, t⟩)
  return t

private partial def toEoListM : (ns : List Node) → EoM (EoListOf ns)
  | [] => pure ⟨[], rfl⟩
  | n :: ns => do
    let ⟨x, hx⟩ ← toEoM n
    let ⟨xs, hxs⟩ ← toEoListM ns
    return ⟨x :: xs, by simp [hx, hxs]⟩

end

private def isBinderHead : Term → Bool
  | .Apply (.UOp .forall) _ | .Apply (.UOp .exists) _ | .Apply (.UOp .lambda) _ => true
  | _ => false

private abbrev closedAtRoot (t : Term) : Term := __eo_is_closed_rec t Term.__eo_List_nil

private theorem closedApply (f x : Term) (h : isBinderHead f = false) :
    closedAtRoot (.Apply f x) = __eo_and (closedAtRoot f) (closedAtRoot x) := by
  unfold closedAtRoot
  rw [__eo_is_closed_rec.eq_def]
  split <;> simp_all [isBinderHead]

private abbrev TermClosed (t : Term) := { r : Term // r = closedAtRoot t }
private abbrev TermClosedCache := Std.HashMap USize ((t : Term) × TermClosed t)
private instance (t : Term) : Inhabited (TermClosed t) := ⟨⟨closedAtRoot t, rfl⟩⟩

private def cachedTermClosed (cache : TermClosedCache) (t : Term) : Option (TermClosed t) := do
  let ⟨t', r⟩ ← cache.get? (Node.termAddr t)
  letI : Decidable (t' = t) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t' t fun _ => inferInstance
  if h : t' = t then some (h ▸ r) else none

/-- Evaluate closedness on the shared CPC term in the empty environment.
Binders use Logos's contextual traversal. Cache hits check term equality. -/
private partial def termClosedM (t : Term) : StateM TermClosedCache (TermClosed t) := do
  if let some result := cachedTermClosed (← get) t then return result
  let result ← match h : t with
    | .Apply f x =>
      if hf : isBinderHead f = false then do
        let ⟨cf, hcf⟩ ← termClosedM f
        let ⟨cx, hcx⟩ ← termClosedM x
        pure ⟨__eo_and cf cx, by rw [h, closedApply f x hf, hcf, hcx]⟩
      else pure ⟨closedAtRoot t, rfl⟩
    | .UOp1 _ x => do
      let ⟨cx, hcx⟩ ← termClosedM x
      pure ⟨cx, by rw [h, hcx]; unfold closedAtRoot; symm; rw [__eo_is_closed_rec.eq_def]⟩
    | .UOp2 _ x y => do
      let ⟨cx, hcx⟩ ← termClosedM x
      let ⟨cy, hcy⟩ ← termClosedM y
      pure ⟨__eo_and cx cy, by rw [h, hcx, hcy]; unfold closedAtRoot; symm; rw [__eo_is_closed_rec.eq_def]⟩
    | .UOp3 _ x y z => do
      let ⟨cx, hcx⟩ ← termClosedM x
      let ⟨cy, hcy⟩ ← termClosedM y
      let ⟨cz, hcz⟩ ← termClosedM z
      pure ⟨__eo_and (__eo_and cx cy) cz, by
        rw [h, hcx, hcy, hcz]; unfold closedAtRoot; symm; rw [__eo_is_closed_rec.eq_def]⟩
    | _ => pure ⟨closedAtRoot t, rfl⟩
  modify (·.insert (Node.termAddr t) ⟨t, result⟩)
  return result

private def termClosed (t : Term) : { r : Term // r = __eo_is_closed t } :=
  let ⟨r, hr⟩ := (termClosedM t).run' {}
  ⟨r, by rw [hr]; cases t <;> first | rfl | simp [closedAtRoot, __eo_is_closed, __eo_is_closed_rec]⟩

private abbrev ClosedOf (n : Node) := { b : Bool // b = (__eo_is_closed n.toEo == Term.Boolean true) }

private def closedNode (n : Node) : ClosedOf n :=
  let ⟨t, ht⟩ := (toEoM n).run' {}
  let ⟨r, hr⟩ := termClosed t
  ⟨r == Term.Boolean true, by rw [hr, ht]⟩

/-- The assumptions are closed. Reuse the CPC translation of shared subterms
and their closedness checks within each assumption. -/
def closedAssumptions (A : Array Node) : Bool :=
  A.all fun l => (closedNode l).1

theorem closedAssumptions_eq (A : Array Node) :
    closedAssumptions A = (A.all fun l => __eo_is_closed l.toEo == Term.Boolean true) := by
  unfold closedAssumptions
  congr
  funext l
  exact (closedNode l).2

/-- Closedness results for the assumptions of one certificate. -/
structure ClosedCache where
  private results : Std.HashMap Key ((n : Node) × ClosedOf n) := {}

private def checkClosed (n : Node) : StateM ClosedCache (ClosedOf n) := do
  if let some ⟨m, result⟩ := (← get).results.get? ⟨n⟩ then
    if h : m = n then return h ▸ result
  let result := closedNode n
  modify fun cache => { results := cache.results.insert ⟨n⟩ ⟨n, result⟩ }
  return result

/-- Run cached checks in order, with the same result as the uncached checks. -/
def ClosedCache.all {α : Type} {p : α → Bool}
    (check : (a : α) → StateM ClosedCache { b : Bool // b = p a }) :
    (as : List α) → StateM ClosedCache { b : Bool // b = as.all p }
  | [] => pure ⟨true, rfl⟩
  | a :: as => do
    let ⟨b, hb⟩ ← check a
    if h : b then
      let ⟨rest, hrest⟩ ← all check as
      pure ⟨rest, by simp [← hb, h, hrest]⟩
    else pure ⟨false, by simp [← hb, h]⟩

/-- Check a conflict's assumptions with the closedness cache of its certificate. -/
def closedAssumptionsCached (A : Array Node) : StateM ClosedCache { b : Bool // b = closedAssumptions A } := do
  let ⟨b, hb⟩ ← ClosedCache.all checkClosed A.toList
  return ⟨b, by rw [hb, Array.all_toList, closedAssumptions_eq]⟩

/-- `p` proves `true = false` from the closed assumptions `A`: they are
contradictory. -/
def checkConflict (A : Array Node) (p : EqProof) : Bool :=
  closedAssumptions A && check A p == some (Node.mkTrue, Node.mkFalse)

end EqProof

/-- The literal that makes `lit` false: its negation. -/
def negate (lit : Node) : Node :=
  match lit with
  | .app (.kind .NOT) cs => if h : cs.size = 1 then cs[0] else Node.notNode lit
  | _ => Node.notNode lit

end Telos.Solver
