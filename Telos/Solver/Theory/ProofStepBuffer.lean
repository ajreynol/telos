import Telos.Solver.Theory.LemmaProof
import Telos.Core.Node.OfEo

/-!
# Building a proof from known facts

cvc5's `TheoryProofStepBuffer` (`src/theory/theory_proof_step_buffer.cpp`): a
proof built step by step from facts already known, each fact known with its
certificate (`EqProof`) from the assumptions of the proof. An `EqProof` from the
known facts gives one more (`eqFact`, `litFact`): its references to known facts
(`EqProof.assume`) are replaced by their certificates (`substFacts`). A CPC rule
applied to known facts gives one more (`rule`): its conclusion is read back
from Logos (`conclusionOf`), and its certificate is the lemma
`(=> F₁ (=> F₂ … C))` of the rule from its premises, which Logos checks
(`EqProof.valid`), by modus ponens with their certificates (`mp`). The strings
solver builds proofs this way in
`Telos/Solver/Theory/Strings/InferProofCons.lean`.
-/
open Eo

namespace Telos.Solver.ProofStepBuffer

open Proof

/-- The facts known in a proof under construction: each formula with its
certificate (a proof of what it gives as an assumption, `EqProof.assumptionEq`,
from the assumptions of the proof), and the variables and skolems they have (to
read the conclusions of rules back as nodes). -/
structure Known where
  A : Array Node := #[]
  pf : Array EqProof := #[]
  /-- The variables of the facts, each once, with their translations (what
  `Node.ofEo` looks up). -/
  env : Array (Eo.Term × Node) := #[]
  envSet : Std.HashSet Node := {}
  /-- Substitutions replace the larger terms first (a premise about a term that
  another premise rewrites inside). -/
  largest : Bool := false
  /-- The main equality of an inference is not substituted by premises that
  define a variable, which also rewrite it inside the terms of skolems. -/
  keepVars : Bool := false
  /-- With `largest`, the size of an equality is that of the side it replaces
  (rather than of its larger side). -/
  byReplaced : Bool := false
  deriving Inhabited

abbrev M := StateT Known (ExceptT String RwS)

/-- Run `act` from the known facts `k`. -/
def M.runC {α : Type} (act : M α) (k : Known) : RwS (Except String (α × Known)) :=
  (act.run k).run

/-- Record a fact `F` with its certificate `p`: its index among the known facts. -/
def known (F : Node) (p : EqProof) : M Nat :=
  modifyGet fun k =>
    let (env, envSet) := F.vars.foldl (init := (k.env, k.envSet)) fun (env, set) v =>
      match v with
      | .var .. | .boundVar .. => if set.contains v then (env, set) else (env.push (v.toEo, v), set.insert v)
      | _ => (env, set)
    (k.A.size, { k with A := k.A.push F, pf := k.pf.push p, env, envSet })

/-- The certificate of the known fact `i`. -/
def proofOf (i : Nat) : M EqProof := do
  let some p := (← get).pf[i]? | throw "a fact out of range"
  return p

/-- `q`, a proof from the known facts `A` (as assumptions), with each of them
replaced by its certificate `pf`: a proof from the assumptions of the proof. A
congruence below a known fact (`EqProof.cong`) is at its term instead. -/
partial def substFacts (A : Array Node) (pf : Array EqProof) : EqProof → EqProof
  | .assume i => pf[i]?.getD (.assume i)
  | .symm p => .symm (substFacts A pf p)
  | .trans p q => .trans (substFacts A pf p) (substFacts A pf q)
  | .cong src args =>
    let args := args.map (·.map (substFacts A pf))
    match A[src.root]?.bind (EqProof.follow · src.path) with
    | some t => .congAt t args
    | none => .cong src args
  | .eqTrue p => .eqTrue (substFacts A pf p)
  | .fromTrue p => .fromTrue (substFacts A pf p)
  | .andElim i p => .andElim i (substFacts A pf p)
  | .orElim k p qs => .orElim k (substFacts A pf p) (qs.map (substFacts A pf))
  | .congAt t args => .congAt t (args.map (·.map (substFacts A pf)))
  | .multAbs plan qs => .multAbs plan (qs.map (substFacts A pf))
  -- (closed: `implies` is checked under its own assumption)
  | p => p

/-- `conclusionOf`, as Logos reads it back. -/
def conclusionOfRaw (r : CRule) (args : List PArg) (prems : List Node) : M Node := do
  let act : EmitM Unit := do
    let ps ← prems.mapM fun F => push ⟨.refl, [.node F], [], .assume⟩
    let _ ← push ⟨r, args, ps, .step⟩
  match act.run {} with
  | .error e => throw e
  | .ok ((), st) =>
    let cmds := (toCmds st.steps).foldr CCmdList.cons CCmdList.nil
    let t := __eo_state_proven_nth (runFromEmpty cmds) 0
    let some n := Node.ofEoIn (← get).env.toList t | throw "a conclusion that does not read back"
    return n

/-- Whether each subterm visited has a quantifier with a pattern list: a node
shares its subterms (the cache values of nested skolems), and a shared subterm
is visited once. -/
private abbrev PatsMemo := Std.HashMap Key Bool

private partial def hasPatsM (n : Node) : StateM PatsMemo Bool := do
  let a : Key := ⟨n⟩
  if let some b := (← get)[a]? then return b
  let b ← match n with
    | .app (.kind k) cs =>
      if (k == .FORALL || k == .EXISTS) && cs.size > 2 then pure true else cs.anyM hasPatsM
    | .app _ cs | .skolem _ cs => cs.anyM hasPatsM
    | _ => pure false
  modify (·.insert a b)
  return b

/-- `n` has a quantifier with a pattern list, possibly inside a skolem's cache
values. -/
def hasPats (n : Node) : Bool := (hasPatsM n).run' {}

/-- The skolems and quantifiers of `n` that have a pattern list, with their
CPC terms, added to `acc`. Each shared subterm is visited once. -/
partial def patTerms (n : Node) (acc : Array (Node × Eo.Term)) : Array (Node × Eo.Term) :=
  ((go n).run (({}, {}), acc)).2.2
where
  go (n : Node) : StateM ((Std.HashSet Key × PatsMemo) × Array (Node × Eo.Term)) Unit := do
    let ((seen, memo), acc) ← get
    if seen.contains ⟨n⟩ then return
    set ((seen.insert ⟨n⟩, memo), acc)
    let add (_ : Unit) : StateM ((Std.HashSet Key × PatsMemo) × Array (Node × Eo.Term)) Unit :=
      modify fun (v, a) => (v, if a.any (·.1 == n) then a else a.push (n, n.toEo))
    match n with
    | .skolem .. =>
      let ((seen, memo), acc) ← get
      let (b, memo) := (hasPatsM n).run memo
      set ((seen, memo), acc)
      if b then add ()
    | .app (.kind k) cs =>
      if (k == .FORALL || k == .EXISTS) && cs.size > 2 then add ()
      cs.forM go
    | .app _ cs => cs.forM go
    | _ => pure ()

/-- `n` with each skolem or quantifier whose CPC term is that of one of `refs`
replaced by it: the pattern lists, which CPC terms do not have, put back. Each
shared subterm is rebuilt once. -/
partial def restorePats (refs : Array (Node × Eo.Term)) (n : Node) : Node :=
  (go n).run' {}
where
  go (n : Node) : StateM (Std.HashMap Key Node) Node := do
    let a : Key := ⟨n⟩
    if let some r := (← get)[a]? then return r
    let found := match n with
      | .skolem .. | .app (.kind .FORALL) _ | .app (.kind .EXISTS) _ =>
        let t := n.toEo
        (refs.find? fun r => @decide _ (Node.decTermEq r.2 t)).map (·.1)
      | _ => none
    let r ← match found, n with
      | some r, _ => pure r
      | none, .app op cs => do pure (.app op (← cs.mapM go))
      | none, _ => pure n
    modify (·.insert a r)
    return r

/-- The nodes of a rule's argument. -/
partial def PArg.nodes : PArg → List Node
  | .node n => [n]
  | .app _ as => as.flatMap PArg.nodes
  | .term _ => []

/-- The conclusion of a rule from the premises `prems`, read back from Logos,
which runs the rule alone (its premises assumed), not the proof so far.
The CPC term of a quantifier has no pattern list, so the quantifiers (and the
skolems of quantifiers) of the premises and arguments are put back in it. -/
def conclusionOf (r : CRule) (args : List PArg) (prems : List Node) : M Node := do
  let n ← conclusionOfRaw r args prems
  let ins := prems ++ args.flatMap PArg.nodes
  if !ins.any hasPats then return n
  let refs := ins.foldl (fun a m => patTerms m a) #[]
  return restorePats refs n

/-- A proof of `(F, true)` from one of what `F` gives as an assumption
(`EqProof.assumptionEq`). -/
def toTrue (F : Node) (p : EqProof) : EqProof :=
  match F with
  | .app (.kind .EQUAL) #[_, _] => .eqTrue p
  | .app (.kind .NOT) #[_] => .trans (.congAt F #[some p]) (.rw (Node.notNode Node.mkFalse))
  | _ => p

/-- Modus ponens: a proof of `(X, true)` from one of `(L, true)` for
`L = (=> F X)`, and one of what `F` gives as an assumption. Congruence gives
`((=> true X), true)`, which has the rewrite of `X`. -/
def mp (L : Node) (pL pF : EqProof) : M (Node × EqProof) := do
  let .app (.kind .IMPLIES) #[F, X] := L | throw "modus ponens on a non-implication"
  let t := Node.mkNode .IMPLIES #[Node.mkTrue, X]
  if (← rewriteC t) != (← rewriteC X) then throw "modus ponens that the rewriter does not undo"
  let q : EqProof := .trans (.symm (.congAt L #[some (toTrue F pF), none])) pL
  return (X, .trans (.trans (.rw X) (.symm (.rw t))) q)

/-- The lemma `(=> F₁ (=> F₂ … C))` of a CPC rule with the premises `Fs`, by
its CPC proof (assume each premise, the rule, then `scope` for each). -/
def ruleLemma (r : CRule) (args : List PArg) (Fs : List Node) (C : Node) : M (Node × EqProof) := do
  let L := Fs.foldr (fun F acc => Node.mkNode .IMPLIES #[F, acc]) C
  let act : EmitM Unit := do
    let ps ← Fs.mapM fun F => push ⟨.refl, [.node F], [], .assume⟩
    let mut c ← push ⟨r, args, ps, .step⟩
    for _ in Fs do c ← push ⟨.scope, [], [c], .pop⟩
  match act.run {} with
  | .error e => throw e
  | .ok ((), st) => return (L, EqProof.valid L (toCmds st.steps))

/-- The conclusion `C` of a lemma `L = (=> F₁ (=> F₂ … C))`, with a proof `pL` of
`(L, true)`, from the known facts `prems` (`F₁`, `F₂`, …): it becomes known. -/
def lemmaFact (L : Node) (pL : EqProof) (prems : List Nat) : M (Node × Nat) := do
  let mut cur := (L, pL)
  for i in prems do
    cur ← mp cur.1 cur.2 (← proofOf i)
  return (cur.1, ← known cur.1 (.fromTrue cur.2))

/-- Apply a CPC rule to known facts: its conclusion becomes known. -/
def rule (r : CRule) (args : List PArg) (prems : List Nat) : M (Node × Nat) := do
  let A := (← get).A
  let Fs := prems.map fun i => A[i]!
  let C ← conclusionOf r args Fs
  let (L, pL) ← ruleLemma r args Fs C
  -- (the lemma of a rule without premises is `C`, and gives it as an assumption)
  if Fs.isEmpty then return (C, ← known C pL)
  let (C', i) ← lemmaFact L pL prems
  if C' != C then throw "a lemma of another form"
  return (C, i)

/-- A proof from the known facts: its conclusion `(a, b)` becomes the known
fact `(= a b)`. -/
def eqFact (q : EqProof) : M (Node × Node × Nat) := do
  let k ← get
  let some (a, b) := EqProof.check k.A q | throw "a step that does not check"
  return (a, b, ← known (Node.eqNode a b) (substFacts k.A k.pf q))

/-- The literal of a proof from the known facts: `F` for `(F, true)`, `(not x)`
for `(x, false)`, `(= a b)` otherwise. -/
def litFact (q : EqProof) : M (Node × Nat) := do
  let k ← get
  let some (a, b) := EqProof.check k.A q | throw "a step that does not check"
  let p := substFacts k.A k.pf q
  if b == Node.mkTrue then return (a, ← known a (.fromTrue p))
  if b == Node.mkFalse then
    let n := Node.notNode a
    return (n, ← known n p)
  let n := Node.eqNode a b
  return (n, ← known n p)

/-- What the known fact `i` gives as an assumption, as a proof of `(F, true)` or
`(x, false)` for its atom `x`. -/
def atomProof (F : Node) (i : Nat) : EqProof :=
  match F with
  | .app (.kind .EQUAL) #[_, _] => .eqTrue (.assume i)
  | _ => .assume i

/-! ## Boolean steps on nodes

The CPC rules `and_elim`, `not_or_elim`, `not_not_elim`, `true_elim` and
`refl`, as certificates on the nodes: no run of Logos. -/

/-- The conjunct `k` of the known conjunction `j` (`and_elim`). -/
def andElim (k j : Nat) : M (Node × Nat) := do
  let some (.app (.kind .AND) cs) := (← get).A[j]? | throw "and_elim of a non-conjunction"
  if cs.size < 2 then throw "and_elim of a conjunction of fewer than two"
  litFact (.andElim k (.assume j))

/-- A proof of `(d, false)` for the disjunct `k` of `(or ds)`, from a proof `p`
of `((or ds), false)`: De Morgan's law (`StaticProc.deMorgan`) splits off the
first disjunct, in turn. -/
def notOrElimProof : List Node → Nat → EqProof → Option EqProof
  | a :: b :: cs, k, p => do
    let n := DeMorgan.lhs false a b cs
    let m := DeMorgan.rhs false a b cs
    if h : DeMorgan.BoolArgs a b cs then
      -- `((not (or a b cs)), true)`, then `((and (not a) (not rest)), true)`
      let nt : EqProof := .trans (.congAt n #[some p]) (.rw (Node.notNode Node.mkFalse))
      let q : EqProof := .trans (.symm (.ofStatic (.deMorgan false a b cs) n m ⟨rfl, rfl, h⟩)) nt
      match k with
      | 0 => some (.fromTrue (.andElim 0 q))
      | k + 1 =>
        if cs.isEmpty then if k == 0 then some (.fromTrue (.andElim 1 q)) else none
        else notOrElimProof (b :: cs) k (.fromTrue (.andElim 1 q))
    else none
  | _, _, _ => none

/-- The negation of the disjunct `k` of the known `(not (or ds))`
(`not_or_elim`). -/
def notOrElim (k j : Nat) : M (Node × Nat) := do
  let some (.app (.kind .NOT) #[.app (.kind .OR) ds]) := (← get).A[j]? | throw "not_or_elim of another form"
  let some q := notOrElimProof ds.toList k (.assume j) | throw "not_or_elim without a proof"
  litFact q

/-- `x` from the known `(not (not x))` (`not_not_elim`): the rewriter removes
the double negation. -/
def notNotElim (j : Nat) : M (Node × Nat) := do
  let some nn@(.app (.kind .NOT) #[.app (.kind .NOT) #[x]]) := (← get).A[j]? | throw "not_not_elim of another form"
  if (← rewriteC nn) != (← rewriteC x) then throw "a double negation the rewriter does not remove"
  -- `(nn, true)` from `((not x), false)`, then `(x, true)`
  let t : EqProof := .trans (.congAt nn #[some (.assume j)]) (.rw (Node.notNode Node.mkFalse))
  litFact (.trans (.trans (.rw x) (.symm (.rw nn))) t)

/-- `F` from the known `(= F true)` (`true_elim`). -/
def trueElim (j : Nat) : M (Node × Nat) := do
  let some (.app (.kind .EQUAL) #[_, .const (.boolean true)]) := (← get).A[j]? | throw "true_elim of another form"
  litFact (.assume j)

/-- `(= t t)` (`refl`). -/
def refl (t : Node) : M (Node × Nat) := do
  let (a, b, i) ← eqFact (.trans (.rw t) (.symm (.rw t)))
  return (Node.eqNode a b, i)

end Telos.Solver.ProofStepBuffer
