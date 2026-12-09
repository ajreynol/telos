import Telos.Solver.Theory.LemmaProof
import Telos.Core.Node.OfEo

/-!
# Building a CPC proof from known facts

cvc5's `TheoryProofStepBuffer` (`src/theory/theory_proof_step_buffer.cpp`): a
proof built step by step, each CPC rule applied to facts already known, its
conclusion read back from Logos (`conclusionOf`) and known in turn (`rule`);
an `EqProof` from the known facts gives one more (`eqFact`, `litFact`). The
strings solver's proofs (`Telos/Solver/Theory/Strings/InferProofCons.lean`)
and the nonlinear extension's (`Telos/Solver/Theory/Arith/Nl/LemmaProof.lean`)
are built this way.
-/

open Eo

namespace Telos.Solver.ProofStepBuffer

open Proof

/-- The facts known in a CPC proof under construction: each formula with the
position of its step, and the variables and skolems they have (to read the
conclusions of rules back as nodes). -/
structure Known where
  A : Array Node := #[]
  pos : Array Nat := #[]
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

/-- `EmitM` with the rewrite cache below its errors: the cache is kept when an
attempt fails. -/
abbrev EmitCM := StateT EmitState (ExceptT String RwS)

instance : MonadLift EmitM EmitCM where
  monadLift x := fun s => match x s with
    | .ok r => pure r
    | .error e => throw e

abbrev M := StateT Known EmitCM

/-- Run `act` from the known facts `k`, with the cache `c`. -/
def M.runC {α : Type} (act : M α) (k : Known) : RwS (Except String ((α × Known) × EmitState)) :=
  ((act.run k).run {}).run

/-- Record a fact `F` proven at step `p`: its index among the known facts. -/
def known (F : Node) (p : Nat) : M Nat :=
  modifyGet fun k =>
    let (env, envSet) := F.vars.foldl (init := (k.env, k.envSet)) fun (env, set) v =>
      match v with
      | .var .. | .boundVar .. => if set.contains v then (env, set) else (env.push (v.toEo, v), set.insert v)
      | _ => (env, set)
    (k.A.size, { k with A := k.A.push F, pos := k.pos.push p, env, envSet })

def posOf (i : Nat) : M Nat := do
  let some p := (← get).pos[i]? | throw "a fact out of range"
  return p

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

/-- `n` has a quantifier with a pattern list, possibly inside a skolem's cache
values. -/
partial def hasPats : Node → Bool
  | .app (.kind k) cs => ((k == .FORALL || k == .EXISTS) && cs.size > 2) || cs.any hasPats
  | .app _ cs => cs.any hasPats
  | .skolem _ cs => cs.any hasPats
  | _ => false

/-- The skolems and quantifiers of `n` that have a pattern list, with their
CPC terms, added to `acc`. -/
partial def patTerms (n : Node) (acc : Array (Node × Eo.Term)) : Array (Node × Eo.Term) :=
  match n with
  | .skolem .. => if hasPats n && !acc.any (·.1 == n) then acc.push (n, n.toEo) else acc
  | .app (.kind k) cs =>
    let acc := if (k == .FORALL || k == .EXISTS) && cs.size > 2 && !acc.any (·.1 == n)
      then acc.push (n, n.toEo) else acc
    cs.foldl (fun a c => patTerms c a) acc
  | .app _ cs => cs.foldl (fun a c => patTerms c a) acc
  | _ => acc

/-- `n` with each skolem or quantifier whose CPC term is that of one of `refs`
replaced by it: the pattern lists, which CPC terms do not have, put back. -/
partial def restorePats (refs : Array (Node × Eo.Term)) (n : Node) : Node :=
  let found := match n with
    | .skolem .. | .app (.kind .FORALL) _ | .app (.kind .EXISTS) _ =>
      let t := n.toEo
      (refs.find? (·.2 == t)).map (·.1)
    | _ => none
  match found, n with
  | some r, _ => r
  | none, .app op cs => .app op (cs.map (restorePats refs))
  | none, _ => n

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

/-- Apply a CPC rule to known facts: its conclusion becomes known. -/
def rule (r : CRule) (args : List PArg) (prems : List Nat) : M (Node × Nat) := do
  let ps ← prems.mapM posOf
  let A := (← get).A
  let F ← conclusionOf r args (prems.map fun i => A[i]!)
  let p ← push ⟨r, args, ps, .step⟩
  return (F, ← known F p)

/-- A proof from the known facts: its conclusion `(a, b)` becomes the known
fact `(= a b)`. -/
def eqFact (q : EqProof) : M (Node × Node × Nat) := do
  let k ← get
  let some (a, b) := EqProof.check k.A q | throw "a step that does not check"
  let p ← emitEq k.A k.pos q
  return (a, b, ← known (Node.eqNode a b) p)

/-- The literal of a proof from the known facts: `F` for `(F, true)`, `(not x)`
for `(x, false)`, `(= a b)` otherwise. -/
def litFact (q : EqProof) : M (Node × Nat) := do
  let (a, b, i) ← eqFact q
  if b == Node.mkTrue then
    let p ← push ⟨.true_elim, [], [← posOf i], .step⟩
    return (a, ← known a p)
  if b == Node.mkFalse then
    let p ← push ⟨.false_elim, [], [← posOf i], .step⟩
    let n := Node.notNode a
    return (n, ← known n p)
  return (Node.eqNode a b, i)

/-- What the known fact `i` gives as an assumption, as a proof of `(F, true)` or
`(x, false)` for its atom `x`. -/
def atomProof (F : Node) (i : Nat) : EqProof :=
  match F with
  | .app (.kind .EQUAL) #[_, _] => .eqTrue (.assume i)
  | _ => .assume i

end Telos.Solver.ProofStepBuffer
