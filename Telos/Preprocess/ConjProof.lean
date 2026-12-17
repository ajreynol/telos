import Telos.Core.Proof.Emit
import Telos.Rewriter.Theory.BVExtractProof
import Telos.Preprocess.SkolemSteps

/-!
# Proofs about the pipeline's conjunction

Proof export derives the two implications between conjunctions under
assumptions and combines them with `equivOfN`. The arguments are positions
of facts on the proof stack. Certified rewrites are embedded by `rwFact`.
-/

namespace Telos.Preprocess

open Eo Node Proof

/-- Push a step. -/
def stepE (r : CRule) (args : List Term) (prems : List Nat) : EmitM Nat :=
  push ⟨r, args.map .term, prems, .step⟩

/-- Push a step whose arguments may be nodes (`PArg`). -/
def stepN (r : CRule) (args : List PArg) (prems : List Nat) : EmitM Nat :=
  push ⟨r, args, prems, .step⟩

/-- `assume_push t`. -/
def assumeE (t : Node) : EmitM Nat := push ⟨.refl, [.node t], [], .assume⟩

/-- `scope` over the fact at `p`: `(=> A p)` for the last assumption `A`. -/
def scopeE (p : Nat) : EmitM Nat := push ⟨.scope, [], [p], .pop⟩

/-- The conjuncts of the fact `n` at `pos`, by `and_elim`, with their positions
(the fact itself if it is not a conjunction). -/
def conjunctsE (pos : Nat) (n : Node) : EmitM (List (Node × Nat)) := do
  match n with
  | .app (.kind .AND) cs =>
    let mut out := []
    for h : i in [0:cs.size] do
      let p ← stepE .and_elim [.Numeral (Int.ofNat i)] [pos]
      out := out ++ [(cs[i], p)]
    return out
  | _ => return [(n, pos)]

/-- The fact `(= a b)` for a certified rewrite of `a` to `b` (its steps
embedded), or `none` when it does not change `a`. -/
def rwFact {a : Node} (r : Rw a) : EmitM (Option Nat) := do
  if r.1 == a then return none
  let ch ← emitChainWith rewriterExt r.2
  return some (← closeChain a ch)

/-- `eq_resolve`: the fact `b` from the fact `a` (at `pa`) and `(= a b)`. -/
def eqResolveE (pa : Nat) (pe : Option Nat) : EmitM Nat :=
  match pe with
  | none => pure pa
  | some pe => stepE .eq_resolve [] [pa, pe]

/-- `symm` of an optional equality. -/
def symmOpt (p : Option Nat) : EmitM (Option Nat) :=
  match p with
  | none => pure none
  | some p => some <$> stepE .symm [] [p]

/-- `(not (not c))` from the fact `c` at `p`: by the one rule, as the rewriter
may also rewrite `c` itself. -/
def notNotIntroE (c : Node) (p : Nat) : EmitM Nat := do
  let e ← stepN .bool_double_not_elim [.node c] []
  eqResolveE p (← symmOpt (some e))

/-- The fact `true`: `refl`, then `true_elim`. -/
def trueE : EmitM Nat := do
  let p ← stepE .refl [mkTrue.toEo] []
  stepE .true_elim [] [p]

/-- The conjunction of the facts at `ps` (`and_intro`); a single fact is
itself. -/
def andIntroE (ps : List Nat) : EmitM Nat :=
  match ps with
  | [p] => pure p
  | ps => stepE .and_intro [] ps

/-- Derive `(= a b)` from `(=> a b)` at `i₁` and `(=> b a)` at `i₂` by
`implies_elim`, `cnf_equiv_neg1/2` and resolution. -/
def equivOfN (a b : Node) (i₁ i₂ : Nat) : EmitM Nat := do
  let c₄ ← stepE .implies_elim [] [i₁]
  let c₂ ← stepE .implies_elim [] [i₂]
  let e := eqNode a b
  let c₁ ← stepN .cnf_equiv_neg2 [.node e] []
  let c₃ ← stepN .cnf_equiv_neg1 [.node e] []
  let r₁ ← stepN .resolution [.term (.Boolean false), .node a] [c₁, c₂]
  let f₁ ← stepE .factoring [] [r₁]
  let r₂ ← stepN .resolution [.term (.Boolean true), .node a] [c₃, c₄]
  let f₂ ← stepE .factoring [] [r₂]
  let r₃ ← stepN .resolution [.term (.Boolean false), .node b] [f₁, f₂]
  stepE .factoring [] [r₃]

/-- `(= a false)` from the fact `(=> a false)` at `i`: `implies_elim` gives the
clause `(or (not a) false)`, from which resolution with `(not false)` (by
`refl` and `false_elim`) leaves `(not a)`, then `false_intro`. -/
def falseOfE (i : Nat) : EmitM Nat := do
  let c ← stepE .implies_elim [] [i]
  let r ← stepE .refl [mkFalse.toEo] []
  let nf ← stepE .false_elim [] [r]
  let na ← stepE .resolution [.Boolean true, mkFalse.toEo] [c, nf]
  stepE .false_intro [] [na]

end Telos.Preprocess
