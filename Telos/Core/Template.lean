import Telos.Core.TemplateRules

/-!
# Template rules

A template rule is a RARE rule whose Logos program builds its conclusion
`(= lhs rhs)` from its arguments, with no condition: `bool-double-not-elim`
takes `x` to `(= (not (not x)) x)`. Its two sides are patterns over the
arguments (`TRule.lhsPat`, `TRule.rhsPat`, `Telos/Core/TPat.lean`), which telos
builds as nodes, so a step by such a rule needs no run of Logos's checker:
`StaticProc.template` (`Telos/Core/Static.lean`) takes it under the side
condition `TRule.Ok`, decided without translating to Logos, and
`verification/TelosProofs/Core/Template.lean` proves the step is accepted.

The rules are generated from the rule specs by `scripts/gen-templates.py`
(`Telos/Core/TemplateRules.lean`), with a proof for each that its program
builds the equation of its patterns.
-/

open Eo
open Smtm

namespace Telos

namespace TRule

/-- The left-hand side, for the arguments `args`. -/
def lhs (r : TRule) (args : List Node) : Option Node :=
  if args.length = r.arity then r.lhsPat.inst args else none

/-- The right-hand side, for the arguments `args`. -/
def rhs (r : TRule) (args : List Node) : Option Node :=
  if args.length = r.arity then r.rhsPat.inst args else none

/-- The side condition of a step from `n` to `m` with the arguments `args`:
the sides are the rule's, the equation and the arguments are well typed, and
the arguments have the types the program needs (`argTys`) and are well typed
as elements where Logos's side condition asks it (`wfArgs`). Decided by
`smtTypeF`, without translating to Logos. -/
def Ok (r : TRule) (args : List Node) (n m : Node) : Prop :=
  r.lhs args = some n ∧ r.rhs args = some m ∧ (Node.eqNode n m).smtTypeF = .Bool ∧
    (∀ a ∈ args, a.smtTypeF ≠ .None) ∧ tysOk r.argTys args = true ∧ wfOk r.wfArgs args = true

instance (r : TRule) (args : List Node) (n m : Node) : Decidable (r.Ok args n m) := by
  unfold Ok; infer_instance

/-- The arguments as a CPC argument list. -/
def argList (args : List Node) : CArgList := argListT (args.map Node.toEo)

/-- `[r args]`, then, with `rev`, `symm` of it: `(= rhs lhs)`. -/
def cmds (r : TRule) (args : List Node) (rev : Bool) : CCmdList :=
  .cons (.step r.rule (argList args) .nil)
    (if rev then .cons (.step .symm .nil (.cons 0 .nil)) .nil else .nil)

end TRule

end Telos
