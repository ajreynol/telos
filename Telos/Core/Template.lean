import Telos.Core.Template.Rules
import Telos.Core.Check.FastTranslation

/-!
# Template rules

A template rule is a RARE rule whose Logos program builds its conclusion
`(= lhs rhs)` from its arguments, with no condition: `bool-double-not-elim`
takes `x` to `(= (not (not x)) x)`. Its two sides are patterns over the
arguments (`TRule.lhsPat`, `TRule.rhsPat`, `Telos/Core/Template/Pattern.lean`), which telos
builds as nodes, so a step by such a rule needs no run of Logos's checker:
`StaticProc.template` (`Telos/Core/Step/Static.lean`) takes it under the side
condition `TRule.Ok`, decided without translating to Logos, and
`verification/TelosProofs/Core/Template.lean` proves the step is accepted.

The rules are generated from the rule specs by `scripts/gen/templates.py`
(`Telos/Core/Template/Rules.lean`), with a proof for each that its program
builds the equation of its patterns.

A rule over sequences whose program takes the type `(Seq T)` as an argument is
taken for strings: its type arguments are `(Seq Char)` (`TRule.tyArgs`), the
arguments they are the type of are asked to be strings (`TRule.argTys`), and its
right-hand side is the one for strings, as in `str-substr-empty-range`, whose
`($seq_empty (Seq @T0))` is `""`.

A rule may have premises `(= a b)`, also patterns (`TRule.premPats`). A step by
such a rule takes certified rewrites that prove the premises (`Certified.prem`):
Logos's soundness of the rule's step, from valid premises
(`LogosFacts.step_sound`), makes it an equivalence.
-/

open Eo

namespace Telos

namespace TRule

/-- The left-hand side, for the arguments `args`. -/
def lhs (r : TRule) (args : List Node) : Option Node :=
  if args.length = r.arity then r.lhsPat.inst args else none

/-- The right-hand side, for the arguments `args`. -/
def rhs (r : TRule) (args : List Node) : Option Node :=
  if args.length = r.arity then r.rhsPat.inst args else none

/-- The sides of the premises `(= a b)`, for the arguments `args`. -/
def prems (r : TRule) (args : List Node) : Option (List (Node × Node)) :=
  if args.length = r.arity then
    r.premPats.mapM fun (a, b) => do return (← a.inst args, ← b.inst args)
  else none

/-- The premises as CPC formulas, for the argument terms `xs`. -/
def premTerms (r : TRule) (xs : List Term) : List Term :=
  r.premPats.map fun (a, b) => eoApp2 UserOp.eq (a.term xs) (b.term xs)

/-- CPC constructs each terminator from the type of its first operand.
Its binary literals require a width below 2^32. -/
def bvHeadOk (r : TRule) (args : List Node) : Bool :=
  r.bvHeads.all fun p =>
    match (p.inst args).bind Node.checkedWidth with
    | some w => w < 4294967296
    | _ => false

/-- A polymorphic concatenation needs a representable sequence type.
A sum starting with a length or index needs the integer zero terminator. -/
def strHeadsOk (r : TRule) (args : List Node) : Bool :=
  r.strHeads.all fun (k, p) =>
    match k, (p.inst args).bind Node.checkedType with
    | .STRING_CONCAT, some .string => true
    | .STRING_CONCAT, some t@(.sequence _) => t.valid
    | .ADD, some .integer => true
    | _, _ => false

/-- The side condition of a step from `n` to `m` with the arguments `args`,
premises aside: the sides are the rule's, the equation and the arguments are
well typed, and the arguments have the types the program needs (`argTys`) and
are well typed as elements where Logos's side condition asks it (`wfArgs`).
All checks use the instantiated nodes and their Telos sorts. -/
def SidesOk (r : TRule) (args : List Node) (n m : Node) : Prop :=
  r.lhs args = some n ∧ r.rhs args = some m ∧ (Node.eqNode n m).checkedBool = true ∧
    Node.allChecked args = true ∧ tysOk r.argTys args = true ∧ wfOk r.wfArgs args = true ∧
    r.bvHeadOk args = true ∧ r.strHeadsOk args = true

/-- The side condition of a step by a rule with no premises (`StaticProc.template`). -/
def Ok (r : TRule) (args : List Node) (n m : Node) : Prop :=
  r.premPats = [] ∧ r.SidesOk args n m

/-- The side condition of a step by a rule from the premises `ps`
(`Certified.prem`): `SidesOk`, and `ps` are the rule's premises, well typed. -/
def PremOk (r : TRule) (args : List Node) (ps : List (Node × Node)) (n m : Node) : Prop :=
  r.SidesOk args n m ∧ r.prems args = some ps ∧ ∀ p ∈ ps, (Node.eqNode p.1 p.2).checkedBool = true

instance (r : TRule) (args : List Node) (n m : Node) : Decidable (r.SidesOk args n m) := by
  unfold SidesOk; infer_instance

instance (r : TRule) (args : List Node) (n m : Node) : Decidable (r.Ok args n m) := by
  unfold Ok; infer_instance

instance (r : TRule) (args : List Node) (ps : List (Node × Node)) (n m : Node) :
    Decidable (r.PremOk args ps n m) := by
  unfold PremOk; infer_instance

/-- The arguments as a CPC argument list, with the type arguments (`tyArgs`). -/
def argList (r : TRule) (args : List Node) : CArgList := argListT (insertAt r.tyArgs (args.map Node.toEo))

/-- `[r args]`, then, with `rev`, `symm` of it: `(= rhs lhs)`. -/
def cmds (r : TRule) (args : List Node) (rev : Bool) : CCmdList :=
  .cons (.step r.rule (r.argList args) .nil)
    (if rev then .cons (.step .symm .nil (.cons 0 .nil)) .nil else .nil)

end TRule

end Telos
