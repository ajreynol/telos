import Lean

/-!
# Copies of definitions, proven equal by unfolding

`delta_copy f g [h₁, …, hₙ]` proves `@f = @g` when `g` is a copy of `f`'s text
whose calls go to copies `g₁, …, gₙ` of the functions `f₁, …, fₙ` that `f`
calls, given `hᵢ : @fᵢ = @gᵢ`. It unfolds `f` and `g`, with the auxiliary
definitions of their recursion (`f._f`, `f._mutual`, `f._unary`,
`f._binary`), rewrites each `gᵢ` back to `fᵢ` (by `rewrite`, or by `simp`
where `gᵢ` also occurs in the types of proofs, as in well-founded recursion's),
and closes the goal by `rfl`. It needs no case analysis, so it serves
structural, well-founded and mutual recursion alike.
-/

namespace Telos.CopyEq

open Lean Meta Elab Tactic

private def isAux : Name → Bool
  | .str _ s => s == "_f" || s == "_mutual" || s == "_unary" || s == "_binary"
  | _ => false

syntax (name := deltaCopy) "delta_copy " ident ppSpace ident (" [" ident,* "]")? : tactic

@[tactic deltaCopy] def evalDeltaCopy : Tactic := fun stx => withMainContext do
  match stx with
  | `(tactic| delta_copy $f $g $[[$hs,*]]?) =>
    let names := #[← realizeGlobalConstNoOverloadWithInfo f, ← realizeGlobalConstNoOverloadWithInfo g]
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let target ← deltaExpand target fun n => names.contains n || isAux n
    replaceMainGoal [← goal.replaceTargetDefEq target]
    for h in (hs.map (·.getElems)).getD #[] do
      try evalTactic (← `(tactic| rewrite [← $h:ident]))
      catch _ =>
        try evalTactic (← `(tactic| simp only [← $h:ident]))
        catch _ => pure ()
    unless (← getGoals).isEmpty do
      evalTactic (← `(tactic| rfl))
  | _ => throwUnsupportedSyntax

end Telos.CopyEq
