import Telos.Core.Node.Key
import Telos.Core.Node.FastType
import Telos.Core.Theory.Sets.Lemmas

/-!
# Models that determine `set.choose`

The element that `set.choose` gives of a set is fixed, but known only for a
set with one element, and for the empty set (the default of the sort). cvc5
gives the operator any function that its lemma allows, so the model of a `sat`
may choose from a set in a way that the model check cannot decide.

`choiceConstraints` says that each set chosen from is of a kind that the check
decides. When it rejects a model, the solver looks for one that satisfies them
too (`Telos/Frontend/Solve.lean`), and the check is again that of the input.
-/

namespace Telos.Frontend

open Node

/-- The constant that is the default of a sort of constants. -/
def defaultConst? : TypeNode → Option Node
  | .boolean => some mkFalse
  | .integer => some (.const (.integer 0))
  | .real => some (.const (.rational 0))
  | .string => some (.const (.string []))
  | .bitVector w => some (.const (.bitVector w 0))
  | _ => none

/-- The sets that the terms of `as` choose from, without those of a bound
variable. -/
partial def chosenSets (as : List Node) : Array Node :=
  let rec go (n : Node) : StateM (Std.HashMap Key Bool × Array Node) Bool := do
    -- (whether `n` has a bound variable)
    if let some b := (← get).1.get? ⟨n⟩ then return b
    let b ← match n with
      | .boundVar .. => pure true
      | .app _ cs => cs.foldlM (init := false) fun b c => return (← go c) || b
      | _ => pure false
    if !b then
      if let .app (.kind .SET_CHOOSE) #[A] := n then modify fun (m, out) => (m, out.push A)
    modify fun (m, out) => (m.insert ⟨n⟩ b, out)
    return b
  ((as.forM fun a => do let _ ← go a).run ({}, #[])).2.2

/-- Each set that `as` choose from has one element, or is empty and has the
default of the sort as its choice. -/
def choiceConstraints (as : List Node) : List Node :=
  (chosenSets as).toList.map fun A =>
    let one := eqNode A (mkNode .SET_SINGLETON #[SetsLemma.choose A])
    match A.typeHint with
    | some (.set E) => match defaultConst? E with
      | some d => orNode one (mkNode .AND #[eqNode A (.const (.emptySet E)), eqNode (SetsLemma.choose A) d])
      | none => one
    | _ => one

end Telos.Frontend
