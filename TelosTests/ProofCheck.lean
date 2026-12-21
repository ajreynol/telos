import Telos.Core.Step.StaticCommands
import TelosTests.Check.FastCheck
import TelosTests.Check.FastTranslation
import Telos.Core.Proof.Shared

/-! Independently replay exported steps in tests, including the translation
conditions, closure of scopes, and the exact final equation. -/

open Eo

namespace Telos

/- Deciding the specification is for independent proof checks only. -/
@[csimp] theorem runFromEmpty_csimp : @runFromEmpty = @FastCheck.runFromEmpty :=
  funext fun cmds => (FastCheck.runFromEmpty_eq cmds).symm

instance (cs : CCmdList) (n m : Node) : Decidable (ProvesEq cs n m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Telos

namespace Telos.Proof

/-- Translate proof arguments for the independent checker. The printer uses
the nodes and sorts directly, so this check does not depend on its output. -/
partial def PArg.toEo : PArg → Term
  | .node n => n.toEo
  | .sort t => t.toEo
  | .nodes xs => eoList (xs.map Node.toEo)
  | .list k nil xs =>
    match k.eoShape with
    | .rightAssocNil op _ => eoRightAssocNil op nil.toEo (xs.map Node.toEo)
    | _ => .Stuck
  | .bit i n => .Apply (.UOp1 ._at_bit (.Numeral i)) n.toEo
  | .word bits => eoRightAssocNil ._at_from_bools (.Binary 0 0) (bits.map PArg.toEo)
  | .app op args =>
    let ts := args.map PArg.toEo
    match op.eoShape, args with
    | .rightAssocNil head _, .word bits :: _ =>
      match listNil? op.getKind (.bitVector bits.length) with
      | some nil => eoRightAssocNil head nil.toEo ts
      | none => .Stuck
    | shape, _ => shape.toEo ts

private def toArgList : List Term → CArgList
  | [] => .nil
  | t :: ts => .cons t (toArgList ts)

/-- The checker commands of the steps, with premises relative to the top of the
stack of facts, as the checker reads them. -/
def toCmds (steps : Array Step) : List CCmd := Id.run do
  -- `slot[j]` is the stack position of step `j`'s fact
  let mut slot : Array Nat := #[]
  let mut height : Nat := 0
  let mut cmds : Array CCmd := #[]
  -- the steps of the assumptions not closed yet, innermost last
  let mut open_ : Array Nat := #[]
  for s in steps do
    let rel := fun (p : Nat) => Int.ofNat (height - 1 - slot[p]!)
    let prems := s.premises.foldr (fun p acc => .cons (rel p) acc) .nil
    match s.kind with
    | .step =>
      cmds := cmds.push (.step s.rule.toCpc (toArgList (s.args.map PArg.toEo)) prems)
      slot := slot.push height
      height := height + 1
    | .assume =>
      cmds := cmds.push (.assume_push ((s.args.head?.map PArg.toEo).getD .Stuck))
      open_ := open_.push slot.size
      slot := slot.push height
      height := height + 1
    | .pop =>
      cmds := cmds.push (.step_pop s.rule.toCpc (toArgList (s.args.map PArg.toEo)) prems)
      -- the conclusion replaces the last open assumption and the facts above it
      let k := open_.back?.getD 0
      open_ := open_.pop
      let h := slot[k]!
      slot := slot.push h
      height := h + 1
  return cmds.toList

/-- The checker commands of the CPC proof of `(= t s)` for a certified rewrite
of `t` to `s`. Its last fact is `(= t s)`. -/
def cmdsOf {t : Node} (r : Rw t) (X : Ext := .none) : Option (List CCmd) :=
  match emitProof r X with
  | .ok steps => some (toCmds steps)
  | .error _ => none

def proves (steps : Array Step) (n m : Node) : Bool :=
  decide (ProvesEq ((toCmds steps).foldr .cons .nil) n m)

/-- Rewriting and proof reconstruction keep their arguments in Telos form. -/
def nodeArgs (steps : Array Step) : Bool :=
  steps.all fun step => step.args.all fun
    | .node _ | .sort _ | .nodes .. | .list .. => true
    | _ => false

/-- Check the specification as well as the two orientations used by the
rewriter and the equality solver. -/
def checkStatic (p : StaticProc) (n m : Node) : Bool := Id.run do
  let .ok (_, st) := (emitStatic p n m).run {} | return false
  let .ok (_, rev) := (emitStatic p n m true).run {} | return false
  return decide (ProvesEq (p.cmds n m) n m) && nodeArgs st.steps && nodeArgs rev.steps &&
    proves st.steps n m && proves rev.steps m n

def checkRewrite {n : Node} (r : Rw n) (X : Ext := .none) : Bool :=
  (emitProof r X).toOption.any (proves · n r.1)

end Telos.Proof
