import Telos.Rewriter.Rules.Rules
import Telos.Core.Proof.Emit

/-! Emit a matched RARE rule from the substitution and its premises. A
match can help print a semantic step, but cannot certify a rewrite. -/

namespace Telos

open Proof

/-- A list argument retains its terminator even with zero or one operand.
For an empty run, the matcher saved a sibling to supply the sort. -/
private def Binding.arg? : Binding → Option PArg
  | .node n => some (.node n)
  | .list k xs seed => do
    match k with
    | .OR => return .list .or .mkFalse xs
    | .AND => return .list .and .mkTrue xs
    | .REGEXP_INTER => return .reList true xs
    | .REGEXP_UNION => return .reList false xs
    | .REGEXP_CONCAT => return .reConcat xs
    | _ =>
      let op ← match k with
        | .STRING_CONCAT => some Eo.UserOp.str_concat
        | .ADD => some .plus
        | .MULT => some .mult
        | .BITVECTOR_CONCAT => some .concat
        | .BITVECTOR_AND => some .bvand
        | .BITVECTOR_OR => some .bvor
        | .BITVECTOR_XOR => some .bvxor
        | .BITVECTOR_MULT => some .bvmul
        | .BITVECTOR_ADD => some .bvadd
        | _ => none
      let t ← (xs.head? <|> seed).bind Node.checkedType
      return .list op (← listNil? op t) xs

private def RuleSpec.arguments? (r : RuleSpec) (σ : Subst) : Option (List PArg) := do
  let args ← r.args.mapM fun i => σ[i]?.join.bind Binding.arg?
  let types ← r.typeArgs.mapM fun (pos, i) => do
    let .node n ← σ[i]?.join | none
    return (pos, PArg.sort (← n.checkedType))
  return insertAt types args

/-- An evaluated premise may need symmetry or a common value for both
sides. Refer to the facts directly, even inside a surrounding proof. -/
private def Premise.emit (p : Premise) (σ : Subst) : EmitM Nat := do
  let some a := p.expr.instantiate σ (sym := true) | throw "unbound premise"
  let f ← push ⟨.evaluate, [.node a], [], .step⟩
  if let some other := p.other then
    let some b := other.instantiate σ (sym := true) | throw "unbound premise"
    let g ← push ⟨.evaluate, [.node b], [], .step⟩
    let back ← push ⟨.symm, [], [g], .step⟩
    push ⟨.trans, [], [f, back], .step⟩
  else if p.symm then push ⟨.symm, [], [f], .step⟩
  else return f

def RuleSpec.emit (r : RuleSpec) (mt : PMatch) : EmitM Nat := do
  let some args := r.arguments? mt.1 | throw s!"{r.name}: missing argument"
  let facts ← r.premises.zipIdx.mapM fun (p, i) =>
    match mt.2.lookup i with
    | some pf => do closeChain pf.e (← emitChain pf.proof)
    | none => p.emit mt.1
  push ⟨r.rule, args, facts, .step⟩

end Telos
