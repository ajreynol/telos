import Telos.Rewriter.Rules.Rules
import Telos.Core.Proof.Emit

/-! Reconstruct CPC rule applications for proof output and for testing the
full rule database. Theory strategies use `rewriteByNodes` in `Rules.lean`. -/

open Eo

namespace Telos

def PremProof.toCmds (p : PremProof) : Option (List CCmd) :=
  Proof.cmdsOf ⟨p.v, p.proof⟩

namespace RuleSpec

/-- The steps proving one premise: an `evaluate` step, then `symm` for a
premise written `(= value expr)`. -/
def premiseSteps (p : Premise) (a : Term) (b : Option Term) : List CCmd :=
  match b with
  | some b =>
    -- `(= a v)`, `(= b v)`, `(= v b)`, then `(= a b)`.
    [CCmd.step .evaluate (.cons a .nil) .nil, CCmd.step .evaluate (.cons b .nil) .nil,
      CCmd.step .symm .nil (.cons 0 .nil), CCmd.step .trans .nil (.cons 2 (.cons 0 .nil))]
  | none =>
    [CCmd.step .evaluate (.cons a .nil) .nil] ++
      (if p.symm then [CCmd.step .symm .nil (.cons 0 .nil)] else [])

/-- The translation of `n`, and `c` knowing its type. -/
private def seeded (c : Node.TermTyCache) (n : Node) : Term × Node.TermTyCache :=
  let t := n.toEoShared
  (t.1, c.seed n t.1 t.2)

/-- Translate a binding once, seeding the typing cache for each node.
A list binding is the right-nested tail ending in the operator's nil. -/
private def _root_.Telos.Binding.toEoSeeded (c : Node.TermTyCache) : Binding → Option (Term × Node.TermTyCache)
  | .node n => some (seeded c n)
  | .list k elems seed =>
    match k.eoShape with
    | .rightAssocNil op nil =>
      let (xs, c) := elems.foldl (fun (xs, c) e => let (t, c) := seeded c e; (xs.push t, c)) (#[], c)
      let endTerm := match nil with
        | .const t => t
        | .typed =>
          let ty := ((elems.head? <|> seed).map Node.smtTypeF).getD .None
          typedNilOfType op ty
      some (eoRightAssocNil op endTerm xs.toList, c)
    | _ => none

/-- The CPC command list for applying the rule under the assignment `σ`, and
a typing cache that knows the types of its arguments (their nodes keep them),
so that checking its side conditions does not type them again. -/
def cmds (r : RuleSpec) (m : PMatch) : Option (CCmdList × Node.TermTyCache) :=
  Profile.time "strategy: RARE replay arguments" (fun _ => r.name) fun _ => do
  let σ := m.1
  let (vargs, c) ← r.args.foldlM (init := (#[], ({} : Node.TermTyCache))) fun (ts, c) i => do
    let (t, c) ← (← σ[i]?.join).toEoSeeded c
    return (ts.push t, c)
  let targs ← r.typeArgs.mapM fun (p, i) => do
    -- Generated type arguments refer to a value already in the argument list.
    let t ← match vargs[r.args.idxOf i]? with
      | some t => pure t
      | none => pure (← (← σ[i]?.join).toEoSeeded c).1
    return (p, (CheckType.inferType t).1)
  let args := targs.foldl (fun acc (p, t) => acc.take p ++ [t] ++ acc.drop p) vargs.toList
  -- Premises are written as the rule writes them: `(@bv v w)` as `((_ int_to_bv w) v)`.
  let (prems, c) ← (List.range r.premises.length |>.zip r.premises).foldlM (init := ([], c))
    fun (acc, c) (i, p) => do
    let b : Option Node ← match p.other with
      | some o => (o.instantiate σ (sym := true)).map some
      | none => some none
    let a ← p.expr.instantiate σ (sym := true)
    match m.2.lookup i with
    | some pf => return (acc ++ [← pf.toCmds], c)
    | none =>
      let (ta, c) := seeded c a
      let (tb, c) := match b with
        | some n => let (t, c) := seeded c n; (some t, c)
        | none => (none, c)
      return (acc ++ [premiseSteps p ta tb], c)
  let steps := prems.flatten
  -- The position of the last step of each premise, and its offset from the rule.
  let ends := (prems.scanl (fun n s => n + s.length) 0).tail
  let indices := ends.foldr (fun e acc => .cons (Int.ofNat (steps.length - e)) acc) .nil
  let ruleStep := CCmd.step r.rule (toArgList args) indices
  return ((steps ++ [ruleStep]).foldr .cons .nil, c)

/-- Try a rule from the full database, including those used only to print
proofs of semantic steps. -/
def apply (r : RuleSpec) (n : Node) (prove : Option PremiseProver := none) : Option (Rw n) :=
  let replay := fun mt => do
    if r.lhs.hasBvLit || (r.lhs matches .app .BITVECTOR_ITE _) then none
    let (cs, types) ← r.cmds mt
    applyCmds cs n (r.rhsNode mt.1) types
  (r.applyRaw n prove replay).map finish

end RuleSpec

/-- Rewrite `n` by the named CPC rule, if it applies. -/
def rewriteBy (name : String) (n : Node) : Option (Rw n) :=
  (findRule? name).bind (·.apply n)

/-- Rewrite `n` by the named CPC rule, proving the premises `(= p true)` that
evaluation does not discharge with `prove`. -/
def rewriteByWith (prove : PremiseProver) (name : String) (n : Node) : Option (Rw n) :=
  (findRule? name).bind (·.apply n (some prove))

end Telos
