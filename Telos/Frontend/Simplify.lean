import Telos.Frontend.ProofCheck
import Telos.Core.Node.CheckedType
import Telos.Frontend.Script
import Telos.Core.Node.PrintLet
import Telos.Rewriter.Rewrite
import Telos.Rewriter.Theory.BVExtractProof

/-!
# `simplify` queries

Rewrites the term of each `(simplify t)` of a script (`Telos/Frontend/Script.lean`),
as cvc5 does, optionally with its CPC proof.
-/

open Eo
open Logos
open SmtEval

namespace Telos.Frontend

/-- The result of simplifying one term. -/
structure Result where
  source : String
  /-- The rewritten term, in SMT-LIB syntax, or an error. -/
  output : Except String String
  /-- The CPC proof of the rewrite, if requested: Eunoia commands in parentheses,
as cvc5's `get-proof` prints a proof. -/
  proof : Option (Except String String) := none

/-- Rewrite `t` and optionally print and check its CPC proof. -/
def simplify (sc : Script) (q : Query) (withProof : Bool) (strictUserPatterns : Bool := false) : Result :=
  match q.node with
  | .error e => { source := q.source, output := .error e }
  | .ok t =>
    if t.checkedType.isNone then
      { source := q.source, output := .error "the term is not well typed" }
    else
      let r := rewriteCert t (strictUserPatterns := strictUserPatterns)
      let proof := if withProof then
        some (do
          let p ← Proof.proofOf r rewriterExt
          let text := p.render sc.names sc.decls t r.1
          -- Parse the printed proof and check it again with Telos's checker.
          match ProofCheck.check text with
          -- In parentheses, as cvc5's `get-proof` prints a proof.
          | .ok .correct => pure ("(\n" ++ text ++ ")\n")
          | .ok _ => throw "internal error: Logos does not accept the printed proof"
          | .error e => throw s!"internal error: Logos cannot parse the printed proof: {e}")
        else none
      { source := q.source, output := .ok (r.1.toSmtLibLet sc.dtNames), proof }

/-- The output does not depend on whether a proof is produced. -/
theorem simplify_output (sc : Script) (q : Query) (b₁ b₂ : Bool) :
    (simplify sc q b₁).output = (simplify sc q b₂).output := by
  unfold simplify
  split <;> (try split) <;> rfl

end Telos.Frontend
