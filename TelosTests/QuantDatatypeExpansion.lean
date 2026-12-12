import Telos.Rewriter.Rewrite
import Telos.Core.Proof.Emit
import Telos.Solver.Theory.Quantifiers.LemmaProof

/-! Tester-guided datatype expansion preserves the remaining binders, avoids
capturing field variables, and respects strict user patterns. -/

open Telos Telos.Node Telos.QuantifiersRewriter

namespace TelosTests.QuantDatatypeExpansion

private def T : TypeNode := .datatype "T"
  (.cons "T" (.sum (.cons .integer .unit) (.sum (.cons .boolean .unit) .null)) .nil)
private def d : Node := mkBoundVar "d" T
private def p : Node := .var "p" (.function .integer .boolean)
private def selector : Node := .app (.node .APPLY_SELECTOR (.const (.dtSel T 0 0))) #[d]
private def tester : Node := .app (.node .APPLY_TESTER (.const (.dtCons T 0))) #[d]
private def body : Node := mkNode .OR #[notNode tester, applyUF p #[selector]]
private def q : Node := forallNode #[d] body

private def checks (n expected : Node) : Bool :=
  let r := rewriteCert n
  r.1 == expected && (Proof.proofOf r rewriterExt).isOk

#guard (dtVarExpand q).any fun r => (Proof.proofOf r rewriterExt).isOk
#guard checks q (forallNode #[mkBoundVar "@dtexpand.0" .integer]
  (applyUF p #[mkBoundVar "@dtexpand.0" .integer]))

-- Splitting a binder after another one needs a certified variable reordering.
#guard
  let k := mkBoundVar "k" .integer
  let pred : Node := .var "pred" (.function .integer (.function .integer .boolean))
  let n := forallNode #[k, d] (mkNode .OR #[notNode tester, applyUF pred #[k, selector]])
  let field := mkBoundVar "@dtexpand.0" .integer
  checks n (forallNode #[k, field] (applyUF pred #[k, field]))

-- An existing variable with the field-name prefix stays distinct.
#guard
  let k := mkBoundVar "@dtexpand.0" .integer
  let pred : Node := .var "pred" (.function .integer (.function .integer .boolean))
  let n := forallNode #[k, d] (mkNode .OR #[notNode tester, applyUF pred #[k, selector]])
  let field := mkBoundVar "@dtexpand.1" .integer
  checks n (forallNode #[k, field] (applyUF pred #[k, field]))

private def patterns : Node := mkNode .INST_PATTERN_LIST #[mkNode .INST_PATTERN #[selector]]
private def patterned : Node := mkNode .FORALL #[mkNode .BOUND_VAR_LIST #[d], body, patterns]

#guard (dtVarExpand patterned).any fun r => (Proof.proofOf r rewriterExt).isOk
#guard
  let r := rewriteCert patterned (strictUserPatterns := true)
  r.1.getChildren[0]? == some (mkNode .BOUND_VAR_LIST #[d]) && (Proof.proofOf r rewriterExt).isOk

-- An unguarded datatype variable does not request this rewrite.
#guard (dtVarExpand (forallNode #[d] (applyUF p #[selector]))).isNone

-- A dynamic split must certify the whole lemma even when the split binder moves.
#guard
  let k := mkBoundVar "k" .integer
  let intField := mkBoundVar "i" .integer
  let boolField := mkBoundVar "b" .boolean
  let c0 := QuantRewrite.splitConstructor T 0
  let c1 := QuantRewrite.splitConstructor T 1
  let term := c0 [k]
  let body := eqNode d term
  let lhs := forallNode #[d, k] body
  let annotated := mkNode .FORALL #[mkNode .BOUND_VAR_LIST #[k, d], body, mkNode .INST_PATTERN_LIST #[]]
  let rhs := mkNode .AND #[
    forallNode #[k, intField] (eqNode (c0 [intField]) term),
    forallNode #[k, boolField] (eqNode (c1 [boolField]) term)]
  [lhs, annotated].all fun n =>
    let lem := eqNode n rhs
    let p := Solver.Quantifiers.LemmaProof.prove { id := "QUANTIFIERS_DSPLIT", lem, dsplit := some lhs }
    p.bind (Solver.EqProof.check #[]) == some (lem, mkTrue)

end TelosTests.QuantDatatypeExpansion
