import Telos.Rewriter.Rewrite
import Telos.Core.Proof.Emit

/-! One-bit comparisons simplify in both orientations, with checked CPC proofs.
Wider comparisons and comparisons without a constant keep their word form. -/

open Telos Telos.Node

namespace TelosTests.BvComp

private def x : Node := .var "x" (.bitVector 1)
private def y : Node := .var "y" (.bitVector 1)
private def wide : Node := .var "wide" (.bitVector 4)
private def bit (v : Int) : Node := .const (.bitVector 1 v)
private def comp (a b : Node) : Node := mkNode .BITVECTOR_COMP #[a, b]

private def checks (n expected : Node) : Bool :=
  let r := rewriteCert n
  r.1 == expected && (Proof.proofOf r).isOk

#guard checks (comp x (bit 1)) x
#guard checks (comp (bit 1) x) x
#guard checks (comp x (bit 0)) (mkNode .BITVECTOR_NOT #[x])
#guard checks (comp (bit 0) x) (mkNode .BITVECTOR_NOT #[x])
#guard checks (comp (mkNode .BITVECTOR_NOT #[x]) (bit 0)) x
#guard checks (comp (bit 0) (mkNode .BITVECTOR_NOT #[x])) x
#guard checks (comp (bit 0) (bit 1)) (bit 0)
#guard checks (comp (bit 1) (bit 1)) (bit 1)
#guard checks (comp x y) (comp x y)
#guard checks (comp wide (.const (.bitVector 4 1))) (comp wide (.const (.bitVector 4 1)))
#guard checks (comp (.const (.bitVector 4 0)) wide) (comp (.const (.bitVector 4 0)) wide)

-- Reductions compare against zero or all ones at the operand's width.
-- Their result has width one, including when the operand is itself a reduction.
private def reductionTypes (k : Kind) : Bool :=
  let reduce (a : Node) := mkNode k #[a]
  (reduce wide).fastTy == some (.BitVec 1) &&
  (reduce (reduce wide)).fastTy == some (.BitVec 1) &&
  (reduce mkTrue).fastTy == some Smtm.SmtType.None &&
  termTyF (reduce wide).toEo == .BitVec 1 &&
  termTyF (reduce mkTrue).toEo == .None

#guard reductionTypes .BITVECTOR_REDAND
#guard reductionTypes .BITVECTOR_REDOR

end TelosTests.BvComp
