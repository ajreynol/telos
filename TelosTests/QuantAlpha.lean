import Telos.Solver.Theory.Quantifiers.AlphaEquivalence
import Telos.Rewriter.Theory.Quantifiers

open Telos Telos.Solver

-- Swapping the outer equality must not change which variables are numbered.
#guard
  let x : Node := .boundVar "x" .integer
  let y : Node := .boundVar "y" .integer
  let zero : Node := .const (.integer 0)
  let inner := QuantifiersRewriter.mkQuant .FORALL #[y] (Node.mkNode .GEQ #[y, zero])
  let skolem : Node := .skolem .QUANTIFIERS_SKOLEMIZE #[inner, zero]
  let a := Node.eqNode x skolem
  let b := Node.mkNode .GEQ #[skolem, zero]
  Quantifiers.alphaKey Node.lt #[x] (Node.eqNode a b) ==
    Quantifiers.alphaKey Node.lt #[x] (Node.eqNode b a)
