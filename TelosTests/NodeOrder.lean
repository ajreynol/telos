import Telos.Core.Node.NodeOrder

open Telos

private def inputOrder : NodeOrder :=
  { decl := ({} : Std.HashMap String Nat).insert "x" 0 }

private def instConst : Node := .var "@ic.0.0" .integer

#guard ((inputOrder.extend instConst).id? instConst).isSome

#guard
  let quotient := Node.skolem .PURIFY
    #[Node.mkNode .INTS_DIVISION_TOTAL #[instConst, .const (.integer 4)]]
  let order := { inputOrder with fresh := inputOrder.numberFresh {} quotient }
  order.lt instConst quotient
