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

-- wide constants with the same low 64 bits have their own numbers (`Const.hashFull`)
#guard
  let bv (v : Nat) : Node := .const (.bitVector 256 v)
  let ts := [bv 5, bv (2 ^ 64 + 5), bv (2 ^ 200 + 5), bv (2 ^ 256 - 1), bv (2 ^ 64 - 1)]
  let order := ts.foldl (·.parse ·) inputOrder
  (ts.filterMap order.id?).eraseDups.length == ts.length
