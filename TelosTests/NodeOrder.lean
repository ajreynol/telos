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

-- `addShared` orders terms as `add` does, those numbered after them too
#guard
  let x : Node := .var "x" .integer
  let int (i : Int) : Node := .const (.integer i)
  let sum := Node.mkNode .ADD #[instConst, x, int 7]
  let prod := Node.mkNode .MULT #[instConst, x]
  let nested := Node.mkNode .ADD #[Node.mkNode .MULT #[x, sum], prod]
  let input := (inputOrder.parse (int 3)).parse (Node.mkNode .MULT #[x, x])
  let added := [prod, nested, Node.mkNode .GEQ #[sum, int 3], int 9]
  let ts := added ++ [x, int 3, int 7, int 11, sum, instConst, Node.mkNode .MULT #[x, x],
    Node.mkNode .MULT #[x, prod], Node.mkNode .MULT #[x, sum]]
  let later (o : NodeOrder) : NodeOrder := (o.extend (Node.mkNode .MULT #[x, prod])).withLocal (int 11)
  let a := later (added.foldl NodeOrder.add input)
  let b := later (added.foldl NodeOrder.addShared input)
  a.added.size == 0 && b.added.size > 4 && ts.all fun s => ts.all fun t =>
    a.lt s t == b.lt s t && a.ltStable s t == b.ltStable s t
