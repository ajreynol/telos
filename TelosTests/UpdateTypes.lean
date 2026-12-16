import Telos.Core.Node.SmtTypeFast

/-! Updates keep a type, including the invalid type for ill-sorted terms.
A selector or tester above an update can therefore use its usual node rule. -/

namespace TelosTests.UpdateTypes

open Telos Node

private def int : Node := .const (.integer 5)
private def tup : Node := .var "p" (TypeNode.mkTuple [.integer, .boolean])
private def put (i : Int) (v : Node) := mkIndexedNode .TUPLE_UPDATE #[i] #[tup, v]

private def invalid (t : Node) : Bool := t.fastTy == some Smtm.SmtType.None

#guard tup.fastTy.isSome && !invalid tup
#guard (put 0 int).fastTy == tup.fastTy
#guard (put 1 mkTrue).fastTy == tup.fastTy
#guard (mkIndexedNode .TUPLE_SELECT #[0] #[put 1 mkTrue]).fastTy == some .Int
#guard invalid (put (-1) int)
#guard invalid (put 2 int)
#guard invalid (put 1 int)
#guard invalid (mkIndexedNode .TUPLE_UPDATE #[0] #[int, int])

private def listTy : TypeNode :=
  .datatype "List" (.cons "List" (.sum .unit (.sum (.cons .integer (.cons (.typeRef "List") .unit)) .null)) .nil)
private def xs := Node.var "xs" listTy
private def update (i j : Nat) (x v : Node) : Node :=
  .app (.node .APPLY_UPDATER (.const (.dtSel listTy i j))) #[x, v]
private def ys := update 1 1 (update 1 0 xs int) xs

#guard xs.fastTy.isSome && !invalid xs
#guard ys.fastTy == xs.fastTy
#guard (Node.app (.node .APPLY_SELECTOR (.const (.dtSel listTy 1 0))) #[ys]).fastTy == some .Int
#guard (Node.app (.node .APPLY_TESTER (.const (.dtCons listTy 1))) #[ys]).fastTy == some .Bool
#guard invalid (update 0 0 xs int)
#guard invalid (update 1 2 xs int)
#guard invalid (update 1 0 xs mkTrue)
#guard invalid (update 1 0 tup int)
#guard invalid (update 1 1 xs int)

end TelosTests.UpdateTypes
