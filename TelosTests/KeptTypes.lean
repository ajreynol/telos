import Telos.Core.Node.FastType
import Telos.Core.Theory.Booleans.AciNorm

/-! Check the types kept on nodes against the types of their translations.
Going through `smtType` here would use the compiler replacement `smtTypeF`. -/

namespace TelosTests.KeptTypes

open Telos Node Smtm SmtEval

private def keeps (n : Node) (T : SmtType) : Bool :=
  n.fastTy == some T && __smtx_typeof n.toSmt == T

private def distinct (a b : TypeNode) : Node :=
  mkNode .DISTINCT #[.var "a" a, .var "b" b]

private def box (t : TypeNode) : TypeNode :=
  .datatype "Bøx" (.cons "Bøx" (.sum (.cons t .unit) .null) .nil)

private def trees : DtDecl :=
  .cons "Tree" (.sum (.cons .integer .unit) (.sum (.cons (.typeRef "Forest") .unit) .null))
    (.cons "Forest" (.sum .unit (.sum (.cons (.typeRef "Tree") (.cons (.typeRef "Forest") .unit)) .null)) .nil)

private def tree := TypeNode.datatype "Tree" trees
private def forest := TypeNode.datatype "Forest" trees

#guard keeps (distinct tree tree) .Bool
#guard keeps (distinct forest forest) .Bool
#guard keeps (distinct tree forest) .None
#guard keeps (distinct (box tree) (box tree)) .Bool
#guard keeps (distinct (box .boolean) (box .integer)) .None

-- The typed empty sequence and the outer purification use the same datatype.
#guard Id.run do
  let a := Node.var "a" (.sequence tree)
  let b := Node.var "b" (.sequence tree)
  let cat := mkNode .STRING_CONCAT #[a, b]
  let some (.Seq E) := a.fastTy | return false
  return keeps cat (.Seq E) && keeps (mkPurifySkolem cat) (.Seq E)

-- Normalization removes only the empty sequence of the canonical type.
#guard Id.run do
  let a := Node.var "a" (.sequence tree)
  let some isNil := Aci.nil? .STRING_CONCAT a.smtTypeF | return false
  let empty := Node.const (.emptySeq tree)
  return isNil empty && !isNil (.const (.emptySeq forest)) &&
    Aci.check (mkNode .STRING_CONCAT #[empty, a, empty]) a

-- Both the nullary and nonempty tuple forms have a reserved encoding.
#guard keeps (distinct .unitTuple .unitTuple) .Bool
#guard Id.run do
  let t := TypeNode.mkTuple [.integer, tree, TypeNode.mkTuple [.boolean]]
  return keeps (distinct t t) .Bool

-- Invalid tuple fields, lossy names and a renamed singleton declaration
-- cannot use the round-trip rule.
#guard !simpleTy (.Datatype (native_string_lit "@Tuple")
  (.cons (native_string_lit "@Tuple") (.sum (.cons .RegLan .unit) .null) .nil))
#guard !simpleTy (.TypeRef (native_string_lit "@Tuple"))
#guard !simpleTy (.TypeRef [0xd800])
#guard !simpleTy (.Datatype [65] (.cons [66] (.sum .unit .null) .nil))
#guard !simpleTy (.Datatype [65] (.cons [65] (.sum (.cons .None .unit) .null) .nil))

private def xs : Node := .var "xs" (.sequence .boolean)
private def ys : Node := .var "ys" (.sequence .boolean)
private def zs : Node := .var "zs" (.sequence .integer)
private def index : Node := .const (.integer 1)
private def result (z : Node) : Node :=
  applyUF (.skolem .STRINGS_REPLACE_ALL_RESULT #[xs, ys, z]) #[index]

#guard keeps (.skolem .STRINGS_NUM_OCCUR #[xs, ys]) .Int
#guard keeps (applyUF (.skolem .STRINGS_OCCUR_INDEX #[xs, ys]) #[index]) .Int
#guard keeps (result xs) (.Seq .Bool)
#guard (result xs).typeHint == some (.sequence .boolean)
#guard (result zs).fastTy.isNone && (result zs).smtTypeF == .None
#guard (Node.skolem .STRINGS_NUM_OCCUR #[xs, zs]).fastTy.isNone
#guard (applyUF (.skolem .STRINGS_OCCUR_INDEX #[xs, zs]) #[index]).fastTy.isNone

end TelosTests.KeptTypes
