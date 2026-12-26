import Telos.Core.Node.CheckedType
import Telos.Core.Node.EoNe
import Telos.Core.Node.FastType
import Telos.Core.Node.SmtTypeFast
import Telos.Core.Theory.Booleans.AciNorm
import Telos.Core.Theory.Quantifiers.FreeVars
import Telos.Solver.Prop.SatProof

/-! Check native typing against the types of the translated nodes.
Going through `smtType` here would use the compiler replacement `smtTypeF`. -/

namespace TelosTests.KeptTypes

open Telos Node Smtm SmtEval

private def keeps (n : Node) (T : SmtType) : Bool :=
  n.fastTy == some T && n.checkedType == TypeNode.ofSmt T && __smtx_typeof n.toSmt == T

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

-- Sharing the block check still requires membership of each requested sort.
#guard !(TypeNode.datatype "Missing" trees).valid
#guard !(TypeNode.datatype "Tree" (.cons "Tree" (.sum .unit .null) trees)).valid
#guard !(TypeNode.datatype "Tree" (.cons "@Reserved" (.sum .unit .null) trees)).valid
#guard DtDecl.userName "" && DtDecl.userName "Δ@x" && !DtDecl.userName "@Δ"

-- Each block has two references to the same previous sort. Rechecking all
-- the fields at every use would visit the leaf exponentially many times.
#guard Id.run do
  let t := (List.range 38).foldl (fun t i =>
    let name := "Pair" ++ toString i
    TypeNode.datatype name (.cons name (.sum (.cons t (.cons t .unit)) .null) .nil)) tree
  return t.valid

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
  let some t := a.checkedType | return false
  let some isNil := Aci.nil? .STRING_CONCAT t | return false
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

-- The input shares both arguments at every level. Typing must preserve that
-- sharing.
#guard ((List.range 40).foldl (fun t _ => andNode t t) mkTrue).fastTy == some .Bool
#guard (mkNode .OR (Array.replicate 16384 mkFalse)).fastTy == some .Bool

#guard ((List.range 40).foldl (fun t _ => andNode t t) mkTrue).checkedBool
#guard (mkNode .OR (Array.replicate 16384 mkFalse)).checkedBool

-- The same sub-sort is used twice at each level. Both declaration checks
-- and implicit list terminators should reuse those sub-sorts.
#guard Id.run do
  let t := (List.range 38).foldl (fun t _ => TypeNode.array t t) .integer
  return t.valid && checkKind .DISTINCT [t, t] == some .boolean

#guard !(applyUF mkTrue #[]).sameCheckedType (applyUF mkFalse #[])

-- Free and bound applications consume a curried sort one argument at a time.
#guard Id.run do
  let ty := TypeNode.function .integer (.function .boolean .regExp)
  let fs : List Node := [.var "f" ty, .boundVar "f" ty]
  return fs.all fun f =>
    keeps (applyUF f #[index]) (.FunType .Bool .RegLan) &&
    keeps (applyUF f #[index, mkTrue]) .RegLan &&
    keeps (applyUF f #[index, index]) .None &&
    (applyUF f #[index, mkTrue, mkTrue]).checkedType.isNone &&
    (applyUF f #[]).checkedType.isNone

-- Binder lists are checked in context. A variable's name alone does not
-- determine its sort.
#guard Id.run do
  let x := Node.boundVar "x" .integer
  let y := Node.boundVar "x" .boolean
  let vs := mkNode .BOUND_VAR_LIST #[x, y]
  let q := mkNode .FORALL #[vs, y]
  return vs.checkedType.isNone && keeps q .Bool &&
    (mkNode .FORALL #[vs, x]).checkedType.isNone &&
    (mkNode .EXISTS #[mkNode .BOUND_VAR_LIST #[index], y]).checkedType.isNone &&
    (Node.skolem .QUANTIFIERS_SKOLEMIZE #[q, index]).checkedBool &&
    (Node.skolem .QUANTIFIERS_SKOLEMIZE #[q, .const (.integer 2)]).checkedType.isNone

#guard (mkNode .ITE #[mkTrue, mkTrue, index]).checkedType.isNone
#guard (mkNode .ADD #[mkTrue, mkTrue]).checkedType.isNone
#guard (Node.const (.bitVector 2 4)).checkedType.isNone
#guard (Node.const (.string [0x30000])).checkedType.isNone
#guard (Node.var "bad" (.bitVector (-1))).checkedType.isNone
#guard (Node.var "bad" (.tuple .integer .boolean)).checkedType.isNone
#guard (Node.var "bad" (.array .regExp .boolean)).checkedType.isNone
#guard (Node.var "bad" (.sequence (.function .integer .integer))).checkedType.isNone
#guard (Node.var "bad" (box (.typeRef "Unknown"))).checkedType.isNone
#guard (Node.var "bad" (box (.typeRef "Bøx"))).checkedType.isNone

-- Both propagation modes must check every learned literal, even when the
-- database already contains a contradiction. A name alone cannot key a type.
open Solver.SatProof

#guard Id.run do
  let p := Node.var "p" .boolean
  let shared := (List.range 40).foldl (fun t _ => orNode t t) p
  let db := #[#[p], #[notNode p]]
  let bad := #[Node.var "p" .integer]
  return boolTree shared && checkLearned db [#[shared], #[shared]] &&
    checkHinted db [#[p], #[p]] [#[0], #[2], #[1, 3]] &&
    checkHintedFast db [#[p], #[p]] [#[0], #[2], #[1, 3]] &&
    !checkLearned db [#[p], bad] && !checkHinted db [#[p], bad] [#[0], #[0, 1], #[0, 1]] &&
    !checkHintedFast db [#[p], bad] [#[0], #[0, 1], #[0, 1]]

-- The check over numbers: a refutation, with each clause's hint in order; then
-- one with a missing clause in a hint, a clause that does not follow, a hint
-- that names the clause it is for or one that does not exist, and no hint for
-- the empty clause.
#guard Id.run do
  let p := Node.var "p" .boolean
  let q := Node.var "q" .boolean
  let r := Node.var "r" .boolean
  let no := Node.notNode
  let db : Array Clause := #[#[p, q], #[no p, q], #[no q, r], #[no q, no r]]
  let check (learned : List Clause) (hints : List (Array Nat)) :=
    Numbered.check (db.foldl Numbered.State.add {}) 1 learned hints
  return check [#[q]] [#[0, 1], #[4, 2, 3]] && check [#[q, no q], #[q], #[r]] [#[0, 1], #[0, 1], #[5, 2], #[5, 6, 3]] &&
    !check [#[q]] [#[0], #[4, 2, 3]] && !check [#[q]] [#[0, 1], #[4, 2]] && !check [#[p]] [#[0, 1], #[4, 2, 3]] &&
    !check [#[p]] [#[4], #[4]] && !check [#[q]] [#[0, 1, 9], #[9]] && !check [#[q]] [#[0, 1]] &&
    -- (a hint out of order is for `checkHinted`)
    !check [#[q]] [#[1, 0], #[2, 3, 4]] && checkHintedFast db [#[q]] [#[1, 0], #[2, 3, 4]]

-- The checked rules take native integer indices, including malformed ones.
private def word : Node := .var "w" (.bitVector 8)

#guard keeps (mkIndexedNode .BITVECTOR_EXTRACT #[7, 3] #[word]) (.BitVec 5)
#guard keeps (mkIndexedNode .BITVECTOR_EXTRACT #[8, 0] #[word]) .None
#guard keeps (mkIndexedNode .BITVECTOR_EXTRACT #[1, 2] #[word]) .None
#guard keeps (mkIndexedNode .BITVECTOR_EXTRACT #[1, -1] #[word]) .None
#guard keeps (mkIndexedNode .BITVECTOR_REPEAT #[2] #[word]) (.BitVec 16)
#guard keeps (mkIndexedNode .BITVECTOR_REPEAT #[0] #[word]) .None
#guard keeps (mkIndexedNode .BITVECTOR_ZERO_EXTEND #[4] #[word]) (.BitVec 12)
#guard keeps (mkIndexedNode .BITVECTOR_SIGN_EXTEND #[-1] #[word]) .None
#guard keeps (mkIndexedNode .BITVECTOR_ROTATE_LEFT #[12] #[word]) (.BitVec 8)
#guard keeps (mkIndexedNode .BITVECTOR_ROTATE_RIGHT #[0] #[mkTrue]) .None
#guard keeps (mkIndexedNode .INT_TO_BITVECTOR #[8] #[index]) (.BitVec 8)
#guard keeps (mkIndexedNode .INT_TO_BITVECTOR #[-1] #[index]) .None

#guard Id.run do
  let t := Node.var "t" (TypeNode.mkTuple [.integer, .boolean])
  return keeps (mkIndexedNode .TUPLE_SELECT #[1] #[t]) .Bool &&
    keeps (mkIndexedNode .TUPLE_SELECT #[-1] #[t]) .None &&
    keeps (mkIndexedNode .TUPLE_SELECT #[2] #[t]) .None

#guard keeps (.const (.emptySeq tree)) (.Seq tree.sortTyping.type)
#guard keeps (.const (.emptySet tree)) (.Set tree.sortTyping.type)
#guard keeps (.const (.emptySeq (.bitVector (-1)))) .None
#guard keeps (.const (.emptySet (.typeRef "@Tuple"))) .None

private def hintAgrees (t : Node) : Bool :=
  t.typeHint.isSome && t.checkedType == t.typeHint && t.typeHint == TypeNode.ofSmt (__smtx_typeof t.toSmt)

#guard Id.run do
  let unit := mkNode .TUPLE_UNIT #[]
  let pair := mkNode .TUPLE #[index, mkNode .TUPLE #[mkTrue, unit]]
  let re := mkNode .STRING_TO_REGEXP #[.const (.ofString "ab")]
  let all := mkNode .REGEXP_ALL #[]
  return [unit, pair, mkIndexedNode .TUPLE_SELECT #[1] #[pair],
    mkIndexedNode .TUPLE_UPDATE #[0] #[pair, index], re, all,
    mkNode .REGEXP_INTER #[re, all], mkIndexedNode .REGEXP_REPEAT #[2] #[re],
    mkIndexedNode .REGEXP_LOOP #[1, 3] #[re], mkNode .POW2 #[index],
    mkNode .INTS_LOG2 #[index], mkNode .INTS_ISPOW2 #[index]].all hintAgrees

-- These two skolems have dedicated syntax, even at the expected arity.
#guard !SkolemId.QUANTIFIERS_SKOLEMIZE.spineAccepts 2
#guard !SkolemId.RE_UNFOLD_POS_COMPONENT.spineAccepts 3
#guard SkolemId.PURIFY.spineAccepts 1 && !SkolemId.PURIFY.spineAccepts 2

open QuantFreeVars

#guard binderKey (.boundVar "" .boolean) != binderKey mkFalse
#guard binderKey (.boundVar "x" tree) != binderKey (.boundVar "x" .integer)
#guard binderKey (.boundVar "x" tree) == binderKey (.boundVar "x" tree)

end TelosTests.KeptTypes
