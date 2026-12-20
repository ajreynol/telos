import Telos.Solver.Theory.ModelEval

/-! Model evaluation of sequence patterns, including empty patterns, offsets,
non-overlapping replacements and semantic equality of nested elements. -/

open Telos Telos.Solver

namespace TelosTests.SequenceModels

private def seq (xs : List Int) : MVal := .mkSeq ⟨.integer, rfl⟩ (xs.map MVal.int)
private def eval (k : Kind) (vs : List MVal) := Model.combineSeq k vs

#guard eval .STRING_CONTAINS [seq [1, 2, 3], seq [2, 3]] == some (.bool true)
#guard eval .STRING_CONTAINS [seq [1, 2, 3], seq [2, 4]] == some (.bool false)
#guard eval .STRING_CONTAINS [seq [], seq []] == some (.bool true)
#guard eval .STRING_INDEXOF [seq [1, 2, 1, 2], seq [1, 2], .int 1] == some (.int 2)
#guard eval .STRING_INDEXOF [seq [1, 2], seq [], .int 2] == some (.int 2)
#guard eval .STRING_INDEXOF [seq [1, 2], seq [], .int 3] == some (.int (-1))
#guard eval .STRING_INDEXOF [seq [1, 2], seq [1], .int (-1)] == some (.int (-1))
#guard eval .STRING_REPLACE [seq [1, 1, 1], seq [1, 1], seq [9]] == some (seq [9, 1])
#guard eval .STRING_REPLACE [seq [1, 2], seq [], seq [9]] == some (seq [9, 1, 2])
#guard eval .STRING_REPLACE [seq [1, 2], seq [3], seq [9]] == some (seq [1, 2])
#guard eval .STRING_REPLACE_ALL [seq [1, 1, 1, 1, 1], seq [1, 1], seq [9]] == some (seq [9, 9, 1])
#guard eval .STRING_REPLACE_ALL [seq [1, 2], seq [], seq [9]] == some (seq [1, 2])
#guard eval .STRING_REPLACE_ALL [seq [1, 2, 1], seq [1], seq []] == some (seq [2])

-- Set values with different insertion orders represent the same sequence element.
#guard
  let a := MVal.sins (.int 1) (.sins (.int 2) (.sempty ⟨.integer, rfl⟩))
  let b := MVal.sins (.int 2) (.sins (.int 1) (.sempty ⟨.integer, rfl⟩))
  eval .STRING_CONTAINS [.mkSeq ⟨.set .integer, rfl⟩ [a], .mkSeq ⟨.set .integer, rfl⟩ [b]] == some (.bool true)

-- Strings still use the string evaluator, and malformed arguments are rejected.
#guard (eval .STRING_CONTAINS [.str [65], .str [65]]).isNone
#guard (eval .STRING_INDEXOF [seq [1], seq [1], .bool true]).isNone

#guard
  let values := MVal.sempty ⟨.sequence .integer, rfl⟩
  let x := seq [1, 2]
  Model.combine .SET_INSERT #[] [x, values] == some (.sins x values) &&
    (Model.combine .SET_INSERT #[] [.str [65], values]).isNone &&
    (Model.combine .SET_INSERT #[] [x, .sins (.int 3) values]).isNone

-- An untyped tail has a distinct interpretation from every checked empty
-- sequence, even if the prefix elements coincide.
#guard
  let bad := MVal.qcons (.int 1) (.int 0)
  bad.sort?.isNone && !bad.veq (seq [1]) && bad.veq (.qcons (.int 1) (.bool false)) &&
    !(seq []).veq (.str []) && (MVal.qcons (.bool true) (seq [])).sort?.isNone

#guard
  let bad := MVal.sins (.bool true) (.sempty ⟨.integer, rfl⟩)
  let other := MVal.sins (.int 1) (.sempty ⟨.boolean, rfl⟩)
  bad.notValue && bad.veq other && !(bad.veq (.sempty ⟨.integer, rfl⟩)) &&
    (Model.singleton bad).isNone && (eval .SEQ_UNIT [bad]).isNone

#guard
  let f := MVal.fn 0 ⟨.integer, rfl⟩ ⟨.boolean, rfl⟩
  let r := MVal.re .empty
  [f, r].all fun x =>
    x.sort?.isSome && (Model.singleton x).isNone && (eval .SEQ_UNIT [x]).isNone

#guard
  let arr := MVal.aconst .integer (.int 0)
  let values := MVal.mkSeq ⟨.array .integer .integer, rfl⟩ [arr, .astore arr (.int 1) (.int 2)]
  values.sort? == some (.sequence (.array .integer .integer)) &&
    ((Model.singleton values).bind MVal.sort?) == some (.set (.sequence (.array .integer .integer)))

end TelosTests.SequenceModels
