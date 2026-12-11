import Telos.Solver.Theory.ModelEval

/-! Model evaluation of sequence patterns, including empty patterns, offsets,
non-overlapping replacements and semantic equality of nested elements. -/

open Telos Telos.Solver

namespace TelosTests.SequenceModels

private def seq (xs : List Int) : MVal := .mkSeq .Int (xs.map MVal.int)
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
  let a := MVal.sins (.int 1) (.sins (.int 2) (.sempty .Int))
  let b := MVal.sins (.int 2) (.sins (.int 1) (.sempty .Int))
  eval .STRING_CONTAINS [.mkSeq (.Set .Int) [a], .mkSeq (.Set .Int) [b]] == some (.bool true)

-- Strings still use the string evaluator, and malformed arguments are rejected.
#guard (eval .STRING_CONTAINS [.str [65], .str [65]]).isNone
#guard (eval .STRING_INDEXOF [seq [1], seq [1], .bool true]).isNone

end TelosTests.SequenceModels
