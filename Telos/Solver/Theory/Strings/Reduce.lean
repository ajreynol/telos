import Telos.Solver.Theory.Strings.TheoryStrings
import Telos.Core.Theory.Strings.Reduce

/-!
# The reductions of the extended string functions

The reductions of the extended functions and the eager reduction of
`str.contains` (`Telos/Core/Theory/Strings/Reduce.lean`, shared with the
certificates), the unfolding of a negative membership (cvc5's
`RegExpOpr::reduceRegExpNeg`) and the extensionality conclusion.
-/

namespace Telos.Solver.Strings

export Telos.StringsReduce (SkolemOps reduceExtf reduceContainsPos cpcSkolems reduceExtfCpc
  eagerContainsCpc indexVar lengthVar)

/-- `RegExpOpr::reduceRegExpNeg`, shared with the static certificate. -/
def reduceRegExpNeg (s r : Node) : Option (Node × Option Bool) := ReUnfold.neg? s r

/-- `utils::getExtensionalityConclusion`, with the skolem `k` (CPC's
`string_ext`). -/
def extensionalityConclusion (a b k : Node) : Node :=
  let at_ := fun (t : Node) => match t.typeHint with
    | some (.sequence _) => Node.mkNode .SEQ_NTH #[t, k]
    | _ => StringsReduce.Reduce.substr t k (intConst 1)
  Node.mkNode .OR #[Node.notNode (Node.eqNode (mkLen a) (mkLen b)),
    StringsReduce.Reduce.and #[Node.notNode (Node.eqNode (at_ a) (at_ b)), Node.mkNode .LEQ #[intConst 0, k],
      Node.mkNode .LT #[k, mkLen a]]]

end Telos.Solver.Strings
