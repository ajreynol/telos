import Telos.Solver.Theory.ModelEval

/-! String indices use valid code points, so structural equality agrees with
their model interpretation. Array updates and extensional equality cover them. -/

open Telos Telos.Solver

namespace TelosTests.StringArrayModels

private def base : MVal := .aconst .string (.int 0)
private def a : MVal := .astore base (.str [65]) (.int 7)

#guard base.sort? == some (.array .string .integer)
#guard a.sort? == some (.array .string .integer)
#guard Model.combine .SELECT #[] [a, .str [65]] == some (.int 7)
#guard Model.combine .SELECT #[] [a, .str []] == some (.int 0)
#guard Model.combine .SELECT #[] [.astore a (.str [65]) (.int 9), .str [65]] == some (.int 9)
#guard a.veq (.astore (.astore base (.str [66]) (.int 0)) (.str [65]) (.int 7))
#guard !a.veq (.astore base (.str [66]) (.int 7))
#guard (MVal.str [196607]).isAtom
#guard !(MVal.str [196608]).isAtom
#guard (MVal.astore base (.str [196608]) (.int 7)).sort?.isNone
#guard (Model.combine .SELECT #[] [a, .str [196608]]).isNone

-- Finite index sorts require the canonical default. A malformed width
-- must never be interpreted as the zero-width sort.
#guard Model.matchesSort (.aconst (.bitVector 0) (.int 0)) (.array (.bitVector 0) .integer)
#guard (MVal.aconst (.bitVector (-1)) (.int 0)).sort?.isNone
#guard (MVal.aconst .boolean (.int 7)).sort?.isNone
#guard Model.matchesSort (.aconst .integer (.int 7)) (.array .integer .integer)

end TelosTests.StringArrayModels
