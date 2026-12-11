import Telos.Solver.Theory.ModelEval

/-! String indices use valid code points, so structural equality agrees with
their model interpretation. Array updates and extensional equality cover them. -/

open Telos Telos.Solver

namespace TelosTests.StringArrayModels

private def base : MVal := .aconst (.Seq .Char) (.int 0)
private def a : MVal := .astore base (.str [65]) (.int 7)

#guard base.ty == .Map (.Seq .Char) .Int
#guard a.ty == .Map (.Seq .Char) .Int
#guard Model.combine .SELECT #[] [a, .str [65]] == some (.int 7)
#guard Model.combine .SELECT #[] [a, .str []] == some (.int 0)
#guard Model.combine .SELECT #[] [.astore a (.str [65]) (.int 9), .str [65]] == some (.int 9)
#guard a.veq (.astore (.astore base (.str [66]) (.int 0)) (.str [65]) (.int 7))
#guard !a.veq (.astore base (.str [66]) (.int 7))
#guard (MVal.str [196607]).isAtom
#guard !(MVal.str [196608]).isAtom
#guard (MVal.astore base (.str [196608]) (.int 7)).ty == badArrTy
#guard (Model.combine .SELECT #[] [a, .str [196608]]).isNone

end TelosTests.StringArrayModels
