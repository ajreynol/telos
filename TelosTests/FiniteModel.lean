import Telos

open Telos Telos.Frontend Telos.Solver

private def singleton : Model :=
  { consts := ({} : Std.HashMap _ _).insert (keyName "c") (.USort 1, .uval 1 0) }

private def onlyC : Node :=
  let T : TypeNode := .sort 1
  let x : Node := .boundVar "x" T
  Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST #[x], Node.eqNode x (.var "c" T)]

#guard singleton.satisfiesFinite [onlyC]

#guard
  let withExtra := { singleton with usortElements := singleton.usortElements.insert 1 [1] }
  !withExtra.satisfiesFinite [onlyC]

#guard
  let invalid := { singleton with consts := singleton.consts.insert (keyName "c") (.USort 1, .uval 1 2) }
  !invalid.satisfiesFinite [onlyC]

private def twoElements := "
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-const b U)
(declare-fun p (U) Bool)
(assert (distinct a b))
(assert (p a))
(assert (forall ((x U)) (p x)))
"

-- The candidate with p false on the second element needs a new instance.
#guard
  match do
    let sc ← readScript (twoElements ++ "(check-sat)")
    solveScript sc { finiteModelFind := true } with
  | .ok (_, r) =>
    r.answer == .sat && r.events.any fun
      | .lemma _ .THEORY_QUANTIFIERS "QUANTIFIERS_INST_FMF_EXH" _ => true
      | _ => false
  | _ => false

#guard
  (do
    let sc ← readScript (twoElements ++ "(assert (not (p b)))\n(check-sat)")
    solve sc { finiteModelFind := true }).toOption == some .unsat
