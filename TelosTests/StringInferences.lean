import TelosTests.ProofCheck
import Telos.Solver.Theory.Strings.InferProofCons
import Telos.Solver.Theory.Uf.EqProofCpc

/-! Check the string inference certificates on nodes and replay the CPC proof
of each closed implication, including the applications to the premises. -/

namespace TelosTests.StringInferences

open Telos Node Solver ProofStepBuffer Strings.InferProofCons StringsInference

private def x : Node := .var "x" .string
private def y : Node := .var "y" .string
private def i : Node := .var "i" .integer
private def j : Node := .var "j" .integer
private def word (w : List Nat) : Node := .const (.string w)

private def replay (f : Node) (p : EqProof) : Bool := Id.run do
  let .ok (_, st) := (emitEq #[] #[] p).run {} | return false
  return EqProof.check #[] p == some (f, mkTrue) &&
    decide (ProvesEq ((Telos.Proof.toCmds st.steps).foldr .cons .nil) f mkTrue)

private def step (ps : Array Node) (act : M (Node × Nat)) : Bool := Id.run do
  let proof : M (Node × EqProof) := do
    let _ ← assumePremises ps
    let (c, k) ← act
    closeImplies (premiseFormula ps) c k
  let .ok ((f, p), _) := ((proof.runC {}).run {}).1 | return false
  return replay f p

private def contains := mkNode .STRING_CONTAINS #[x, y]
#guard step #[contains] (eagerBranch contains 0)
#guard step #[notNode contains] (eagerBranch contains 0)
#guard !step #[notNode (eqNode x y)] (eagerBranch contains 0)

private def propagate (rev : Bool) (w v : List Nat) : Bool :=
  let t := mkNode .STRING_CONCAT (if rev then #[word v, x] else #[x, word v])
  step #[eqNode t (word w), ConcatEq.lenNonZero x] (concatCprop rev 0 1)

#guard propagate false [97, 98, 99] [98, 99]
#guard propagate true [97, 98, 99] [97, 98]
#guard propagate true [97, 98] [99]
#guard !propagate false [97] [98]
#guard step #[eqNode x y, longer x y] (concatLprop false 0 1)
#guard step #[eqNode x y, longer x y] (concatLprop true 0 1)
#guard !step #[eqNode x y, longer y x] (concatLprop false 0 1)
#guard step #[nonneg i, bound x i] (decomposeAt x i 0 1)
#guard !step #[nonneg i, bound x j] (decomposeAt x i 0 1)

private def a := ReSigma.allchar
private def b := ReSigma.star a
#guard step #[mem x a, mem x b] (combineMemberships true 0 1)
#guard !step #[mem x a, mem y b] (combineMemberships true 0 1)
#guard step #[mem x a, mem y b] (combineMemberships false 0 1)

private def inference (id : String) (h c : Node) : Bool :=
  ((prove id #[h] c).run {}).1.any fun (f, p) => f == mkNode .IMPLIES #[h, c] && replay f p

#guard inference "STRINGS_UNIT_INJ" (unitEq i j) (eqNode i j)
#guard !inference "STRINGS_UNIT_INJ" (unitEq i j) (eqNode j i)
#guard inference "STRINGS_F_NCTN" (eqNode (mkNode .STRING_CONCAT #[x, word [99], y]) (word [97, 98])) mkFalse
#guard (EqProof.check #[] (.hole mkTrue)).isNone
#guard ((emitEq #[] #[] (.hole mkTrue)).run {}).toOption.isNone

end TelosTests.StringInferences
