import Telos.Preprocess.Passes.StaticRewrite
import Telos.Core.Proof.Emit

/-! Regex equality elimination is a certified preprocessing step. Equalities
containing free bound variables must be rejected by the CPC closure check. -/

open Telos Telos.Node

namespace TelosTests.RegexEquality

private def a : Node := mkNode .STRING_TO_REGEXP #[.const (.string [65])]
private def b : Node := mkNode .STRING_TO_REGEXP #[.const (.string [66])]
private def equality : Node := eqNode a b
private def target : Node :=
  let v := mkBoundVar "@var.re_eq" .string
  forallNode #[v] (eqNode (mkNode .STRING_IN_REGEXP #[v, a]) (mkNode .STRING_IN_REGEXP #[v, b]))

#guard
  match Preprocess.ppStaticRewrite {} equality with
  | some r => r.1 == target && (Proof.proofOf r).isOk
  | none => false

-- A declared string remains free under the newly introduced binder.
#guard
  let s : Node := .var "@var.re_eq" .string
  let n := eqNode (mkNode .STRING_TO_REGEXP #[s]) b
  match Preprocess.reEqualityElim n with
  | some r => (Proof.proofOf r).isOk
  | none => false

-- An outer bound string, including the reserved name, cannot be captured.
#guard
  ["s", "@var.re_eq"].all fun name =>
    let s := mkBoundVar name .string
    (Preprocess.reEqualityElim (eqNode (mkNode .STRING_TO_REGEXP #[s]) b)).isNone

#guard (Preprocess.reEqualityElim (eqNode (.var "x" .string) (.var "y" .string))).isNone
#guard (Preprocess.reEqualityElim (mkNode .REGEXP_UNION #[a, b])).isNone

end TelosTests.RegexEquality
