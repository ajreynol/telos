import Telos.Core.Node.NodeEq

/-!
# Entailed non-negativity of string lengths

cvc5's `ArithEntail::checkSimple` (`arith-string-pred-entail`): `(>= t 0)` is
`true` when `t` is a sum or product of non-negative constants and string
lengths. `SemProc.entail` (`Telos/Core/Step/Semantic.lean`) takes the step for an
integer `t` (`ok`) without Logos's checker:
`verification/TelosProofs/Core/Theory/Strings/Entail.lean` proves that such a `t` has a
non-negative value in every model. The step is printed as CPC's
`arith_string_pred_entail` (`Telos/Core/Proof/Emit.lean`).
-/

namespace Telos.Entail

/-- `t` is a sum or product (of two or more terms) of non-negative integer
constants and string lengths. -/
def simple : Node → Bool
  | .const (.integer i) => decide (0 ≤ i)
  | .app (.kind .STRING_LENGTH) cs => cs.size == 1
  | .app (.kind .ADD) cs | .app (.kind .MULT) cs =>
    2 ≤ cs.size && cs.attach.all fun ⟨c, _⟩ => simple c
  | _ => false
termination_by n => sizeOf n
decreasing_by all_goals (have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega)

/-- The side condition of a step from `n` to `m`: `n` is `(>= t 0)` for a
`simple` `t`, and `m` is `true`. -/
def ok (n m : Node) : Bool :=
  match n with
  | .app (.kind .GEQ) ⟨[t, z]⟩ => z == .const (.integer 0) && simple t && m == .const (.boolean true)
  | _ => false

end Telos.Entail
