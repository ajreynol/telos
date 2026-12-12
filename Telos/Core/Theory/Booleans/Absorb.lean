import Telos.Core.Theory.Booleans.AciNorm

/-!
# `absorb`

CPC's `absorb` accepts `(= n z)` when `z` is the zero of the operator of `n`
(`__get_zero`: `false` for `and`, `true` for `or`, `re.all` for `re.union`,
`re.none` for `re.inter` and `re.++`, ones for `bvor`, zeros for `bvand`) and
occurs among the operands of `n`, flattened (`__is_absorb`).

Telos decides it on its own nodes, without translating them (`check`): `n` is
an application of such an operator `k` with two children or more, `z` is the
zero of `k` for the type of `n`, and `z` is one of the operands of `n` for `k`
(`occurs`, which is `z ∈ Aci.leaves k isNil n`, searched without building the
list). The step is `StaticProc.absorb` (`Telos/Core/Step/Static.lean`), in
either direction, and `verification/TelosProofs/Core/Theory/Booleans/Absorb.lean`
proves that Logos accepts the command.
-/

open Eo
open Smtm

namespace Telos.Absorb

/-- The zero of the operator `k` for operands of type `T`. `none` where Logos's
`absorb` does not apply; on bit-vectors of `2^32` bits or more, where the nil of
`bvand` and `bvor` (needed to translate the application) is stuck; and on
bit-vectors of width 0, where the zero is the nil. -/
def zero? (k : Kind) (T : SmtType) : Option Node :=
  match k, T with
  | .AND, .Bool => some (.const (.boolean false))
  | .OR, .Bool => some (.const (.boolean true))
  | .REGEXP_UNION, .RegLan => some (.app (.kind .REGEXP_ALL) #[])
  | .REGEXP_INTER, .RegLan | .REGEXP_CONCAT, .RegLan => some (.app (.kind .REGEXP_NONE) #[])
  | .BITVECTOR_OR, .BitVec w => if 0 < w ∧ w < 4294967296 then some (.const (.bitVector w (2 ^ w - 1))) else none
  | .BITVECTOR_AND, .BitVec w => if 0 < w ∧ w < 4294967296 then some (.const (.bitVector w 0)) else none
  | _, _ => none

/-- Whether `z` is one of the operands of `n` for the operator `k`, as
`Aci.leaves` lists them (a nil is never a zero). -/
def occurs (k : Kind) (z : Node) : Node → Bool
  | .app (.kind k') cs =>
    if k' = k ∧ 2 ≤ cs.size then cs.attach.any fun ⟨c, _⟩ => occurs k z c
    else .app (.kind k') cs == z
  | n => n == z
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- `n` is an application of an operator with the zero `z`, which is one of
its operands, and `(= n z)` is well typed. -/
def check (n z : Node) : Bool :=
  match n with
  | .app (.kind k) cs =>
    let T := n.smtTypeF
    match Aci.mode? k, Aci.nil? k T, zero? k T with
    | some _, some _, some z' =>
      2 ≤ cs.size && z == z' && occurs k z n && (Node.eqNode n z).smtTypeF = .Bool
    | _, _, _ => false
  | _ => false

/-- The side condition of a step from `n` to `m`: `m` is the zero absorbing
`n`, or the other way around. -/
def Ok (n m : Node) : Prop := (check n m || check m n) = true

instance (n m : Node) : Decidable (Ok n m) := inferInstanceAs (Decidable (_ = _))

theorem Ok.of_check {n m : Node} (h : check n m = true) : Ok n m := by simp [Ok, h]

theorem Ok.of_check_symm {n m : Node} (h : check m n = true) : Ok n m := by simp [Ok, h]

end Telos.Absorb
