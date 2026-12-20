import Telos.Core.Theory.Bv.BvAddSolve

/-! Isolating a negated or scaled term of a bit-vector equality. -/

open Eo

namespace Telos.BvScaleSolve

open Node

inductive Scale where
  | neg
  | mul (factor inverse : Int) (constantFirst : Bool)

def Scale.factor : Scale → Int
  | .neg => -1
  | .mul c .. => c

def Scale.inverse : Scale → Scale
  | .neg => .neg
  | .mul c d _ => .mul d c true

def Scale.lhsTerm (s : Scale) (w : Nat) (t : Node) : Node :=
  match s with
  | .neg => mkNode .BITVECTOR_NEG #[t]
  | .mul c _ first =>
    let k := Node.const (.bitVector w c)
    mkNode .BITVECTOR_MULT (if first then #[k, t] else #[t, k])

def Ok (s : Scale) (w : Nat) (t r n m : Node) : Prop :=
  n = eqNode (s.lhsTerm w t) r ∧ m = eqNode t (s.inverse.lhsTerm w r) ∧
    0 < w ∧ w < 4294967296 ∧ s.factor % 2 = 1 ∧
    (s.factor * s.inverse.factor) % (2 ^ w : Nat) = 1 ∧
    t.checkedWidth = some w ∧ r.checkedWidth = some w ∧
    n.checkedBool = true ∧ m.checkedBool = true

instance (s : Scale) (w : Nat) (t r n m : Node) : Decidable (Ok s w t r n m) := by
  unfold Ok
  infer_instance

def cmds (s : Scale) (w : Nat) (t r : Node) : CCmdList :=
  BvAddSolve.polyEqCmds w s.factor (s.lhsTerm w t) r t (s.inverse.lhsTerm w r)

/-- The coefficient of `a` in the final extended Euclidean remainder.
The two coefficients track `a` in the initial operands `m` and `a`. -/
private def euclidCoeff (m a : Nat) (u v : Int) : Int :=
  if _h : a = 0 then u
  else euclidCoeff a (m % a) v (u - (m / a : Nat) * v)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- Compute a canonical modular inverse candidate. `Ok` verifies the
multiplication identity before it can be used in a rewrite. -/
def inverseCandidate (w : Nat) (c : Int) : Int :=
  let modulus : Nat := 2 ^ w
  (euclidCoeff modulus (c % modulus).toNat 0 1) % modulus

end Telos.BvScaleSolve
