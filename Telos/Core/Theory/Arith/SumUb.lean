import Telos.Core.Theory.Arith.ArithRed

/-! A two-premise instance of CPC's `arith_sum_ub`. -/

namespace Telos

open Node

/-- Add `a ≤ b` and `c ≤ d` (or `c < d`). The result is strict exactly
when the second premise is strict. -/
structure ArithSum where
  a : Node
  b : Node
  c : Node
  d : Node
  strict : Bool

namespace ArithSum

def kind (s : ArithSum) : Kind := if s.strict then .LT else .LEQ
def left (s : ArithSum) := mkNode .LEQ #[s.a, s.b]
def right (s : ArithSum) := mkNode s.kind #[s.c, s.d]
def result (s : ArithSum) :=
  mkNode s.kind #[mkNode .ADD #[s.a, s.c], mkNode .ADD #[s.b, s.d]]

def check (s : ArithSum) : Bool :=
  ArithRed.isArith s.a.smtTypeF && s.b.smtTypeF == s.a.smtTypeF &&
    s.left.smtTypeF == .Bool && s.right.smtTypeF == .Bool && s.result.smtTypeF == .Bool

end ArithSum

end Telos
