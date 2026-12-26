import Telos.Core.Theory.Bv.ExtractConcat

/-!
# Conjunctions and disjunctions of bits

cvc5's `AndSimplify` and `OrSimplify`: the constants of a `bvand` or `bvor`
combined, repeated terms removed, and the zero of the operator where there is a
term and its negation. CPC takes a step for each (`aci_norm`, `evaluate`,
`absorb`, `bv-and-simplify-*`, `bv-or-simplify-*`), over the whole term.

A term is here a constant and a set of literals, terms and negated terms. The
side condition compares those of the two sides, which looks only at their
children; its soundness is in `verification/TelosProofs/Core/Theory/Bv/BitNorm.lean`.
-/

namespace Telos

/-- The bitwise operators. -/
inductive BitOp where
  | and | or | xor
  deriving DecidableEq, Repr

namespace BitOp

def kind : BitOp → Kind
  | .and => .BITVECTOR_AND
  | .or => .BITVECTOR_OR
  | .xor => .BITVECTOR_XOR

def eval {w : Nat} : BitOp → BitVec w → BitVec w → BitVec w
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)

/-- The neutral element. -/
def unit (w : Nat) : BitOp → BitVec w
  | .and => .allOnes w
  | _ => 0#w

end BitOp

namespace BitNorm

open ExtractConcat (width?)

/-- A constant and literals, `(x, true)` for `(bvnot x)`. -/
abbrev Lits (w : Nat) := BitVec w × List (Node × Bool)

/-- A child as a literal. -/
def lit (c : Node) : Node × Bool :=
  match c with
  | .app (.kind .BITVECTOR_NOT) cs => match cs[0]? with
    | some x => if c = .app (.kind .BITVECTOR_NOT) #[x] then (x, true) else (c, false)
    | none => (c, false)
  | c => (c, false)

def collect (op : BitOp) (w : Nat) : List Node → Option (Lits w)
  | [] => some (op.unit w, [])
  | c :: cs =>
    match collect op w cs with
    | some (k, ls) =>
      if width? c = some w then
        match c with
        | .const (.bitVector _ v) => some (op.eval (BitVec.ofInt w v) k, ls)
        | c => if width? (lit c).1 = some w then some (k, lit c :: ls) else none
      else none
    | none => none

/-- The children of an application of `op`, or another term. -/
def operands (op : BitOp) (n : Node) : List Node :=
  match n with
  | .app (.kind k) cs => if k = op.kind ∧ 2 ≤ cs.size then cs.toList else [n]
  | n => [n]

/-- Whether the literals are with their constant the zero of the operator,
the negation of its neutral element. -/
def isZero (op : BitOp) {w : Nat} (s : Lits w) : Bool :=
  s.1 = ~~~(op.unit w) || s.2.any fun (x, b) => s.2.contains (x, !b)

/-- `m` may also be a child of `n` that is left alone, as in
`(bvand #b1 (bvand a b))`: then it is one literal, also if it is an application
of `op`. -/
def check (op : BitOp) (n m : Node) : Bool :=
  op != .xor && match width? n with
  | none => false
  | some w => width? m = some w &&
    match collect op w (operands op n) with
    | some s => [operands op m, [m]].any fun cs => match collect op w cs with
      | some t =>
        (s.1 = t.1 && s.2.all t.2.contains && t.2.all s.2.contains) || (isZero op s && isZero op t)
      | none => false
    | none => false

def Ok (op : BitOp) (n m : Node) : Prop := check op n m = true

instance (op : BitOp) (n m : Node) : Decidable (Ok op n m) := by unfold Ok; infer_instance

end BitNorm

end Telos
