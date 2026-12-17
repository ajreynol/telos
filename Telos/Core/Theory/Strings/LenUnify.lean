import Telos.Core.Theory.Booleans.AciNorm
import Telos.Core.Theory.Strings.LenConcat

/-! Removing empty components from an equality with a concatenation. -/

namespace Telos

/-- An entry `(p, some s)` marks a component to remove. The two certified
premises say `s ≥ len(x)` and `s ≥ len(y) ↔ ¬(len(p) > 0)`, where `y` is
the concatenation. Thus `x = y` forces `p` to be empty. The rewriter uses
the sum of the lengths of the other components for `s`. -/
structure LenUnify where
  x : Node
  parts : List (Node × Option Node)
  kept : Node
  flipped : Bool

namespace LenUnify

open Node LenConcat

def empty : Node := .const (.string [])

def replace (p : Node × Option Node) : Node := if p.2.isSome then empty else p.1

def y (c : LenUnify) : Node := mkNode .STRING_CONCAT (c.parts.map Prod.fst).toArray

def masked (c : LenUnify) : Node := mkNode .STRING_CONCAT (c.parts.map replace).toArray

def marked (p : Node × Option Node) : Option (Node × Node) := p.2.map (p.1, ·)

def zeros (c : LenUnify) : Array (Node × Node) := (c.parts.filterMap marked).toArray

def equation (c : LenUnify) (t : Node) : Node :=
  if c.flipped then eqNode t c.x else eqNode c.x t

def lhs (c : LenUnify) : Node := c.equation c.y

def rhs (c : LenUnify) : Node :=
  mkNode .AND ((c.equation c.kept) :: c.zeros.toList.map fun z => eqNode z.1 empty).toArray

def bound (s t : Node) : Node := mkNode .GEQ #[s, lenNode t]

def positive (p : Node) : Node := mkNode .GT #[lenNode p, .const (.integer 0)]

def check (c : LenUnify) : Bool :=
  AciConcat.isConcat (c.parts.map Prod.fst).toArray &&
    AciConcat.isConcat (c.parts.map replace).toArray &&
    c.y.smtTypeF == .Seq .Char && c.masked.smtTypeF == .Seq .Char &&
    c.lhs.smtTypeF == .Bool && c.rhs.smtTypeF == .Bool && !c.zeros.isEmpty &&
    c.zeros.all fun z => (bound z.2 c.x).smtTypeF == .Bool && (bound z.2 c.y).smtTypeF == .Bool

end LenUnify
end Telos
