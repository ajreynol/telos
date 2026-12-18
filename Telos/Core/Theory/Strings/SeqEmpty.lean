import Telos.Core.Template.Rules
import Telos.Core.Theory.Strings.StrConcat

/-! Rules whose result contains the empty sequence of the first argument's type.
The corresponding string templates specialize that type to `(Seq Char)`. -/

namespace Telos

inductive SeqEmpty.Op where
  | range (i n : Node)
  | start (i n : Node)
  | negative (i n : Node)
  | nested (i n j m : Node)
  | short (i : Node)
  | containsChar (t : Node)
  | lenZero
  | indexSelf (i : Node)

structure SeqEmpty where
  s : Node
  empty : Node
  op : SeqEmpty.Op

namespace SeqEmpty

open Node StrConcat LenConcat

def template (c : SeqEmpty) : TRule := match c.op with
  | .range .. => .strSubstrEmptyRange
  | .start .. => .strSubstrEmptyStart
  | .negative .. => .strSubstrEmptyStartNeg
  | .nested .. => .strSubstrSubstrStartGeqLen
  | .short .. => .strSubstrCharStartEqLen
  | .containsChar .. => .strContainsChar
  | .lenZero => .strLenEqZeroBase
  | .indexSelf .. => .strIndexofSelf

def args (c : SeqEmpty) : List Node := c.s :: match c.op with
  | .range i n | .start i n | .negative i n => [i, n]
  | .nested i n j m => [i, n, j, m]
  | .short i | .containsChar i | .indexSelf i => [i]
  | .lenZero => []

def lhs (c : SeqEmpty) : Node := match c.op with
  | .range i n | .start i n | .negative i n => substr c.s i n
  | .nested i n j m => substr (substr c.s i n) j m
  | .short i => substr c.s i i
  | .containsChar t => contains c.s t
  | .lenZero => eqNode (lenNode c.s) zero
  | .indexSelf i => indexOf c.s c.s i

def rhs (c : SeqEmpty) : Node := match c.op with
  | .containsChar t => orNode (eqNode c.empty t) (eqNode c.s t)
  | .lenZero => eqNode c.s c.empty
  | .indexSelf i => indexOf c.empty c.empty i
  | _ => c.empty

def premise (c : SeqEmpty) : Option (Node × Node) := match c.op with
  | .range _ n => some (mkNode .GEQ #[zero, n], mkTrue)
  | .start i _ => some (mkNode .GEQ #[i, lenNode c.s], mkTrue)
  | .negative i _ => some (mkNode .LT #[i, zero], mkTrue)
  | .nested _ n j _ => some (mkNode .GEQ #[j, n], mkTrue)
  | .short _ => some (mkNode .GEQ #[one, lenNode c.s], mkTrue)
  | .containsChar _ => some (lenNode c.s, one)
  | .lenZero | .indexSelf _ => none

def Ok (c : SeqEmpty) : Prop :=
  ConcatEq.nilOf c.s.smtTypeF = some c.empty ∧ c.empty.smtTypeF = c.s.smtTypeF ∧
    (eqNode c.lhs c.rhs).smtTypeF = .Bool ∧ (∀ a ∈ c.args, a.WellTyped) ∧
    ∀ p ∈ c.premise, p.1.WellTyped

instance (c : SeqEmpty) : Decidable c.Ok := by unfold Ok; infer_instance

end SeqEmpty
end Telos
