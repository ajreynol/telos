import Telos.Core.Theory.Strings.LenConcat

/-! Skip a prefix of a string or sequence when the search starts in the
suffix and the needle occurs at or after the adjusted starting position. -/

namespace Telos

structure IndexofStrip where
  first : Node
  second : Node
  needle : Node
  start : Node
  offset : Node

namespace IndexofStrip

open Node LenConcat

def difference (c : IndexofStrip) : Node :=
  mkNode .SUB #[c.start, lenNode c.first]

def nonneg (c : IndexofStrip) : Node :=
  mkNode .GEQ #[c.offset, .const (.integer 0)]

def bound (c : IndexofStrip) : Node :=
  mkNode .GEQ #[lenNode c.second, c.offset]

def contains (c : IndexofStrip) : Node :=
  mkNode .STRING_CONTAINS #[mkNode .STRING_SUBSTR #[c.second, c.offset, lenNode c.second], c.needle]

def lhs (c : IndexofStrip) : Node :=
  mkNode .STRING_INDEXOF #[mkNode .STRING_CONCAT #[c.first, c.second], c.needle, c.start]

def rhs (c : IndexofStrip) : Node :=
  mkNode .ADD #[lenNode c.first, mkNode .STRING_INDEXOF #[c.second, c.needle, c.offset]]

def check (c : IndexofStrip) : Bool :=
  LenConcat.check c.first c.second [] && c.needle.smtTypeF == c.first.smtTypeF &&
    c.start.smtTypeF == .Int && c.offset.smtTypeF == .Int &&
    c.nonneg.smtTypeF == .Bool && c.bound.smtTypeF == .Bool && c.contains.smtTypeF == .Bool &&
    (eqNode c.lhs c.rhs).smtTypeF == .Bool

end IndexofStrip
end Telos
