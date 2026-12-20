import Telos.Core.Theory.Strings.LenConcat

/-! The substring rewrite that skips a concatenation's first component. -/

namespace Telos

structure SubstrConcatTail where
  first : Node
  second : Node
  rest : List Node
  start : Node
  count : Node

namespace SubstrConcatTail

open Node

def premise (c : SubstrConcatTail) : Node :=
  mkNode .GEQ #[c.start, LenConcat.lenNode c.first]

def offset (c : SubstrConcatTail) : Node :=
  mkNode .SUB #[c.start, LenConcat.lenNode c.first]

def lhs (c : SubstrConcatTail) : Node :=
  mkNode .STRING_SUBSTR #[mkNode .STRING_CONCAT ⟨c.first :: c.second :: c.rest⟩, c.start, c.count]

def rhs (c : SubstrConcatTail) : Node :=
  mkNode .STRING_SUBSTR #[LenConcat.concatOf c.second c.rest, c.offset, c.count]

def check (c : SubstrConcatTail) : Bool :=
  LenConcat.check c.first c.second c.rest && c.start.checkedType == some .integer && c.count.checkedType == some .integer

end SubstrConcatTail
end Telos
