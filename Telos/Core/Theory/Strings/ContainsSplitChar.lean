import Telos.Core.Theory.Strings.LenConcat
import Telos.Core.Theory.Strings.Overlap

/-! Split containment across a concatenation when the needle has length one. -/

namespace Telos

structure ContainsSplitChar where
  first : Node
  second : Node
  rest : List Node
  needle : Node

namespace ContainsSplitChar

def lhs (c : ContainsSplitChar) : Node :=
  StrOverlap.contains (.app (.kind .STRING_CONCAT) ⟨c.first :: c.second :: c.rest⟩) c.needle

def rhs (c : ContainsSplitChar) : Node :=
  Node.orNode (StrOverlap.contains c.first c.needle)
    (StrOverlap.contains (LenConcat.concatOf c.second c.rest) c.needle)

def premise (c : ContainsSplitChar) : Node := LenConcat.lenNode c.needle

def one : Node := .const (.integer 1)

def check (c : ContainsSplitChar) : Bool :=
  LenConcat.check c.needle c.first (c.second :: c.rest)

end ContainsSplitChar
end Telos
