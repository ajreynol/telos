import Telos.Core.Theory.Strings.ListRewrite

/-! Substrings of a concatenation, given a bound on the first component's length. -/

namespace Telos

inductive SubstrInclude.Rule where
  /-- The requested substring ends within the first component. -/
  | within (start : Node)
  /-- The substring starts at zero and includes the entire first component. -/
  | takePrefix

structure SubstrInclude where
  rule : SubstrInclude.Rule
  first : Node
  second : Node
  rest : List Node
  count : Node

namespace SubstrInclude

open Node LenConcat

def zero : Node := .const (.integer 0)

def start (c : SubstrInclude) : Node := match c.rule with
  | .within i => i
  | .takePrefix => zero

def premise (c : SubstrInclude) : Node := match c.rule with
  | .within i => mkNode .GEQ #[lenNode c.first, mkNode .ADD #[i, c.count]]
  | .takePrefix => mkNode .GEQ #[c.count, lenNode c.first]

def lhs (c : SubstrInclude) :=
  mkNode .STRING_SUBSTR #[mkNode .STRING_CONCAT ⟨c.first :: c.second :: c.rest⟩, c.start, c.count]

def rhs (c : SubstrInclude) : Node := match c.rule with
  | .within i => mkNode .STRING_SUBSTR #[c.first, i, c.count]
  | .takePrefix =>
    let remaining := mkNode .SUB #[c.count, lenNode c.first]
    let part := mkNode .STRING_SUBSTR #[concatOf c.second c.rest, zero, remaining]
    mkNode .STRING_CONCAT #[c.first, part]

def check (c : SubstrInclude) : Bool :=
  LenConcat.check c.first c.second c.rest && c.start.checkedType == some .integer && c.count.checkedType == some .integer

end SubstrInclude
end Telos
