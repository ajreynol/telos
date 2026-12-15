import Telos.Core.Theory.Strings.Overlap

/-! Containment of, or in, a concatenation using the fact for one component. -/

namespace Telos

structure ContainsConcat where
  before : List Node
  piece : Node
  after : List Node
  other : Node
  contra : Bool

namespace ContainsConcat

def parts (c : ContainsConcat) : List Node := c.before ++ c.piece :: c.after

def concat (c : ContainsConcat) : Node := Node.mkNode .STRING_CONCAT c.parts.toArray

def contains (c : ContainsConcat) (part : Node) : Node :=
  if c.contra then StrOverlap.contains c.other part else StrOverlap.contains part c.other

def premise (c : ContainsConcat) : Node := c.contains c.piece
def lhs (c : ContainsConcat) : Node := c.contains c.concat
def rhs (c : ContainsConcat) : Node := .const (.boolean !c.contra)

def check (c : ContainsConcat) : Bool :=
  match c.piece.smtTypeF with
  | .Seq E =>
    simpleTy (.Seq E) && decide (2 ≤ c.parts.length) &&
      (c.other :: c.before ++ c.after).all (fun n => n.smtTypeF == .Seq E)
  | _ => false

end ContainsConcat
end Telos
