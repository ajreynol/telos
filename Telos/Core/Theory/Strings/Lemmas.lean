import Telos.Core.Theory.Strings.Ext

/-! The length split for strings and sequences and injectivity of character
codes, shared by the strings solver and its static certificates. -/

namespace Telos.StringsLemma

open Node

def lengthPos (s e : Node) : Node :=
  let l := StringsExt.len s
  let z := Node.const (.integer 0)
  orNode (andNode (eqNode l z) (eqNode s e)) (mkNode .GT #[l, z])

/-- The empty word must have the type of the term being split. For a
sequence its explicit element sort also supplies the type for CPC. -/
def emptyOk (s e : Node) : Bool :=
  match s.smtTypeF, e with
  | .Seq .Char, .const (.string []) => true
  | .Seq E, .const (.emptySeq T) => decide ((Node.const (.emptySeq T)).smtTypeF = .Seq E)
  | _, _ => false

def code (s : Node) : Node := mkNode .STRING_TO_CODE #[s]

def codeInj (s t : Node) : Node :=
  mkNode .OR #[eqNode (code s) (.const (.integer (-1))), notNode (eqNode (code s) (code t)), eqNode s t]

end Telos.StringsLemma
