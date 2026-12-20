import Telos.Core.Theory.Strings.Multiset

/-! Empty-sequence containment when the needle is a singleton sequence. -/

namespace Telos.SeqMultiset

open Node

def handles : Node → Bool
  | .app (.kind .STRING_CONTAINS)
      ⟨[.const (.emptySeq _), .app (.kind .SEQ_UNIT) ⟨[_]⟩]⟩ => true
  | _ => false

def check (n m : Node) : Bool :=
  handles n && m == mkFalse && (eqNode n m).checkedBool

def Ok (n m : Node) : Prop := check n m = true

end Telos.SeqMultiset
