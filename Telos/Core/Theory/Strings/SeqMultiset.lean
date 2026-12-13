import Telos.Core.Theory.Strings.Multiset

/-! Empty-sequence containment when the needle is a singleton sequence. -/

open Eo Smtm

namespace Telos.SeqMultiset

open Node

def handles : Node → Bool
  | .app (.kind .STRING_CONTAINS)
      ⟨[.const (.emptySeq _), .app (.kind .SEQ_UNIT) ⟨[_]⟩]⟩ => true
  | _ => false

def check (n m : Node) : Bool :=
  handles n && m == mkFalse && (eqNode n m).smtTypeF == .Bool

def Ok (n m : Node) : Prop := check n m = true

end Telos.SeqMultiset
