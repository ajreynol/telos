import Telos.Core.Theory.Strings.ReSearch

/-! Replace successive nonempty matches of a constant regex. -/

open Smtm

namespace Telos.ReReplaceAll

open Node ReComposite ReSearch

def nonempty (r : Regex) : Regex := chain .inter [r, .complement (.word [])]

/-- Accumulate unmatched characters in reverse order and skip the rest of a
match after emitting its replacement. -/
def pieces? (r : Regex) (t : Node) : List Nat → List Nat → Nat → Option (List Node)
  | [], acc, _ => some (if acc.isEmpty then [] else [.const (.string acc.reverse)])
  | c :: cs, acc, 0 => do
    if (← accepts? (c :: cs) (prefixPattern r)) then
      let some (skip + 1) := prefixLength? (c :: cs) r 0 | none
      return .const (.string acc.reverse) :: t :: (← pieces? r t cs [] skip)
    else pieces? r t cs (c :: acc) 0
  | _ :: cs, acc, skip + 1 => pieces? r t cs acc skip

def result : List Node → Node
  | [] => .const (.string [])
  | [p] => p
  | ps => mkNode .STRING_CONCAT ps.toArray

def input? : Node → Option ReplaceInput
  | .app (.kind .STRING_REPLACE_RE_ALL) ⟨[.const (.string w), r, t]⟩ =>
    if w.isEmpty then none else (decode? r).map fun regex => ⟨w, regex, t⟩
  | _ => none

def rhs? (input : ReplaceInput) : Option Node :=
  if (input.word.length : Int) < 4294967296 then
    (pieces? (nonempty input.regex) input.replacement input.word [] 0).map result
  else none

def Ok (n m : Node) : Prop :=
  ∃ input, input? n = some input ∧ rhs? input = some m ∧ (eqNode n m).smtTypeF = .Bool

end Telos.ReReplaceAll
