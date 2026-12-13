import Telos.Core.Theory.Strings.ReComposite

/-! Find the first regex match on a string literal using native derivatives. -/

open Smtm

namespace Telos.ReSearch

open Node ReComposite

def prefixLength? (w : List Nat) (r : Regex) (length : Nat) : Option Nat :=
  if nullable r then some length
  else match w with
    | [] => none
    | c :: cs => do prefixLength? cs (← derive? c r) (length + 1)

def prefixPattern (r : Regex) : Regex := chain .concat [r, .all]

/-- Search successive suffixes for a prefix match, then find the shortest
match at that position. The result contains the start and end positions. -/
def firstMatch? (w : List Nat) (r search : Regex) (start : Nat) : Option (Option (Nat × Nat)) := do
  if (← accepts? w search) then
    return some (start, start + (← prefixLength? w r 0))
  else match w with
    | [] => return none
    | _ :: cs => firstMatch? cs r search (start + 1)

structure IndexInput where
  word : List Nat
  regex : Regex
  start : Int

def indexInput? : Node → Option IndexInput
  | .app (.kind .STRING_INDEXOF_RE) ⟨[.const (.string w), r, .const (.integer i)]⟩ =>
    if 0 ≤ i && i < (w.length : Int) then
      (decode? r).map fun regex => ⟨w, regex, i⟩
    else none
  | _ => none

def indexRhs? (input : IndexInput) : Option Node := do
  if (input.word.length : Int) < 4294967296 then
    let hit ← firstMatch? (input.word.drop input.start.toNat) input.regex (prefixPattern input.regex) 0
    return .const (.integer (match hit with
      | none => -1
      | some (start, _) => input.start + Int.ofNat start))
  else none

def IndexOk (n m : Node) : Prop :=
  ∃ input, indexInput? n = some input ∧ indexRhs? input = some m ∧ (eqNode n m).smtTypeF = .Bool

structure ReplaceInput where
  word : List Nat
  regex : Regex
  replacement : Node

def replaceInput? : Node → Option ReplaceInput
  | .app (.kind .STRING_REPLACE_RE) ⟨[.const (.string w), r, t]⟩ =>
    if w.isEmpty then none else (decode? r).map fun regex => ⟨w, regex, t⟩
  | _ => none

def replaceResult (w : List Nat) (t : Node) : Option (Nat × Nat) → Node
  | none => .const (.string w)
  | some (start, stop) =>
    mkNode .STRING_CONCAT #[.const (.string (w.take start)), t, .const (.string (w.drop stop))]

def replaceRhs? (input : ReplaceInput) : Option Node := do
  if (input.word.length : Int) < 4294967296 then
    let hit ← firstMatch? input.word input.regex (prefixPattern input.regex) 0
    return replaceResult input.word input.replacement hit
  else none

def ReplaceOk (n m : Node) : Prop :=
  ∃ input, replaceInput? n = some input ∧ replaceRhs? input = some m ∧ (eqNode n m).smtTypeF = .Bool

end Telos.ReSearch
