import Telos.Core.Native.LogosStrings
import Telos.Core.Node.SmtTypeFast

/-! Literal string evaluation on lists of code points. CPC expands some
operations into lists of characters or decimal positions. Its list repetition
operator requires the length of each such list to fit in 32 bits. -/

namespace Telos.StringEval

open Eo SmtEval

def leq : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => if a = b then leq s t else decide (native_str_to_code [a] < native_str_to_code [b])

/-- Read digits from right to left with their place values. -/
def readDigits : List Nat → Int → Int → Int
  | [], _, n => n
  | c :: cs, place, n =>
    let d := native_str_to_code [c] - 48
    if 0 ≤ d ∧ d < 10 then readDigits cs (place * 10) (d * place + n) else -1

def decimal (n : Nat) (acc : List Nat) : List Nat :=
  if n < 10 then (48 + n) :: acc else decimal (n / 10) ((48 + n % 10) :: acc)
termination_by n
decreasing_by omega

/-- Skip the rest of a match so replacements never overlap. -/
def replace (t u : List Nat) : List Nat → Int → List Nat
  | [], _ => []
  | a :: s, skip =>
    if skip = 0 then
      if t.isPrefixOf (a :: s) then u ++ replace t u s (t.length - 1 : Int)
      else a :: replace t u s 0
    else replace t u s (skip - 1)

/-- Only ASCII letters change case. -/
def convert (lower : Bool) (a : Nat) : Nat :=
  if lower then (if 65 ≤ a ∧ a ≤ 90 then a + 32 else a)
  else if 97 ≤ a ∧ a ≤ 122 then a - 32 else a

/-- Overwrite at most the remaining characters, keeping the original length. -/
def update (s : List Nat) (i : Int) (t : List Nat) : List Nat :=
  let l := native_str_len s
  if i < 0 ∨ l < i then s else
    let e := i + native_str_len t
    native_str_substr s 0 i ++ native_str_substr t 0 (l - i) ++ native_str_substr s e (l - e + 1)

def valueOf : Kind → List Node → Option Node
  | .STRING_PREFIX, [.const (.string s), .const (.string t)] =>
    some (.const (.boolean (decide (s = native_str_substr t 0 (native_str_len s)))))
  | .STRING_SUFFIX, [.const (.string s), .const (.string t)] =>
    some (.const (.boolean (decide (s = native_str_substr t (native_str_len t - native_str_len s)
      (native_str_len s)))))
  | .STRING_REV, [.const (.string s)] =>
    if s.length < 4294967296 then some (.const (.string s.reverse)) else none
  | .STRING_LEQ, [.const (.string s), .const (.string t)] =>
    if s.length < 4294967296 ∧ t.length < 4294967296 then some (.const (.boolean (leq s t))) else none
  | .STRING_STOI, [.const (.string s)] =>
    if s.length < 4294967296 then
      some (.const (.integer (if s.isEmpty then -1 else readDigits s.reverse 1 0)))
    else none
  | .STRING_ITOS, [.const (.integer i)] =>
    let w := if i < 0 then [] else decimal i.toNat []
    if w.length < 4294967296 then some (.const (.string w)) else none
  | .STRING_REPLACE_ALL, [.const (.string s), .const (.string t), .const (.string u)] =>
    if s.length < 4294967296 ∧ t.length < 4294967296 then
      some (.const (.string (if t.isEmpty then s else replace t u s 0)))
    else none
  | .STRING_TO_LOWER, [.const (.string s)] =>
    if s.length < 4294967296 ∧ native_string_valid s then
      some (.const (.string (s.map (convert true))))
    else none
  | .STRING_TO_UPPER, [.const (.string s)] =>
    if s.length < 4294967296 ∧ native_string_valid s then
      some (.const (.string (s.map (convert false))))
    else none
  | .STRING_FROM_CODE, [.const (.integer i)] => some (.const (.string (native_str_from_code i)))
  | .STRING_UPDATE, [.const (.string s), .const (.integer i), .const (.string t)] =>
    some (.const (.string (update s i t)))
  | _, _ => none

end Telos.StringEval
