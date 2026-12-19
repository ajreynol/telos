import Telos.Core.Theory.Strings.ReAtom
import Telos.Core.Theory.Strings.Multiset

/-! Regex membership by derivatives on constant expressions. -/

open Smtm

namespace Telos.ReComposite

open Node

inductive Binary where
  | concat | union | inter
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

inductive Regex where
  | empty | all | allchar
  | word (cs : List Nat)
  | range (lo hi : Nat)
  | star (a : Regex)
  | complement (a : Regex)
  | binary (op : Binary) (a b : Regex)
  deriving DecidableEq

instance : BEq Regex := ⟨fun a b => decide (a = b)⟩

instance : LawfulBEq Regex where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def Binary.nil : Binary → Regex
  | .concat => .word []
  | .union => .empty
  | .inter => .all

def chain (op : Binary) (xs : List Regex) : Regex := xs.foldr (.binary op) op.nil

def components? (op : Binary) : Regex → Option (List Regex)
  | .binary k a b => if k == op then (components? op b).map (a :: ·) else none
  | r => if r == op.nil then some [] else none

def hasHead (op : Binary) : Regex → Bool
  | .binary k _ _ => k == op
  | _ => false

def append? (op : Binary) (a b : Regex) : Option Regex := do
  let xs ← components? op a
  let _ ← components? op b
  return xs.foldr (.binary op) b

def minus : List Regex → List Regex → List Regex
  | [], _ => []
  | a :: as, bs =>
    if bs.contains a then minus as (bs.erase a) else a :: minus as bs

def insert? (op : Binary) (elem list : Regex) : Option Regex := do
  let xs ← components? op list
  return if xs.contains elem then list else .binary op elem list

def mergeAC? (op : Binary) (a b : Regex) : Option Regex :=
  if a == .empty then
    some (if op == .union then b else .empty)
  else if a == b then some a
  else if hasHead op a then
    if hasHead op b then do
      let xs ← components? op a
      let ys ← components? op b
      return (minus xs ys).foldr (.binary op) b
    else insert? op b a
  else if hasHead op b then insert? op a b
  else some (chain op [a, b])

def mergeConcat? (a b : Regex) : Option Regex :=
  if hasHead .concat b then
    if hasHead .concat a then append? .concat a b
    else if a == .empty then some .empty else some (.binary .concat a b)
  else
    if a == .empty then some .empty
    else if a == .word [] then some b
    else if b == .word [] then some a
    else some (chain .concat [a, b])

def nullable : Regex → Bool
  | .empty | .allchar | .range .. => false
  | .all | .star _ => true
  | .word w => w.isEmpty
  | .complement a => !nullable a
  | .binary .union a b => nullable a || nullable b
  | .binary _ a b => nullable a && nullable b

def derive? (c : Nat) : Regex → Option Regex
  | .empty | .word [] => some .empty
  | .all => some .all
  | .allchar => some (.word [])
  | .word (x :: xs) => some (if c == x then .word xs else .empty)
  | .range lo hi => some (if ReAtom.inside lo c hi then .word [] else .empty)
  | .star a => do mergeConcat? (← derive? c a) (.star a)
  | .complement a => (derive? c a).map .complement
  | .binary .concat a b => do
    let left ← mergeConcat? (← derive? c a) b
    if nullable a then mergeAC? .union (← derive? c b) left else some left
  | .binary k a b => do mergeAC? k (← derive? c a) (← derive? c b)

def accepts? : List Nat → Regex → Option Bool
  | [], r => some (nullable r)
  | _ :: _, .empty => some false
  | c :: cs, r => do accepts? cs (← derive? c r)

def Binary.ofKind? : Kind → Option Binary
  | .REGEXP_CONCAT => some .concat
  | .REGEXP_UNION => some .union
  | .REGEXP_INTER => some .inter
  | _ => none

def decode? (n : Node) : Option Regex :=
  match n with
  | .app (.kind .REGEXP_NONE) ⟨[]⟩ => some .empty
  | .app (.kind .REGEXP_ALL) ⟨[]⟩ => some .all
  | .app (.kind .REGEXP_ALLCHAR) ⟨[]⟩ => some .allchar
  | .app (.kind .STRING_TO_REGEXP) ⟨[.const (.string w)]⟩ => some (.word w)
  | .app (.kind .REGEXP_RANGE) ⟨[.const (.string [lo]), .const (.string [hi])]⟩ => some (.range lo hi)
  | .app (.kind .REGEXP_STAR) ⟨[a]⟩ => (decode? a).map .star
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[a]⟩ => (decode? a).map .complement
  | .app (.kind k) cs => do
    let op ← Binary.ofKind? k
    if 2 ≤ cs.size then
      return chain op (← cs.attach.toList.mapM fun c => decode? c.1)
    else none
  | _ => none
termination_by sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

/-- Neither the literal-string test nor character extraction can succeed
on a symbolic string or an unflattened concatenation. -/
def symbolicWord (s : Node) : Bool :=
  match s with
  | .app (.kind .STRING_CONCAT) cs => 2 ≤ cs.size
  | _ => StrMultiset.opaqueNode false s && StrMultiset.isString s

/-- CPC needs both operands of union and intersection for either test.
Nullability also needs every concatenand, but ignores the body of a star. -/
def blockedTest (deriv : Bool) : Node → Bool
  | .var .. | .boundVar .. => true
  | .app (.kind .STRING_TO_REGEXP) ⟨[s]⟩ => symbolicWord s
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[r]⟩ => blockedTest deriv r
  | .app (.kind .REGEXP_STAR) ⟨[r]⟩ => deriv && blockedTest deriv r
  | .app (.kind k) cs =>
    2 ≤ cs.size && (k == .REGEXP_UNION || k == .REGEXP_INTER || (!deriv && k == .REGEXP_CONCAT)) &&
      cs.attach.toList.any (fun c => blockedTest deriv c.1)
  | _ => false
termination_by n => sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

/-- Only a nonempty word needs a first derivative. -/
def blocked : Node → Bool
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string (c :: cs)), r]⟩ =>
    ((c :: cs).length : Int) < 4294967296 && blockedTest true r
  | _ => false

def input? : Node → Option (List Nat × Regex)
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string w), r]⟩ => (decode? r).map (w, ·)
  | _ => none

def check (input : List Nat × Regex) (n m : Node) : Bool :=
  (input.1.length : Int) < 4294967296 && (eqNode n m).smtTypeF == .Bool &&
    (accepts? input.1 input.2).map mkBool == some m

def Ok (n m : Node) : Prop := ∃ input, input? n = some input ∧ check input n m = true

end Telos.ReComposite
