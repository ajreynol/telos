import Cpc.Logos
import Telos.Core.Node.ToEo
import Telos.Core.Node.CheckedType

/-! Constant overlap checks for string rewrites. -/

open Eo

namespace Telos.StrOverlap

open Node

/-- Two words agree until one ends. -/
def compatible : List Nat → List Nat → Bool
  | a :: as, b :: bs => a == b && compatible as bs
  | _, _ => true

/-- How many leading characters to discard before the rest can overlap `y`. -/
def offset : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, y => if compatible (x :: xs) y then 0 else offset xs y + 1

def disjoint (x y : List Nat) : Bool :=
  (x.length : Int) < 4294967296 && (y.length : Int) < 4294967296 && offset x y == x.length

def cat (a b : Node) (c : Option Node := none) : Node :=
  mkNode .STRING_CONCAT (match c with | none => #[a, b] | some c => #[a, b, c])

def contains (s t : Node) : Node := mkNode .STRING_CONTAINS #[s, t]

def str (w : List Nat) : Node := .const (.string w)

def isString (n : Node) : Bool := n.checkedType == some .string

inductive Rule where
  | splitContains
  | contains
  | indexOf
  | replace

def Rule.cpc : Rule → CRule
  | .splitContains => .str_overlap_split_ctn
  | .contains => .str_overlap_endpoints_ctn
  | .indexOf => .str_overlap_endpoints_indexof
  | .replace => .str_overlap_endpoints_replace

def splitResult (a b d : Node) : Node := mkNode .OR #[contains a d, contains b d]

def indexOf (s t : Node) : Node := mkNode .STRING_INDEXOF #[s, t, .const (.integer 0)]

def replace (s t r : Node) : Node := mkNode .STRING_REPLACE #[s, t, r]

def endpoints (a b c d : List Nat) : Bool := disjoint a b && disjoint c.reverse d.reverse

def rhs? : Rule → Node → Option Node
  | .splitContains, .app (.kind .STRING_CONTAINS)
      ⟨[.app (.kind .STRING_CONCAT) ⟨[a, .const (.string c), b]⟩, .const (.string d)]⟩ =>
    if isString a && isString b && disjoint c d && disjoint d c then some (splitResult a b (str d)) else none
  | .contains, .app (.kind .STRING_CONTAINS)
      ⟨[.app (.kind .STRING_CONCAT) ⟨[.const (.string c₁), s, .const (.string c₂)]⟩,
        .app (.kind .STRING_CONCAT) ⟨[.const (.string d₁), t, .const (.string d₂)]⟩]⟩ =>
    if isString (str c₁) && isString (str d₁) && isString s && isString t && endpoints c₁ d₁ c₂ d₂ then
      some (contains s (cat (str d₁) t (some (str d₂))))
    else none
  | .indexOf, .app (.kind .STRING_INDEXOF)
      ⟨[.app (.kind .STRING_CONCAT) ⟨[s, .const (.string c)]⟩,
        .app (.kind .STRING_CONCAT) ⟨[t, .const (.string d)]⟩, .const (.integer 0)]⟩ =>
    if isString s && isString t && disjoint c.reverse d.reverse then
      some (indexOf s (cat t (str d)))
    else none
  | .replace, .app (.kind .STRING_REPLACE)
      ⟨[.app (.kind .STRING_CONCAT) ⟨[.const (.string c₁), s, .const (.string c₂)]⟩,
        .app (.kind .STRING_CONCAT) ⟨[.const (.string d₁), t, .const (.string d₂)]⟩, r]⟩ =>
    if isString (str c₁) && isString (str d₁) && isString s && isString t && isString r && endpoints c₁ d₁ c₂ d₂ then
      some (cat (str c₁) (replace s (cat (str d₁) t (some (str d₂))) r) (some (str c₂)))
    else none
  | _, _ => none

def check (rule : Rule) (n m : Node) : Bool :=
  rhs? rule n == some m && (eqNode n m).checkedBool

def Ok (rule : Rule) (n m : Node) : Prop := check rule n m = true

def cmds (rule : Rule) (n m : Node) : CCmdList :=
  .cons (.step rule.cpc (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.StrOverlap
