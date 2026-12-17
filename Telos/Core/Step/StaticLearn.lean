import Telos.Core.Node.SmtTypeFast

/-! Checks for the conditional lemmas added by static learning. -/

namespace Telos.StaticLearn

open Node

/-- Endpoints of two equalities joined at a common node, in either orientation. -/
def endpoints? : Node → Option (Node × Node)
  | .app (.kind .AND) ⟨[.app (.kind .EQUAL) ⟨[a, b]⟩, .app (.kind .EQUAL) ⟨[c, d]⟩]⟩ =>
    if a == c then some (b, d) else if a == d then some (b, c)
    else if b == c then some (a, d) else if b == d then some (a, c) else none
  | _ => none

/-- Both disjuncts must connect the same pair of endpoints. -/
def diamond? : Node → Option Node
  | .app (.kind .OR) ⟨[p, q]⟩ => do
    let (a, d) ← endpoints? p
    let (e, h) ← endpoints? q
    if (a == e && d == h) || (a == h && d == e) then some (eqNode a d) else none
  | _ => none

def le : Node → Node → Bool
  | .const (.integer i), .const (.integer j) => decide (i ≤ j)
  | .const (.rational i), .const (.rational j) => decide (i ≤ j)
  | _, _ => false

/-- A lower bound can only decrease, an upper bound can only increase. -/
def fits (lower : Bool) (k m : Node) : Bool := if lower then le m k else le k m

def fact (lower : Bool) (x m : Node) : Node → Bool
  | .app (.kind r) ⟨[b, k]⟩ =>
    r == (if lower then .GEQ else .LEQ) && b == x && fits lower k m
  | _ => false

/-- Each branch must itself be a suitable numeral or have an explicit bound
in the antecedent. -/
def branch (lower : Bool) (x m a : Node) : Bool :=
  fits lower x m || match a with
    | .app (.kind .AND) ⟨[p, q]⟩ => fact lower x m p || fact lower x m q
    | _ => fact lower x m a

def bounds (a : Node) : Node → Bool
  | .app (.kind r) ⟨[.app (.kind .ITE) ⟨[c, x, y]⟩, m]⟩ =>
    let lower := r == .GEQ
    (lower || r == .LEQ) && c.smtTypeF == .Bool && branch lower x m a && branch lower y m a
  | _ => false

def check (l : Node) : Bool :=
  l.smtTypeF == .Bool && match l with
    | .app (.kind .IMPLIES) ⟨[a, b]⟩ => diamond? a == some b || bounds a b
    | _ => false

end Telos.StaticLearn
