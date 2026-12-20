import Cpc.Logos
import Telos.Core.Node.ToEo
import Telos.Core.Node.CheckedType

/-! Membership in an alphabet, a character range, or the language of all strings. -/

open Eo

namespace Telos.ReAtom

open Node

/-- CPC preserves the entire application of a free or bound function.
Zero arguments do not form an application in the CPC translation. -/
def isCall : Node → Bool
  | .app (.node .APPLY_UF (.var ..)) args
  | .app (.node .APPLY_UF (.boundVar ..)) args => 1 ≤ args.size
  | _ => false

structure Call where
  node : Node
  valid : isCall node = true
  deriving DecidableEq

inductive Form where
  | all
  | allStar
  | char
  | range (lo hi : Nat)

def form? : Node → Option Form
  | .app (.kind .REGEXP_ALL) ⟨[]⟩ => some .all
  | .app (.kind .REGEXP_STAR) ⟨[.app (.kind .REGEXP_ALLCHAR) ⟨[]⟩]⟩ => some .allStar
  | .app (.kind .REGEXP_ALLCHAR) ⟨[]⟩ => some .char
  | .app (.kind .REGEXP_RANGE) ⟨[.const (.string [lo]), .const (.string [hi])]⟩ => some (.range lo hi)
  | _ => none

def code (c : Nat) : Int := if c < 196608 then c else -1

def inside (lo c hi : Nat) : Bool := code lo ≤ code c && code c ≤ code hi

def accepts : Form → List Nat → Bool
  | .all, _ | .allStar, _ | .char, [_] => true
  | .range lo hi, [c] => inside lo c hi
  | _, _ => false

def rhs? : Node → Option Node
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string w), r]⟩ => do
    if (w.length : Int) < 4294967296 then
      return mkBool (accepts (← form? r) w)
    else none
  | _ => none

def check (n m : Node) : Bool :=
  rhs? n == some m && (eqNode n m).checkedBool

def Ok (n m : Node) : Prop := check n m = true

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_eval (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReAtom
