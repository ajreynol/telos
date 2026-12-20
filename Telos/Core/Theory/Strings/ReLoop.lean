import Cpc.Logos
import Telos.Core.Node.ToEo
import Telos.Core.Node.CheckedType

/-! Structural expansion of a bounded regular-expression loop. -/

open Eo

namespace Telos.ReLoop

open Node

def epsilon : Node := mkNode .STRING_TO_REGEXP #[.const (.string [])]

def copies (r : Node) : Nat → Node
  | 0 => epsilon
  | 1 => r
  | n + 2 => mkNode .REGEXP_CONCAT (List.replicate (n + 2) r).toArray

/-- The alternatives, from the lower bound through the upper bound. -/
def expand (r : Node) (lower : Nat) : Nat → Node
  | 0 => copies r lower
  | span + 1 => mkNode .REGEXP_UNION ((List.range' lower (span + 2)).map (copies r)).toArray

def rhs? : Node → Option Node
  | .app (.indexed .REGEXP_LOOP ⟨[l, u]⟩) ⟨[r]⟩ =>
    let span := u - l
    if 0 ≤ l && 0 ≤ span && l < 4294967296 && span < 4294967296 && r.checkedType == some .regExp then
      some (expand r l.toNat span.toNat)
    else none
  | _ => none

def check (n m : Node) : Bool :=
  rhs? n == some m && (eqNode n m).checkedBool

def Ok (n m : Node) : Prop := check n m = true

def cmds (n m : Node) : CCmdList :=
  .cons (.step .re_loop_elim (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReLoop
