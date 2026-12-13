import Telos.Core.Theory.Strings.ReSigma

/-! Decide membership of the empty string, including stars with symbolic bodies. -/

open Eo Smtm

namespace Telos.ReNullable

open Node

/-- The nullability that Logos can decide from the expression's syntax. -/
def nullable? : Node → Option Bool
  | .app (.kind .REGEXP_ALL) ⟨[]⟩ => some true
  | .app (.kind .REGEXP_NONE) ⟨[]⟩ | .app (.kind .REGEXP_ALLCHAR) ⟨[]⟩ => some false
  | .app (.kind .STRING_TO_REGEXP) ⟨[.const (.string s)]⟩ => some s.isEmpty
  | .app (.kind .REGEXP_RANGE) ⟨[_, _]⟩ => some false
  | .app (.kind .REGEXP_STAR) ⟨[_]⟩ => some true
  | .app (.kind .REGEXP_COMPLEMENT) ⟨[r]⟩ => (nullable? r).map (!·)
  | .app (.kind k) cs =>
    if 2 ≤ cs.size && (k == .REGEXP_CONCAT || k == .REGEXP_UNION || k == .REGEXP_INTER) then do
      let bs ← cs.attach.toList.mapM fun c => nullable? c.1
      if k == .REGEXP_UNION then some (bs.any id) else some (bs.all id)
    else none
  | _ => none
termination_by n => sizeOf n
decreasing_by
  all_goals first
    | (have hs := Array.sizeOf_lt_of_mem c.2; simp [Node.app.sizeOf_spec]; omega)
    | (simp [Node.app.sizeOf_spec]; omega)

def rhs? : Node → Option Node
  | .app (.kind .STRING_IN_REGEXP) ⟨[.const (.string []), r]⟩ => (nullable? r).map mkBool
  | _ => none

def check (n m : Node) : Bool :=
  rhs? n == some m && (eqNode n m).smtTypeF == .Bool

def Ok (n m : Node) : Prop := check n m = true

def cmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_eval (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReNullable
