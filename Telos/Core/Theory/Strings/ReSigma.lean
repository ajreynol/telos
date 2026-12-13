import Telos.Core.Theory.Strings.ReLoop

/-! Membership in a concatenation of `re.allchar` and `(re.* re.allchar)`. -/

open Eo Smtm

namespace Telos.ReSigma

open Node

def allchar : Node := mkNode .REGEXP_ALLCHAR #[]
def star (r : Node) : Node := mkNode .REGEXP_STAR #[r]
def membership (s r : Node) : Node := mkNode .STRING_IN_REGEXP #[s, r]
def len (s : Node) : Node := mkNode .STRING_LENGTH #[s]

/-- Count the single characters and record whether a star permits extra characters. -/
def bounds (allowStar : Bool) : List Node → Option (Nat × Bool)
  | [] => some (0, false)
  | r :: rs => do
    let (count, extra) ← bounds allowStar rs
    if r == allchar then some (count + 1, extra)
    else if allowStar && r == star allchar then some (count, true)
    else none

def result (starred : Bool) (s : Node) (count : Nat) (extra : Bool) : Node :=
  let k := Node.const (.integer count)
  if starred then eqNode (mkNode .INTS_MODULUS #[len s, k]) (.const (.integer 0))
  else mkNode (if extra then .GEQ else .EQUAL) #[len s, k]

def concatArgs? : Node → Option (List Node)
  | .app (.kind .REGEXP_CONCAT) ⟨a :: b :: rs⟩ => some (a :: b :: rs)
  | r => if r == ReLoop.epsilon then some [] else none

def body? (starred : Bool) (r : Node) : Option Node :=
  if starred then
    match r with
    | .app (.kind .REGEXP_STAR) ⟨[body]⟩ => some body
    | _ => none
  else some r

def rhs? (starred : Bool) : Node → Option Node
  | .app (.kind .STRING_IN_REGEXP) ⟨[s, r]⟩ => do
    let body ← body? starred r
    let rs ← concatArgs? body
    let (count, extra) ← bounds (!starred) rs
    if starred && count == 0 then none else some (result starred s count extra)
  | _ => none

def rule (starred : Bool) : CRule := if starred then .str_in_re_sigma_star else .str_in_re_sigma

def check (starred : Bool) (n m : Node) : Bool :=
  rhs? starred n == some m && (eqNode n m).smtTypeF == .Bool

def Ok (starred : Bool) (n m : Node) : Prop := check starred n m = true

def cmds (starred : Bool) (n m : Node) : CCmdList :=
  .cons (.step (rule starred) (.cons (eqFormula n m) .nil) .nil) .nil

/-- A length shared by all operands of a union or intersection. -/
def sharedLength : List Nat → Option Nat
  | [] => none
  | n :: ns => if ns.all (· == n) then some n else none

/-- The syntactic fixed length used by `str_in_re_concat_star_char`. -/
def fixedLength? : Node → Option Nat
  | .app (.kind .REGEXP_ALLCHAR) ⟨[]⟩ => some 1
  | .app (.kind .REGEXP_RANGE) ⟨[_, _]⟩ => some 1
  | .app (.kind .STRING_TO_REGEXP) ⟨[.const (.string s)]⟩ => some s.length
  | .app (.kind k) cs =>
    if 2 ≤ cs.size && (k == .REGEXP_CONCAT || k == .REGEXP_UNION || k == .REGEXP_INTER) then do
      let ns ← cs.attach.toList.mapM fun c => fixedLength? c.1
      if k == .REGEXP_CONCAT then some ns.sum else sharedLength ns
    else none
  | _ => none
termination_by n => sizeOf n
decreasing_by
  have hs := Array.sizeOf_lt_of_mem c.2
  simp [Node.app.sizeOf_spec]
  omega

def concatStarRhs? : Node → Option Node
  | .app (.kind .STRING_IN_REGEXP)
      ⟨[.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩, r@(.app (.kind .REGEXP_STAR) ⟨[body]⟩)]⟩ =>
    if a.smtTypeF == .Seq .Char && fixedLength? body == some 1 then
      some (mkNode .AND ((a :: b :: cs).map (membership · r)).toArray)
    else none
  | _ => none

def concatStarCheck (n m : Node) : Bool :=
  concatStarRhs? n == some m && (eqNode n m).smtTypeF == .Bool

def concatStarOk (n m : Node) : Prop := concatStarCheck n m = true

def concatStarCmds (n m : Node) : CCmdList :=
  .cons (.step .str_in_re_concat_star_char (.cons (eqFormula n m) .nil) .nil) .nil

end Telos.ReSigma
