import Telos.Core.Node.Key
import Telos.Core.Node.SmtTypeFast
import Std.Data.HashSet

/-!
# Constant results of `distinct`

cvc5's `DISTINCT_CARD_CONFLICT` and `DISTINCT_TRUE` for primitive literals.
The former depends only on the sort and arity. For the latter, check the
literal sort and exclude repetitions with a hash set instead of comparing
every pair as the CPC program does.
-/

open Smtm

namespace Telos.DistinctCheck

open Node

/-- A width at least as large as the arity cannot give a conflict.
Check this before constructing the power. CPC bounds exponents by 2^32. -/
def tooMany (k : Nat) : SmtType → Bool
  | .Bool => 2 < k
  | .BitVec w => w < k && w < 4294967296 && 2 ^ w < k
  | _ => false

/-- These literal forms have distinct CPC terms for distinct values. -/
def literalType : Node → Option SmtType
  | .const (.boolean _) => some .Bool
  | .const (.integer _) => some .Int
  | .const (.rational _) => some .Real
  | .const (.string _) => some (.Seq .Char)
  | .const (.bitVector w _) => if w < 0 then none else some (.BitVec w.toNat)
  | _ => none

def literals (T : SmtType) : List Node → Std.HashSet Key → Bool
  | [], _ => true
  | x :: xs, seen =>
    literalType x == some T && !seen.contains ⟨x⟩ && literals T xs (seen.insert ⟨x⟩)

def check (value : Bool) (n m : Node) : Bool :=
  match n with
  | .app (.kind .DISTINCT) ⟨x :: y :: xs⟩ =>
    let args := x :: y :: xs
    (if value then literals x.smtTypeF args {} else tooMany args.length x.smtTypeF) &&
      m == .const (.boolean value) && (eqNode n m).smtTypeF == .Bool
  | _ => false

end Telos.DistinctCheck
