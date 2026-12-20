import Telos.Core.Node.Key
import Telos.Core.Node.CheckedType
import Std.Data.HashSet

/-!
# Constant results of `distinct`

cvc5's `DISTINCT_CARD_CONFLICT` and `DISTINCT_TRUE` for primitive literals.
The former depends only on the sort and arity. For the latter, check the
literal sort and exclude repetitions with a hash set instead of comparing
every pair as the CPC program does.
-/

namespace Telos.DistinctCheck

open Node

/-- A width at least as large as the arity cannot give a conflict.
Check this before constructing the power. CPC bounds exponents by 2^32. -/
def tooMany (k : Nat) : TypeNode → Bool
  | .boolean => 2 < k
  | .bitVector (.ofNat w) => w < k && w < 4294967296 && 2 ^ w < k
  | _ => false

/-- These literal forms have distinct CPC terms for distinct values. -/
def literalType : Node → Option TypeNode
  | .const (.boolean _) => some .boolean
  | .const (.integer _) => some .integer
  | .const (.rational _) => some .real
  | .const (.string _) => some .string
  | .const (.bitVector (.ofNat w) _) => some (.bitVector w)
  | _ => none

def literals (T : TypeNode) : List Node → Std.HashSet Key → Bool
  | [], _ => true
  | x :: xs, seen =>
    literalType x == some T && !seen.contains ⟨x⟩ && literals T xs (seen.insert ⟨x⟩)

def check (value : Bool) (n m : Node) : Bool :=
  match n with
  | .app (.kind .DISTINCT) ⟨x :: y :: xs⟩ =>
    let args := x :: y :: xs
    (x.checkedType.any fun t => if value then literals t args {} else tooMany args.length t) &&
      m == .const (.boolean value) && (eqNode n m).checkedBool
  | _ => false

end Telos.DistinctCheck
