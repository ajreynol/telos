import Telos.Core.Step.StaticCommands

/-!
# CPC interpretation of template patterns

The generated rule proofs compare Logos's conclusions and premises with
these terms. The rewriter instantiates patterns directly on Telos nodes.
-/

open Eo

namespace Telos

namespace TPat

/-- `indexedEoShape` with symbolic indices, for the generated rule proofs. -/
def indexedShape : Kind → List Term → AppShape
  | .BITVECTOR_EXTRACT, [i, j] => .spine (.UOp2 .extract i j) (.exactly 1)
  | .REGEXP_REPEAT, [i] => .spine (.UOp1 .re_exp i) (.exactly 1)
  | .REGEXP_LOOP, [i, j] => .spine (.UOp2 .re_loop i j) (.exactly 1)
  | .INT_TO_BITVECTOR, [i] => .spine (.UOp1 .int_to_bv i) (.exactly 1)
  | .TUPLE_SELECT, [i] => .spine (.UOp1 .tuple_select i) (.exactly 1)
  | .TUPLE_UPDATE, [i] => .spine (.UOp1 .tuple_update i) (.exactly 2)
  | .BITVECTOR_REPEAT, [i] => .spine (.UOp1 .repeat i) (.exactly 1)
  | .BITVECTOR_ZERO_EXTEND, [i] => .spine (.UOp1 .zero_extend i) (.exactly 1)
  | .BITVECTOR_SIGN_EXTEND, [i] => .spine (.UOp1 .sign_extend i) (.exactly 1)
  | .BITVECTOR_ROTATE_LEFT, [i] => .spine (.UOp1 .rotate_left i) (.exactly 1)
  | .BITVECTOR_ROTATE_RIGHT, [i] => .spine (.UOp1 .rotate_right i) (.exactly 1)
  | _, _ => .none

mutual

/-- The CPC term of `p` for the argument terms `xs`, as `Node.toEo` writes it. -/
def term (xs : List Term) : TPat → Term
  | .var i => xs.getD i Term.Stuck
  | .const c => c.toEo
  | .indexed k is ps => (indexedShape k (termList xs is)).toEo (termList xs ps)
  | .bvConcat ps => (AppShape.rightAssocNil .concat (.const (.Binary 0 0))).toEo (termList xs ps)
  | .app k ps => k.eoShape.toEo (termList xs ps)

def termList (xs : List Term) : List TPat → List Term
  | [] => []
  | p :: ps => term xs p :: termList xs ps

end

end TPat

/-- `[0, 1, …, k-1]`: premises `0` to `k-1`, the first on top of the state. -/
def idxList (k : Nat) : CIndexList :=
  (List.range k).foldr (fun i acc => .cons (Int.ofNat i) acc) .nil

namespace TRule

/-- The premises as CPC formulas, for the argument terms `xs`. -/
def premTerms (r : TRule) (xs : List Term) : List Term :=
  r.premPats.map fun (a, b) => eoApp2 UserOp.eq (a.term xs) (b.term xs)

end TRule

end Telos
