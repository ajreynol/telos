import Telos.Core.Node.SmtTypeFast

/-!
# The conclusion of `arith_reduction`, natively

CPC's `arith_reduction` concludes `($arith_reduction_pred t)` for an extended
arithmetic operator `t`: `(= t m)` for a partial operator or `abs`, eliminated
into `m`, and `(and (= t k) L)` for a total one, purified into the skolem `k`
with the lemma `L` bounding it. `predOf t` builds that conclusion as a node, and
`StaticProc.arithRed` (`Telos/Core/Step/Static.lean`) takes the step without running
Logos: `verification/TelosProofs/Core/Theory/Arith/ArithRed.lean` proves that the translation
of `predOf t` is Logos's conclusion, when `Ok t` holds.

`Ok t` asks that the operands be of type `Int` or `Real` (Logos computes the
conclusion from their types), of type `Int` for `div_total` and `mod_total`, and
for those, whose lemma
Logos specializes to a numeral divisor, that the divisor be a nonzero integer
constant or a term whose translation is not a numeral (`notNumeral`).
`int.log2` is not covered (telos does not eliminate it).
-/

namespace Telos.ArithRed

open Smtm Node

/-- An arithmetic type. -/
def isArith : SmtType → Bool
  | .Int | .Real => true
  | _ => false

/-- The type `Int`. -/
def isInt : SmtType → Bool
  | .Int => true
  | _ => false

def intC (i : Int) : Node := .const (.integer i)
def ratC (q : Rat) : Node := .const (.rational q)

/-- `0` of the type of `u`: `$arith_mk_zero`. -/
def zeroOf (u : Node) : Node := if isInt u.smtTypeF then intC 0 else ratC 0

/-- `u` as a real: `(to_real u)` for an integer `u`. -/
def toReal (u : Node) : Node := if isInt u.smtTypeF then mkNode .TO_REAL #[u] else u

/-- A term whose translation is not a numeral, by its shape. -/
def notNumeral : Node → Bool
  | .var .. | .boundVar .. => true
  | .app _ cs | .skolem _ cs => !cs.isEmpty
  | .const _ => false

/-- The bounds `0 ≤ u - k < 1` of `$arith_to_int_reduction`, for `k` the
integer part of `u`. -/
def toIntBounds (u k : Node) : Node :=
  let d := mkNode .SUB #[u, mkNode .TO_REAL #[k]]
  mkNode .AND #[mkNode .LEQ #[ratC 0, d], mkNode .LT #[d, ratC 1]]

/-- `b * k ≤ a < b * (k + s)`. -/
def divBounds (a b k s : Node) : Node :=
  mkNode .AND #[mkNode .LEQ #[mkNode .MULT #[b, k], a],
    mkNode .LT #[a, mkNode .MULT #[b, mkNode .ADD #[k, s]]]]

/-- `$arith_int_div_total_reduction a b`, for `k` the quotient: the bounds for
the sign of a numeral `b`, else both, guarded by the sign of `b`. -/
def divTotalLemma (a b k : Node) : Node :=
  match b with
  | .const (.integer i) => divBounds a b k (intC (if i < 0 then -1 else 1))
  | _ =>
    mkNode .AND #[mkNode .IMPLIES #[mkNode .GT #[b, intC 0], divBounds a b k (intC 1)],
      mkNode .IMPLIES #[mkNode .LT #[b, intC 0], divBounds a b k (intC (-1))]]

/-- What `t` is eliminated into: the right side of `(= t m)` in the conclusion. -/
def resultOf (t : Node) : Node :=
  match t with
  | .app (.kind .IS_INTEGER) ⟨[u]⟩ =>
    eqNode u (mkNode .TO_REAL #[mkPurifySkolem (mkNode .TO_INTEGER #[u])])
  | .app (.kind .TO_INTEGER) ⟨[_]⟩ | .app (.kind .DIVISION_TOTAL) ⟨[_, _]⟩
  | .app (.kind .INTS_DIVISION_TOTAL) ⟨[_, _]⟩ => mkPurifySkolem t
  | .app (.kind .DIVISION) ⟨[u, v]⟩ =>
    iteNode (eqNode v (zeroOf v)) (applyUF (mkSkolem .DIV_BY_ZERO #[]) #[toReal u])
      (mkNode .DIVISION_TOTAL #[u, v])
  | .app (.kind .INTS_DIVISION) ⟨[a, b]⟩ =>
    iteNode (eqNode b (intC 0)) (applyUF (mkSkolem .INT_DIV_BY_ZERO #[]) #[a])
      (mkNode .INTS_DIVISION_TOTAL #[a, b])
  | .app (.kind .INTS_MODULUS) ⟨[a, b]⟩ =>
    iteNode (eqNode b (intC 0)) (applyUF (mkSkolem .MOD_BY_ZERO #[]) #[a])
      (mkNode .INTS_MODULUS_TOTAL #[a, b])
  | .app (.kind .INTS_MODULUS_TOTAL) ⟨[a, b]⟩ =>
    mkNode .SUB #[a, mkNode .MULT #[b, mkPurifySkolem (mkNode .INTS_DIVISION_TOTAL #[a, b])]]
  | .app (.kind .ABS) ⟨[u]⟩ => iteNode (mkNode .LT #[u, zeroOf u]) (mkNode .NEG #[u]) u
  | _ => t

/-- The lemma of the skolem `t` is purified into, for a total operator. -/
def lemmaOf (t : Node) : Option Node :=
  match t with
  | .app (.kind .IS_INTEGER) ⟨[u]⟩ => some (toIntBounds u (mkPurifySkolem (mkNode .TO_INTEGER #[u])))
  | .app (.kind .TO_INTEGER) ⟨[u]⟩ => some (toIntBounds u (mkPurifySkolem t))
  | .app (.kind .DIVISION_TOTAL) ⟨[u, v]⟩ =>
    let vr := toReal v
    some (mkNode .IMPLIES #[notNode (eqNode vr (ratC 0)),
      eqNode (mkNode .MULT #[vr, mkPurifySkolem t]) (toReal u)])
  | .app (.kind .INTS_DIVISION_TOTAL) ⟨[a, b]⟩ => some (divTotalLemma a b (mkPurifySkolem t))
  | .app (.kind .INTS_MODULUS_TOTAL) ⟨[a, b]⟩ =>
    some (divTotalLemma a b (mkPurifySkolem (mkNode .INTS_DIVISION_TOTAL #[a, b])))
  | _ => none

/-- `(= t m)`, with the lemma `L` if any: `(and (= t m) L)`. -/
def withLemma (t m : Node) : Option Node → Node
  | none => eqNode t m
  | some L => mkNode .AND #[eqNode t m, L]

/-- `($arith_reduction_pred t)`. -/
def predOf (t : Node) : Node := withLemma t (resultOf t) (lemmaOf t)

/-- The divisor of `div_total` or `mod_total` is a nonzero numeral, or not a numeral. -/
def divisorOk : Node → Bool
  | .const (.integer i) => i != 0
  | b => notNumeral b

/-- The operators `predOf` covers, with operands of arithmetic type. -/
def Ok (t : Node) : Bool :=
  match t with
  | .app (.kind .IS_INTEGER) ⟨[u]⟩ | .app (.kind .TO_INTEGER) ⟨[u]⟩ | .app (.kind .ABS) ⟨[u]⟩ =>
    isArith u.smtTypeF
  | .app (.kind .DIVISION) ⟨[u, v]⟩ | .app (.kind .DIVISION_TOTAL) ⟨[u, v]⟩
  | .app (.kind .INTS_DIVISION) ⟨[u, v]⟩ | .app (.kind .INTS_MODULUS) ⟨[u, v]⟩ =>
    isArith u.smtTypeF && isArith v.smtTypeF
  | .app (.kind .INTS_DIVISION_TOTAL) ⟨[a, b]⟩ | .app (.kind .INTS_MODULUS_TOTAL) ⟨[a, b]⟩ =>
    isInt a.smtTypeF && isInt b.smtTypeF && divisorOk b
  | _ => false

end Telos.ArithRed
