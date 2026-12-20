import Telos.Core.Theory.Arith.ArithRed

/-! Multiplying comparisons of absolute values under assumptions. -/

namespace Telos.MultAbs

open Node ArithRed

def mkAbs (x : Node) : Node := mkNode .ABS #[x]

def absLit (strict : Bool) (x y : Node) : Node :=
  mkNode (if strict then .GT else .EQUAL) #[mkAbs x, mkAbs y]

/-- Prove each comparison once, then use it `copies` times. -/
structure Factor where
  x : Node
  y : Node
  strict : Bool
  copies : Nat

def Factor.lit (f : Factor) := absLit f.strict f.x f.y

def Factor.nonzero (f : Factor) := notNode (eqNode f.x (zeroOf f.x))

/-- In a strict product comparison, an equality can only be used when its
common magnitude is positive. -/
def Factor.needsGuard (f : Factor) (strict : Bool) : Bool := strict && !f.strict

def Factor.premises (f : Factor) (strict : Bool) : List Node :=
  if f.needsGuard strict then [f.lit, f.nonzero] else [f.lit]

structure Plan where
  strict : Bool
  factors : List Factor

namespace Plan

def premises (p : Plan) : List Node := p.factors.flatMap (·.premises p.strict)

def expanded (p : Plan) : List Factor :=
  p.factors.flatMap fun f => List.replicate f.copies f

def product (fs : List Factor) (side : Factor → Node) : Node :=
  mkNode .MULT (fs.map side).toArray

def conclusion (p : Plan) : Node :=
  let fs := p.expanded
  absLit p.strict (product fs Factor.x) (product fs Factor.y)

/-- CPC starts with a comparison of the requested kind. Equality products
use only equalities. Both products must have the same arithmetic sort. -/
def ok (p : Plan) : Bool :=
  let fs := p.expanded
  let x := product fs Factor.x
  let y := product fs Factor.y
  p.factors.all (fun f => 0 < f.copies) && 2 ≤ fs.length && fs.head?.map Factor.strict == some p.strict &&
    (x.checkedType.any fun t =>
      numeric t && y.checkedType == some t &&
        fs.all fun f => (p.strict || !f.strict) && f.x.checkedType == some t && f.y.checkedType == some t) &&
    (absLit p.strict x y).checkedBool

end Plan

end Telos.MultAbs
