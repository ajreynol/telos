import Telos.Core.Theory.Arith.PolyNorm
import Telos.Core.Node.EoNe

/-!
# Bounds for string arithmetic

Certify a normalized sum by checking a lower bound for each summand.
A negative coefficient turns a lower bound into an upper bound on its factor.
The resulting sum must have a nonnegative polynomial in string lengths.
-/

namespace Telos.ArithBounds

open Node

def num (i : Int) : Node := .const (.integer i)
def len (s : Node) := mkNode .STRING_LENGTH #[s]
def add (a b : Node) := mkNode .ADD #[a, b]
def sub (a b : Node) := mkNode .SUB #[a, b]

def isLength : Node → Bool
  | .app (.kind .STRING_LENGTH) ⟨[_]⟩ => true
  | _ => false

/-- With signs disabled this checks that the CPC test returns a Boolean.
Both operands of CPC's disjunction for replacement must be defined. -/
def polynomial (signs : Bool) (a : Node) : Bool :=
  a.checkedType == some .integer && (Arith.polyOf a).all fun (xs, c) =>
    (!signs || decide (0 ≤ c)) && xs.all isLength

def ge (a b : Node) := polynomial true (sub a b)

/-- CPC compares with the requested count first, then the source length.
Exclude that first match explicitly when using either of the other bounds. -/
def substr (s i count y : Node) (under : Bool) : Bool :=
  let l := len s
  if y == count then
    if under then polynomial true i && ge l (add i count) else polynomial true count
  else y.eoNe count &&
    if y == l then !under
    else y == sub l i &&
      if under then polynomial true i && ge (add i count) l else ge l i

def replace (s t r y : Node) (under : Bool) : Bool :=
  let a := len s
  let b := len t
  let c := len r
  if y == a then
    if under then
      (ge c b && polynomial false (sub c a)) || (polynomial false (sub c b) && ge c a)
    else ge b c
  else if under then y == sub a b else y == add a c

def fromInt (i y : Node) (under : Bool) : Bool :=
  if under then y == num 1 && y.eoNe i && polynomial true i
  else if y == add i (num 1) then polynomial true i
  else y == i && ge i (add (num 0) (num 1))

def lengthBound (s y : Node) (under : Bool) : Bool :=
  match s with
  | .app (.kind .STRING_SUBSTR) ⟨[x, i, c]⟩ => i.checkedType == some .integer && c.checkedType == some .integer && substr x i c y under
  | .app (.kind .STRING_REPLACE) ⟨[x, t, r]⟩ => (len x).checkedType == some .integer && replace x t r y under
  | .app (.kind .STRING_ITOS) ⟨[i]⟩ => i.checkedType == some .integer && fromInt i y under
  | _ => false

def bound (x y : Node) (under : Bool) : Bool :=
  y.checkedType == some .integer &&
  match x with
  | .app (.kind .STRING_LENGTH) ⟨[s]⟩ => lengthBound s y under
  | .app (.kind .STRING_INDEXOF) ⟨[s, t, _]⟩ =>
    if under then y == num (-1)
    else y == len s || (y == sub (len s) (len t) && ge (len s) (len t))
  | .app (.kind .STRING_STOI) ⟨[_]⟩ => under && y == num (-1)
  | _ => false

def summand (x y : Node) : Bool :=
  x.checkedType == some .integer && y.checkedType == some .integer &&
    (x == y || match x, y with
      | .app (.kind .MULT) ⟨[.const (.integer i), a]⟩, .app (.kind .MULT) ⟨[.const (.integer j), b]⟩ =>
        i == j && bound a b (decide (0 ≤ i))
      | _, _ => bound x y true)

def pairs : List Node → List Node → Bool
  | [], [] => true
  | x :: xs, y :: ys => summand x y && pairs xs ys
  | _, _ => false

def lower (x y : Node) : Bool :=
  match x, y with
  | .app (.kind .ADD) ⟨a :: b :: cs⟩, .app (.kind .ADD) ⟨d :: e :: fs⟩ =>
    pairs (a :: b :: cs) (d :: e :: fs)
  | _, _ => summand x y

def check (approx : Bool) (n m : Node) : Bool :=
  (eqNode n m).checkedBool &&
  match n with
  | .app (.kind .GEQ) ⟨[x, .const (.integer 0)]⟩ =>
    if approx then
      match m with
      | .app (.kind .GEQ) ⟨[y, .const (.integer 0)]⟩ => lower x y && ge y (num 0)
      | _ => false
    else m == mkTrue && polynomial true x
  | _ => false

end Telos.ArithBounds
