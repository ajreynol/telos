import Telos.Core.Theory.Arith.ArithRed

/-! Node certificates for the nonlinear solver's multiplication lemmas. -/

namespace Telos.ArithMult

open Node ArithRed

def mul (a b : Node) : Node := mkNode .MULT #[a, b]

def reverseKind : Kind → Kind
  | .LT => .GT | .LEQ => .GEQ | .GEQ => .LEQ | .GT => .LT | k => k

def signLit (pos : Bool) (x : Node) : Node :=
  mkNode (if pos then .GT else .LT) #[x, zeroOf x]

/-- Multiplication by a negative factor reverses the comparison. -/
def scaled (pos : Bool) (k : Kind) (m x y : Node) : Node :=
  mkNode (if pos then k else reverseKind k) #[mul m x, mul m y]

def bound (pos : Bool) (k : Kind) (m x y : Node) : Node :=
  mkNode .IMPLIES #[andNode (signLit pos m) (mkNode k #[x, y]), scaled pos k m x y]

def boundOk (pos : Bool) (k : Kind) (m x y : Node) : Bool :=
  (k == .EQUAL || k == .LT || k == .LEQ || k == .GT || k == .GEQ) &&
    isArith m.smtTypeF && (mkNode k #[x, y]).smtTypeF == .Bool &&
    (bound pos k m x y).smtTypeF == .Bool

/-- Compare `x*y` with its tangent plane at `(a,b)`. -/
def tangentLhs (x y a b : Node) (geq : Bool) : Node :=
  let plane := mkNode .SUB #[mkNode .ADD #[mul b x, mul a y], mul a b]
  mkNode (if geq then .GEQ else .LEQ) #[mul x y, plane]

def tangentRhs (x y a b : Node) (geq : Bool) : Node :=
  let lo := mkNode (if geq then .LEQ else .GEQ) #[y, b]
  let hi := mkNode (if geq then .GEQ else .LEQ) #[y, b]
  orNode (andNode (mkNode .LEQ #[x, a]) lo) (andNode (mkNode .GEQ #[x, a]) hi)

def tangent (x y a b : Node) (geq : Bool) : Node :=
  eqNode (tangentLhs x y a b geq) (tangentRhs x y a b geq)

def tangentOk (x y a b : Node) (geq : Bool) : Bool :=
  isArith x.smtTypeF && isArith y.smtTypeF && isArith a.smtTypeF && isArith b.smtTypeF &&
    isArith (mul b x).smtTypeF && (tangent x y a b geq).smtTypeF == .Bool

/-- Each additional pair of a nonzero factor preserves the product's sign. -/
def stripPairs (x : Node) : List Node → List Node
  | y :: z :: xs => if x == y && x == z then stripPairs x xs else y :: z :: xs
  | xs => xs

/-- Match the explanation against the factors in order. A disequality to
zero accounts for an even power. A strict bound accounts for an odd power. -/
def productSign : List Node → List Node → Option Bool
  | [], [] => some true
  | l :: ls, x :: xs =>
    if l == signLit true x then productSign ls (stripPairs x xs)
    else if l == signLit false x then (!·) <$> productSign ls (stripPairs x xs)
    else if l == notNode (eqNode x (zeroOf x)) then
      match xs with
      | y :: ys => if x == y then productSign ls (stripPairs x ys) else none
      | [] => none
    else none
  | _, _ => none

def literals : Node → List Node
  | .app (.kind .AND) cs => cs.toList
  | l => [l]

def signOk (h m n : Node) : Bool :=
  match m with
  | .app (.kind .MULT) cs =>
    2 ≤ cs.size && isArith m.smtTypeF && cs.all (fun x => x.smtTypeF == m.smtTypeF) &&
      h.smtTypeF == .Bool && (productSign (literals h) cs.toList).any fun pos =>
        (signLit pos m).smtTypeF == .Bool && n == mkNode .IMPLIES #[h, signLit pos m]
  | _ => false

end Telos.ArithMult
