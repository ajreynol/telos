import Telos.Solver.Theory.ModelValue

/-!
# Literal patterns in sequence models

The model evaluator's counterpart to cvc5's evaluation of sequence pattern
operators. Logos implements these through regular expressions over arbitrary
values. This is the same derivative matcher, with model values as its leaves;
its equality is `MVal.veq`, including sets, arrays and nested sequences.
-/

namespace Telos.Solver.SequencePattern

inductive Re where
  | empty
  | epsilon
  | elem (v : MVal)
  | concat (a b : Re)
  | union (a b : Re)

def ceq : Re → Re → Bool
  | .empty, .empty | .epsilon, .epsilon => true
  | .elem a, .elem b => a.veq b
  | .concat a b, .concat c d | .union a b, .union c d => ceq a c && ceq b d
  | _, _ => false

def concat : Re → Re → Re
  | .empty, _ | _, .empty => .empty
  | .epsilon, r | r, .epsilon => r
  | a, b => .concat a b

def union : Re → Re → Re
  | .empty, r | r, .empty => r
  | a, b => if ceq a b then a else .union a b

def nullable : Re → Bool
  | .empty | .elem _ => false
  | .epsilon => true
  | .concat a b => nullable a && nullable b
  | .union a b => nullable a || nullable b

def deriv (v : MVal) : Re → Re
  | .empty | .epsilon => .empty
  | .elem w => if v.veq w then .epsilon else .empty
  | .concat a b => union (concat (deriv v a) b) (if nullable a then deriv v b else .empty)
  | .union a b => union (deriv v a) (deriv v b)

def ofList : List MVal → Re
  | [] => .epsilon
  | v :: vs => concat (.elem v) (ofList vs)

def prefixLen (r : Re) : List MVal → Nat → Option Nat
  | [], n => if nullable r then some n else none
  | v :: vs, n => if nullable r then some n else prefixLen (deriv v r) vs (n + 1)

def find (r : Re) : List MVal → Nat → Option (Nat × Nat)
  | vs, i => match prefixLen r vs 0 with
    | some n => some (i, n)
    | none => match vs with
      | [] => none
      | _ :: rest => find r rest (i + 1)

def indexOf (vs pat : List MVal) (i : Int) : Int :=
  if i < 0 then -1
  else if i.toNat ≤ vs.length then
    match find (ofList pat) (vs.drop i.toNat) i.toNat with
    | some (j, _) => Int.ofNat j
    | none => -1
  else -1

def replace (vs pat repl : List MVal) : List MVal :=
  match find (ofList pat) vs 0 with
  | some (i, n) => vs.take i ++ repl ++ vs.drop (i + n)
  | none => vs

def positivePrefix (r : Re) : List MVal → Option Nat
  | [] => none
  | v :: vs => (prefixLen (deriv v r) vs 0).map (· + 1)

def replaceAllAux (r : Re) (repl : List MVal) : Nat → List MVal → List MVal
  | 0, vs => vs
  | fuel + 1, vs => match positivePrefix r vs with
    | some (n + 1) => repl ++ replaceAllAux r repl fuel (vs.drop (n + 1))
    | _ => match vs with
      | [] => []
      | v :: rest => v :: replaceAllAux r repl fuel rest

def replaceAll (vs pat repl : List MVal) : List MVal :=
  replaceAllAux (ofList pat) repl (vs.length + 1) vs

end Telos.Solver.SequencePattern
