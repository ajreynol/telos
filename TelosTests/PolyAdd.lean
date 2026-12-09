import Telos.Core.Theory.Arith.PolyNorm
open Telos Telos.Arith

/-! `Poly.addAllHash` (and so `Poly.addAll`) gives the list, in order, that
adding the monomials one at a time gives (cvc5's `addToSum` order, which the
normal forms and their callers follow). The sequential definition is repeated
here as the reference. -/

/-- Add one monomial: a new one goes last, and one that changes moves last. -/
def addMono (p : Poly) (m : Mono) (c : Rat) : Poly :=
  if c = 0 then p
  else match p.find? (fun e => decide (e.1 = m)) with
    | some (_, d) =>
      let p := p.filter (fun e => !decide (e.1 = m))
      if c + d = 0 then p else p ++ [(m, c + d)]
    | none => p ++ [(m, c)]

def addSeq (p : Poly) (es : List (Mono × Rat)) : Poly := es.foldl (fun acc (m, c) => addMono acc m c) p

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- `n` monomials over a few leaves, with coefficients in `-2..2`, so that
monomials repeat, cancel, and come back. -/
def gen (s n : Nat) : Nat × List (Mono × Rat) := Id.run do
  let mut s := s
  let mut out := []
  for _ in [0:n] do
    s := lcg s
    let k := s % 6
    s := lcg s
    let c : Rat := ((s % 5 : Nat) : Int) - 2
    let m : Mono := if k == 0 then [] else
      (List.range (k % 3 + 1)).map fun j => Node.const (.integer ((k + j : Nat) : Int))
    out := out ++ [(m, c)]
  return (s, out)

def check (t seed : Nat) : Bool :=
  let (s, p) := gen seed (t % 7)
  let (_, es) := gen s (t % 23)
  let p := addSeq [] p
  decide (addSeq p es = Poly.addAll p es) && decide (addSeq p es = Poly.addAllHash p es)

#guard (List.range 1000).all fun t => check t (t * 7 + 3)

/-! `Poly.sorted`, which computes what `monoLt` compares once per monomial, sorts
as `monoLt` does. -/

def checkSorted (t seed : Nat) : Bool :=
  let (_, es) := gen seed (t % 23)
  let p := Poly.addAll [] es
  decide (p.sorted = p.mergeSort fun a b => !monoLt b.1 a.1)

#guard (List.range 500).all fun t => checkSorted t (t * 11 + 5)
