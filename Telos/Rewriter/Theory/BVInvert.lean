import Telos.Rewriter.Theory.BVNorm

/-! # Inversion of bit-vector equalities

The equivalence-preserving paths through `bvnot`, binary `bvxor`, `bvadd`,
`bvneg` and multiplication by an odd constant used by cvc5's `getBvInvertSolve`.
Each step isolates one child of the left side and applies the inverse
operation to the right side. The proof is assembled from the CPC inversion
rules as the path is followed.
-/

namespace Telos.BvInvert

open Node

private def xorComm (a b : Node) : Option (Rw (StaticProc.bvXor a b)) := do
  let w ← BvNorm.width? a
  let n := StaticProc.bvXor a b
  let m := StaticProc.bvXor b a
  let p := StaticProc.bvXorComm a b w
  letI : Decidable (p.Ok n m) := by dsimp [p, StaticProc.Ok]; infer_instance
  if h : p.Ok n m then some ⟨m, .static p h (.refl m)⟩ else none

private def xorSolve (a b c : Node) :
    Option (Rw (eqNode (StaticProc.bvXor a b) c)) := do
  let w ← BvNorm.width? a
  let p := StaticProc.bvXorSolve a b c w
  let m := StaticProc.bvXorEquation a b c
  letI : Decidable (p.Ok mkTrue m) := by dsimp [p, StaticProc.Ok]; infer_instance
  if h : p.Ok mkTrue m then
    some ⟨eqNode a (StaticProc.bvXor c b), .ofEq (.static p h (.refl m)) (.refl _)⟩
  else none

private def notSolve (a b : Node) : Option (Rw (eqNode (mkNode .BITVECTOR_NOT #[a]) b)) := do
  let m := eqNode a (mkNode .BITVECTOR_NOT #[b])
  let r ← byTemplateRev .bvEqNotSolve [a, b] mkTrue
  if h : r.1 = eqNode (eqNode (mkNode .BITVECTOR_NOT #[a]) b) m then
    some ⟨m, .ofEq (h ▸ r.2) (.refl _)⟩
  else none

private def addSolve (v : Node) (cs : Array Node) (b : Node) :
    Option (Rw (eqNode (mkNode .BITVECTOR_ADD cs) b)) := do
  if cs.size < 2 then return ← none
  let i ← cs.findIdx? fun c => c.vars.contains v
  let a ← cs[i]?
  let w ← BvNorm.width? a
  let before := cs.toList.take i
  let after := cs.toList.drop (i + 1)
  let n := eqNode (mkNode .BITVECTOR_ADD cs) b
  let m := BvAddSolve.rhs w before a after b
  let p := SemProc.bvAddSolve w before a after b
  if h : p.check n m = true then
    some ⟨m, .semantic p (SemProc.check_ok h) (.refl m)⟩
  else none

private def scaleSolve (s : BvScaleSolve.Scale) (w : Nat) (x r : Node) :
    Option (Rw (eqNode (s.lhsTerm w x) r)) :=
  let n := eqNode (s.lhsTerm w x) r
  let m := eqNode x (s.inverse.lhsTerm w r)
  let p := SemProc.bvScaleSolve s w x r
  if h : p.check n m = true then some ⟨m, .semantic p (SemProc.check_ok h) (.refl m)⟩ else none

private def mulSolve (a r : Node) : Option (Rw (eqNode a r)) := do
  let .app (.kind .BITVECTOR_MULT) #[l, u] := a | none
  let (x, k, first) := if l.isConst then (u, l, true) else (l, u, false)
  let .const (.bitVector w c) := k | none
  if c % 2 != 1 || w <= 0 || w >= 4294967296 then none else
    let s := BvScaleSolve.Scale.mul c (BvScaleSolve.inverseCandidate w.toNat c) first
    if h : a = s.lhsTerm w.toNat x then
      (h ▸ scaleSolve s w.toNat x r)
    else none

/-- Solve through a path of inverses on the left. Only operators with a
certified equality inversion are traversed. A skolem is a leaf. -/
private partial def solveLeft (v : Node) (n : Node) : Option (Rw n) :=
  match n with
  | .app (.kind .EQUAL) #[a, b] =>
    if a == v then some (Rw.id (eqNode a b)) else
    match a with
    | .app (.kind .BITVECTOR_NOT) #[x] =>
      (notSolve x b).bind (·.next? (solveLeft v))
    | .app (.kind .BITVECTOR_NEG) #[x] => do
      let w ← BvNorm.width? x
      (scaleSolve .neg w x b).bind (·.next? (solveLeft v))
    | .app (.kind .BITVECTOR_ADD) cs =>
      (addSolve v cs b).bind (·.next? (solveLeft v))
    | .app (.kind .BITVECTOR_MULT) cs =>
      (mulSolve (mkNode .BITVECTOR_MULT cs) b).bind (·.next? (solveLeft v))
    | .app (.kind .BITVECTOR_XOR) #[x, y] =>
      if x.vars.contains v then (xorSolve x y b).bind (·.next? (solveLeft v))
      else if y.vars.contains v then do
        let r ← Rw.congrArg (eqNode (StaticProc.bvXor x y) b) 0 fun u =>
          if h : u = StaticProc.bvXor x y then (h ▸ xorComm x y) else none
        r.next? fun u =>
          if h : u = eqNode (StaticProc.bvXor y x) b then
            (h ▸ (xorSolve y x b).bind (·.next? (solveLeft v)))
          else none
      else none
    | _ => none
  | _ => none

/-- Find a solved equation `(= v t)`. The variable must occur on just one
side, and must disappear from the solution, including from skolem arguments. -/
def solve (v n : Node) : Option (Rw n) := do
  let .app (.kind .EQUAL) #[a, b] := n | none
  let aHas := a.vars.contains v
  let bHas := b.vars.contains v
  if aHas == bHas then none else
    let r ← if aHas then solveLeft v n
      else (byRule "eq-symm" n).bind (·.next? (solveLeft v))
    let #[x, t] := r.1.getChildren | none
    if x == v && !t.vars.contains v && x.typeHint == t.typeHint then some r else none

end Telos.BvInvert
