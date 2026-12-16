import Telos.Preprocess.Passes.NonClausalSimp
import Telos.Rewriter.Rewrite
import Telos.Core.Proof.Emit

/-! Check the kind of certificate built during rewriting, then independently
replay the exported CPC steps. -/

namespace TelosTests.NodeRewrites

open Telos Node

private def replay {n : Node} (r : Rw n) (expected : Node) : Bool := Id.run do
  let .ok steps := Proof.emitProof r | return false
  return r.1 == expected && decide (ProvesEq ((Proof.toCmds steps).foldr .cons .nil) n r.1)

private def int (i : Int) : Node := .const (.integer i)
private def x : Node := .var "x" .integer
private def y : Node := mkNode .ADD #[x, int 1]
private def arr : Node := .var "a" (.array .integer .integer)
private def store (a i v : Node) := mkNode .STORE #[a, i, v]
private def select (a i : Node) := mkNode .SELECT #[a, i]

-- The index disequality has its own proof by arithmetic normalization.
#guard Id.run do
  let n := select (store arr x (int 2)) y
  let r := ArraysRewriter.selectOverStore (fun e => rewriteCert e) n
  let .prem .arrayReadOverWrite2 .. := r.2 | return false
  return replay r (select arr y)

#guard Id.run do
  let (i, j) := if x.lt y then (x, y) else (y, x)
  let n := store (store arr j (int 2)) i (int 3)
  let r := ArraysRewriter.rewriteStore (fun e => rewriteCert e) false n
  let .prem .arrayStoreSwap .. := r.cert | return false
  return replay (n := n) ⟨r.node, r.cert⟩ (store (store arr i (int 3)) j (int 2))

private def solved (l a b : Node) : Bool := Id.run do
  let some r := Preprocess.solvedEq l a b | return false
  let .static (.template ..) .. := r.2 | return false
  return replay r (eqNode a b)

private def p : Node := .var "p" .boolean
private def q : Node := .var "q" .boolean

#guard solved (eqNode y x) x y
#guard solved p p mkTrue
#guard solved (notNode p) p mkFalse
#guard solved (notNode (eqNode p q)) p (notNode q)
#guard solved (notNode (eqNode p q)) q (notNode p)

private def evals (n v : Node) : Bool := Id.run do
  let some r := byEvaluate n | return false
  let .static .evalConst .. := r.2 | return false
  return replay r v

private def half : Node := .const (.rational (mkRat (-3) 2))
#guard evals (mkNode .TO_INTEGER #[half]) (int (-2))
#guard evals (mkNode .IS_INTEGER #[half]) mkFalse
#guard evals (mkNode .IS_INTEGER #[.const (.rational 2)]) mkTrue
#guard evals (mkNode .NEG #[half]) (.const (.rational (mkRat 3 2)))
#guard evals (mkNode .NEG #[int 5]) (int (-5))
#guard evals (mkNode .INTS_DIVISION_TOTAL #[int (-7), int 3]) (int (-3))
#guard evals (mkNode .INTS_MODULUS_TOTAL #[int (-7), int 3]) (int 2)
#guard evals (mkNode .INTS_DIVISION_TOTAL #[int 7, int 0]) (int 0)
#guard evals (mkNode .INTS_MODULUS_TOTAL #[int 7, int 0]) (int 7)

-- Negative fractional bounds round up, and a fractional equality is impossible.
private def realX : Node := mkNode .TO_REAL #[x]
#guard Id.run do
  let n := mkNode .GEQ #[realX, half]
  let some r := byRule "arith-int-geq-tighten" n | return false
  let .prem .arithIntGeqTighten .. := r.2 | return false
  return replay r (mkNode .GEQ #[x, int (-1)])

#guard Id.run do
  let some r := byRule "arith-int-eq-conflict" (eqNode realX half) | return false
  let .prem .arithIntEqConflict .. := r.2 | return false
  return replay r mkFalse

#guard (byRule "arith-int-eq-conflict" (eqNode realX (.const (.rational 1)))).isNone

#guard Id.run do
  let n := mkNode .DIVISION #[realX, mkNode .TO_REAL #[int 2]]
  let some r := Arith.rewriteDivToReal n | return false
  let .static (.template .arithDivIntToReal _ true) .. := r.2 | return false
  return replay r (mkNode .DIVISION #[x, int 2])

private def bits : Node := .const (.bitVector 4 15)
private def symBits : Node := mkIndexedNode .INT_TO_BITVECTOR #[4] #[int (-1)]

#guard evals (eqNode bits (.const (.bitVector 4 0))) mkFalse
#guard (toSymbolic (.const (.bitVector 4 0)) symBits).isNone
#guard Id.run do
  let some r := toSymbolic bits symBits | return false
  let .static .evalConstRev .. := r.2 | return false
  let t := foldIntToBv symBits
  let .static .evalConst .. := t.2 | return false
  return replay r symBits && replay t bits

private def bv (w v : Int) : Node := .const (.bitVector w v)
private def cat (cs : Array Node) : Node := mkNode .BITVECTOR_CONCAT cs
private def extract (hi lo : Int) (a : Node) := mkIndexedNode .BITVECTOR_EXTRACT #[hi, lo] #[a]

#guard evals (extract 5 2 (bv 8 172)) (bv 4 11)
#guard evals (extract 3 3 (bv 4 8)) (bv 1 1)
#guard evals (mkNode .BITVECTOR_NOT #[bv 4 5]) (bv 4 10)
#guard evals (mkNode .BITVECTOR_NEG #[bv 4 5]) (bv 4 11)
#guard evals (mkNode .BITVECTOR_NEG #[bv 4 0]) (bv 4 0)
#guard evals (mkNode .BITVECTOR_ULT #[bv 4 7, bv 4 8]) mkTrue
#guard evals (iteNode mkFalse (bv 2 1) (bv 2 0)) (bv 2 0)
#guard evals (cat #[bv 3 5, bv 2 1, bv 3 7]) (bv 8 175)
#guard evals (cat #[bv 0 0, bv 3 5]) (bv 3 5)

-- Reject malformed slices and comparisons even when a value can be computed.
#guard (RuleSpec.evalStatic (extract 4 0 bits)).isNone
#guard (RuleSpec.evalStatic (extract 0 1 bits)).isNone
#guard (RuleSpec.evalStatic (extract 3 (-1) bits)).isNone
#guard (RuleSpec.evalStatic (mkNode .BITVECTOR_ULT #[bv 4 0, bv 3 2])).isNone
#guard (RuleSpec.evalStatic (cat #[bv 2 4, bv 2 0])).isNone

private def word : Node := .var "word" (.bitVector 8)
#guard (BvRewriter.concatConstants (cat #[bits, word, bits])).isNone
#guard Id.run do
  let n := cat #[bv 2 3, bv 2 0, word, bv 1 0, bv 1 1, bv 2 0, word, bv 3 3, bv 2 1]
  let some r := BvRewriter.concatConstants n | return false
  let .static .aci _ (.congrArg ..) := r.2 | return false
  return replay r (cat #[bv 4 12, word, bv 4 4, word, bv 5 13])

#guard Id.run do
  let n := cat #[bv 4 12, bv 2 2]
  let some r := BvRewriter.concatConstants n | return false
  let .static .evalConst .. := r.2 | return false
  return replay r (bv 6 50)

-- A constant slice of a symbolic literal is evaluated under the equality.
#guard Id.run do
  let n := eqNode (extract 2 1 symBits) (bv 2 3)
  let some r := RuleSpec.evalStatic n | return false
  return replay r mkTrue

-- A template with fixed literals may expand literals, apply the template
-- and fold the result again. No part should require a dynamic CPC step.
private def staticSteps {n m : Node} : Certified n m → Bool
  | .refl _ => true
  | .static _ _ rest => staticSteps rest
  | .congrArg _ _ _ _ _ child rest => staticSteps child && staticSteps rest
  | _ => false

private def fixedLiteral (name : String) (n expected : Node) : Bool := Id.run do
  let some r := byRule name n | return false
  return staticSteps r.2 && replay r expected

private def bit : Node := .var "bit" (.bitVector 1)
private def zero := bv 1 0
private def one := bv 1 1
private def bvIte (c t e : Node) := mkNode .BITVECTOR_ITE #[c, t, e]

#guard fixedLiteral "bv-ite-const-cond-1" (bvIte one word (bv 8 0)) word
#guard fixedLiteral "bv-ite-const-cond-2" (bvIte zero word (bv 8 0)) (bv 8 0)
#guard fixedLiteral "bv-ite-const-children-1" (bvIte bit zero one) (mkNode .BITVECTOR_NOT #[bit])
#guard fixedLiteral "bv-ite-const-children-2" (bvIte bit one zero) bit
#guard fixedLiteral "bv-ite-width-one" (iteNode (eqNode bit one) one zero) bit
#guard fixedLiteral "bv-ite-width-one-not" (iteNode (eqNode bit zero) one zero) (mkNode .BITVECTOR_NOT #[bit])
#guard fixedLiteral "bv-comp-eliminate" (mkNode .BITVECTOR_COMP #[word, bv 8 1])
  (iteNode (eqNode word (bv 8 1)) one zero)
#guard (byRule "bv-ite-const-cond-1" (bvIte (bv 2 1) word word)).isNone

end TelosTests.NodeRewrites
