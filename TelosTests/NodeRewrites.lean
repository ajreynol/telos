import TelosTests.ProofCheck
import Telos.Preprocess.Theory.BVStaticRewrite
import Telos.Preprocess.Theory.StringsStaticRewrite
import Telos.Preprocess.Passes.NonClausalSimp
import Telos.Preprocess.Passes.StaticLearning
import Telos.Preprocess.Passes.TheoryPreprocess
import Telos.Preprocess.ProofExt
import Telos.Rewriter.Rewrite

/-! Check the kind of certificate built during rewriting, then independently
replay the exported CPC steps. -/

namespace TelosTests.NodeRewrites

open Telos Node

private def replay {n : Node} (r : Rw n) (expected : Node) : Bool := Id.run do
  let .ok steps := Proof.emitProof r | return false
  return r.1 == expected && Proof.nodeArgs steps && Proof.proves steps n r.1

/-- Ask the reference checker about the exact equation independently of
the strategy. This oracle cannot supply a rewrite certificate. -/
private def accepts (r : Eo.CRule) (n m : Node) : Bool :=
  decide (ProvesEq (.cons (.step r (.cons (eqFormula n m) .nil) .nil) .nil) n m)

private def int (i : Int) : Node := .const (.integer i)
private def x : Node := .var "x" .integer
private def y : Node := mkNode .ADD #[x, int 1]
private def arr : Node := .var "a" (.array .integer .integer)
private def store (a i v : Node) := mkNode .STORE #[a, i, v]
private def select (a i : Node) := mkNode .SELECT #[a, i]

-- A checker-acceptable equation alone cannot certify a rewrite.
#guard Id.run do
  let n := mkNode .ADD #[x, int 0]
  let some r := Arith.normalizeTerm n | return false
  return accepts .arith_poly_norm n x && (checkBy .arith_poly_norm n x).isNone && replay r x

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

-- The literal solver must retain the rewrite that removes an integral cast.
#guard Id.run do
  let l := eqNode (Arith.toReal x) (.const (.rational 0))
  let some (a, b, r) := Preprocess.solveLit false l | return false
  return a == x && b == int 0 && replay r (eqNode a b)

-- Chaining two substitutions requires earlier justifications, matching
-- endpoints, and access to every premise from the claimed position.
private def chained (mid : Node) (pos i : Nat) : Bool :=
  let plan : TriPlan := ⟨#[], #[⟨x, x, 1, .refl⟩, ⟨mid, mid, 2, .refl⟩,
    ⟨x, mid, pos, .trans 0 i⟩], #[], #[], #[]⟩
  plan.justOk 2

#guard chained x 1 1
#guard !chained y 1 1
#guard !chained x 2 1
#guard !chained x 1 2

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
#guard evals (mkNode .INTS_DIVISION #[int (-7), int 3]) (int (-3))
#guard (RuleSpec.evalStatic (mkNode .INTS_DIVISION #[int 7, int 0])).isNone
#guard evals (mkNode .MULT #[int 2, int (-3), int 4]) (int (-24))
#guard evals (mkNode .INTS_LOG2 #[int (-1)]) (int 0)
#guard evals (mkNode .INTS_LOG2 #[int 0]) (int 0)
#guard evals (mkNode .INTS_LOG2 #[int 15]) (int 3)
#guard evals (mkNode .INTS_ISPOW2 #[int (-2)]) mkFalse
#guard evals (mkNode .INTS_ISPOW2 #[int 0]) mkFalse
#guard evals (mkNode .INTS_ISPOW2 #[int 1]) mkTrue
#guard evals (mkNode .INTS_ISPOW2 #[int 3]) mkFalse
#guard evals (mkNode .INTS_ISPOW2 #[int 256]) mkTrue

private def lit (s : String) : Node := .const (.string (s.toList.map Char.toNat))

#guard evals (mkNode .STRING_PREFIX #[lit "", lit "x"]) mkTrue
#guard evals (mkNode .STRING_PREFIX #[lit "ax", lit "ab"]) mkFalse
#guard evals (mkNode .STRING_SUFFIX #[lit "ab", lit "b"]) mkFalse
#guard evals (mkNode .STRING_SUFFIX #[lit "β", lit "aβ"]) mkTrue
#guard evals (mkNode .STRING_REV #[lit ""]) (lit "")
#guard evals (mkNode .STRING_REV #[lit "aβc"]) (lit "cβa")
#guard evals (mkNode .STRING_LEQ #[lit "a", lit "aa"]) mkTrue
#guard evals (mkNode .STRING_LEQ #[lit "aa", lit "a"]) mkFalse
#guard evals (mkNode .STRING_LEQ #[lit "aβ", lit "aa"]) mkFalse
#guard evals (mkNode .STRING_STOI #[lit ""]) (int (-1))
#guard evals (mkNode .STRING_STOI #[lit "00a1"]) (int (-1))
#guard evals (mkNode .STRING_STOI #[lit "0001000"]) (int 1000)
#guard evals (mkNode .STRING_ITOS #[int (-2)]) (lit "")
#guard evals (mkNode .STRING_ITOS #[int 0]) (lit "0")
#guard evals (mkNode .STRING_ITOS #[int 10]) (lit "10")
#guard evals (mkNode .STRING_ITOS #[int 901234567890123456789]) (lit "901234567890123456789")
#guard evals (mkNode .STRING_REPLACE_ALL #[lit "aaa", lit "aa", lit "aba"]) (lit "abaa")
#guard evals (mkNode .STRING_REPLACE_ALL #[lit "ababa", lit "ab", lit ""]) (lit "a")
#guard evals (mkNode .STRING_REPLACE_ALL #[lit "abc", lit "", lit "x"]) (lit "abc")
#guard evals (mkNode .STRING_TO_LOWER #[lit "@AZ[azÉ"]) (lit "@az[azÉ")
#guard evals (mkNode .STRING_TO_UPPER #[lit "`az{AZé"]) (lit "`AZ{AZé")
#guard evals (mkNode .STRING_TO_UPPER #[lit ""]) (lit "")
#guard (byEvaluate (mkNode .STRING_TO_LOWER #[.const (.string [196608])])).isNone
#guard evals (mkNode .STRING_FROM_CODE #[int (-1)]) (lit "")
#guard evals (mkNode .STRING_FROM_CODE #[int 0]) (.const (.string [0]))
#guard evals (mkNode .STRING_FROM_CODE #[int 196607]) (.const (.string [196607]))
#guard evals (mkNode .STRING_FROM_CODE #[int 196608]) (lit "")
#guard evals (mkNode .STRING_UPDATE #[lit "abcd", int 1, lit "xy"]) (lit "axyd")
#guard evals (mkNode .STRING_UPDATE #[lit "abcd", int 3, lit "xy"]) (lit "abcx")
#guard evals (mkNode .STRING_UPDATE #[lit "abcd", int (-1), lit "xy"]) (lit "abcd")
#guard evals (mkNode .STRING_UPDATE #[lit "abcd", int 4, lit "xy"]) (lit "abcd")
#guard evals (mkNode .STRING_UPDATE #[lit "abcd", int 5, lit "xy"]) (lit "abcd")
#guard evals (mkNode .STRING_UPDATE #[lit "abcd", int 1, lit ""]) (lit "abcd")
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
private def checkExtract (n expected : Node) : Bool := Id.run do
  let some r := BvRewriter.extractConcat n | return false
  let .ok steps := Proof.emitProof r rewriterExt | return false
  return r.1 == expected && Proof.nodeArgs steps && Proof.proves steps n expected

-- At the exact width boundary the result needs both operands. A slice
-- wholly inside a nested operand must leave that operand intact.
#guard checkExtract (extract 8 6 (cat #[word, word]))
  (cat #[extract 0 0 word, extract 7 6 word])
#guard checkExtract (extract 7 1 (cat #[word, word, cat #[word, word]]))
  (extract 7 1 (cat #[word, word]))
#guard checkExtract (extract 19 4 (cat #[word, word, word]))
  (cat #[extract 3 0 word, extract 7 0 word, extract 7 4 word])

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

-- Check every step, including both sides of each premise. Even when a
-- template expands literals and folds them again, no CPC replay is needed.
private def staticSteps {n m : Node} : Certified n m → Bool
  | .refl _ => true
  | .static _ _ rest => staticSteps rest
  | .semantic .entail _ rest | .semantic .staticLearn _ rest
  | .semantic .distinctElim _ rest => staticSteps rest
  | .symm _ child rest | .ofEq child rest => staticSteps child && staticSteps rest
  | .setNe _ _ _ child rest | .seqNe _ _ _ child rest => staticSteps child && staticSteps rest
  | .arithSum _ _ l r rest => staticSteps l && staticSteps r && staticSteps rest
  | .indexofStrip _ _ e a b p rest =>
    staticSteps e && staticSteps a && staticSteps b && staticSteps p && staticSteps rest
  | .congrArg _ _ _ _ _ child rest => staticSteps child && staticSteps rest
  | @Certified.congr _ cs _ _ _ _ _ children rest =>
    (List.finRange cs.size).all (fun i => staticSteps (children i i.isLt)) && staticSteps rest
  | .numericList c _ ps rest =>
    (List.finRange c.premises.length).all (fun i => staticSteps (ps i i.isLt)) && staticSteps rest
  | .prem _ _ ps _ ca cb rest =>
    (List.finRange ps.length).all (fun i => staticSteps (ca i i.isLt) && staticSteps (cb i i.isLt)) &&
      staticSteps rest
  | _ => false

private def staticRule (name : String) (n expected : Node) : Bool := Id.run do
  let some r := byRule name n | return false
  return staticSteps r.2 && replay r expected

-- The lists before and after the selected operand may each be empty.
section
open NumericList (modTotal ult)

private def modulus (n : Node) := modTotal n (int 3)
#guard staticRule "arith-mod-over-mod" (modulus (mkNode .ADD #[modulus y, x]))
  (modulus (mkNode .ADD #[y, x]))
#guard staticRule "arith-mod-over-mod" (modulus (mkNode .ADD #[x, modulus y, int 2]))
  (modulus (mkNode .ADD #[x, y, int 2]))
#guard staticRule "arith-mod-over-mod-mult" (modulus (mkNode .MULT #[y, modulus x]))
  (modulus (mkNode .MULT #[y, x]))
#guard staticRule "arith-mod-over-mod-mult" (modulus (mkNode .MULT #[x, modulus y, int 2]))
  (modulus (mkNode .MULT #[x, y, int 2]))
#guard (byRule "arith-mod-over-mod" (modTotal (mkNode .ADD #[x, modTotal y (int 0)]) (int 0))).isNone
#guard (byRule "arith-mod-over-mod-mult" (modulus (mkNode .MULT #[x, modTotal y (int 4)]))).isNone

private def addWords (xs : Array Node) := mkNode .BITVECTOR_ADD xs
private def otherWord : Node := .var "v" (.bitVector 8)
private def ultLimit (b : Node) := andNode (notNode (eqNode b (bv 8 255))) (notNode (ult b word))
#guard staticRule "bv-ult-add-one" (ult word (addWords #[bv 8 1, otherWord])) (ultLimit otherWord)
#guard staticRule "bv-ult-add-one" (ult word (addWords #[otherWord, bv 8 1])) (ultLimit otherWord)
#guard staticRule "bv-ult-add-one" (ult word (addWords #[word, bv 8 1, otherWord]))
  (ultLimit (addWords #[word, otherWord]))
#guard (byRule "bv-ult-add-one" (ult word (addWords #[otherWord, bv 8 2]))).isNone
#guard (byRule "bv-ult-add-one" (ult word (addWords #[otherWord, bv 4 1]))).isNone

end

-- Check both the selected certificate and its exported CPC command.
private def distinctStep (cs : Array Node) (value : Bool) : Bool := Id.run do
  let n := mkNode .DISTINCT cs
  let some r := UfRewriter.rewriteDistinct n cs | return false
  let .static (.distinct b) _ (.refl _) := r.2 | return false
  return b == value && replay r (.const (.boolean value))

#guard distinctStep #[mkTrue, mkFalse] true
#guard distinctStep #[mkTrue, mkFalse, .var "b" .boolean] false
#guard distinctStep #[int 0, int (-1), int 42] true
#guard distinctStep #[.const (.rational (1/2)), .const (.rational (1/3))] true
#guard distinctStep #[.const (.string []), .const (.string [97])] true
#guard distinctStep #[bv 1 0, bv 1 1] true
#guard distinctStep #[bv 1 0, bv 1 1, .var "one" (.bitVector 1)] false
#guard distinctStep #[bv 2 0, bv 2 1, bv 2 2, bv 2 3] true
#guard distinctStep #[bv 2 0, bv 2 1, bv 2 2, bv 2 3, bv 2 0] false
#guard !DistinctCheck.tooMany 3 (.bitVector 4294967295)
#guard !DistinctCheck.tooMany 3 (.bitVector (-1))
#guard !DistinctCheck.check true (mkNode .DISTINCT #[int 1, int 2, int 1]) mkTrue
#guard !DistinctCheck.check true (mkNode .DISTINCT #[int 1, mkTrue]) mkTrue
#guard !DistinctCheck.check false (mkNode .DISTINCT #[mkTrue, mkFalse, int 1]) mkFalse
#guard !DistinctCheck.check true (mkNode .DISTINCT #[bv 2 1, bv 3 2]) mkTrue
#guard !DistinctCheck.check false (mkNode .DISTINCT #[bv 1 0, bv 1 1]) mkFalse
#guard !DistinctCheck.check true (mkNode .DISTINCT #[x, int 0]) mkTrue
#guard !DistinctCheck.check true (mkNode .DISTINCT #[int 0, int 1]) mkFalse
#guard Id.run do
  let cs := #[int 2, int 1, int 2]
  let some r := UfRewriter.rewriteDistinct (mkNode .DISTINCT cs) cs | return false
  let .semantic (.distinctDup ..) .. := r.2 | return false
  return replay r mkFalse

-- Nullary constructors clash pairwise. Repeated constructors still use the duplicate proof.
private def color (i : Nat) : Node :=
  let d := DtDecl.cons "Color" (.sum .unit (.sum .unit (.sum .unit .null))) .nil
  .app (.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype "Color" d) i))) #[]

#guard Id.run do
  let r := rewriteCert (mkNode .DISTINCT #[color 2, color 0, color 1])
  let .semantic .distinctElim .. := r.2 | return false
  return staticSteps r.2 && replay r mkTrue
#guard Id.run do
  let r := rewriteCert (mkNode .DISTINCT #[color 2, color 0, color 2])
  let .semantic (.distinctDup ..) .. := r.2 | return false
  return replay r mkFalse

-- Only equality allows scaling the two differences with opposite signs.
#guard Arith.relCoeffsOk .EQUAL (int 1) (int (-2))
#guard Arith.relCoeffsOk .LEQ half (.const (.rational (-2)))
#guard !Arith.relCoeffsOk .LT (int 1) (int (-2))
#guard !Arith.relCoeffsOk .GEQ half (.const (.rational 2))
#guard !Arith.relCoeffsOk .EQUAL (int 0) (int 1)
#guard !Arith.relCoeffsOk .GT half (.const (.rational 0))
#guard !Arith.relCoeffsOk .EQUAL (int 1) (.const (.rational 1))

-- Both sides of the arithmetic relation must agree after scaling.
#guard Id.run do
  let a := mkNode .GEQ #[y, int 3]
  let b := mkNode .GEQ #[x, int 2]
  let l := mkNode .SUB a.getChildren
  let r := mkNode .SUB b.getChildren
  let some s := Arith.polyNormRel a 1 1 l r b | return false
  let .static (.arithRel ..) .. := s.2 | return false
  return replay s b && (Arith.polyNormRel a 1 2 l r b).isNone

-- Proofs constructed from smaller node certificates should still replay
-- when emitted. Check negative cases before the generic rewriter runs.
#guard Id.run do
  let some r := BvRewriter.ultOnesLeft (mkNode .BITVECTOR_ULT #[bv 8 255, word]) | return false
  return staticSteps r.2 && replay r mkFalse
#guard (BvRewriter.ultOnesLeft (mkNode .BITVECTOR_ULT #[bv 8 254, word])).isNone
#guard (BvRewriter.ultOnesLeft (mkNode .BITVECTOR_ULT #[bv 4 15, word])).isNone

-- The matcher predicts the symbolic distinct result before CPC checks it.
#guard Id.run do
  let some spec := findRule? "bv-ult-ones" | return false
  let n := mkNode .BITVECTOR_ULT #[word, bv 8 255]
  let expected := mkNode .DISTINCT #[word, mkIndexedNode .INT_TO_BITVECTOR #[8] #[int 255]]
  let some rhs := spec.firstMatch n none (fun mt => spec.rhsNode mt.1) | return false
  let some r := spec.applyRaw n | return false
  return rhs == expected && replay r rhs
#guard Id.run do
  let some r := byRule "distinct-binary-elim" (mkNode .DISTINCT #[x, y]) | return false
  return replay r (notNode (eqNode x y))

private def str : Node := .var "str" .string
private def longer := mkNode .STRING_CONCAT #[str, .const (.string [97])]

#guard groundItemOk #[⟨longer, #[]⟩] 0
#guard longer.groundLocal && groundItemOk
  #[⟨str, #[]⟩, ⟨.const (.string [97]), #[]⟩, ⟨longer, #[0, 1]⟩] 2
#guard !groundItemOk #[⟨str, #[]⟩, ⟨longer, #[0, 0]⟩] 1
#guard groundItemOk #[⟨.const (.emptySet .integer), #[]⟩] 0
#guard groundItemOk #[⟨mkPurifySkolem x, #[]⟩] 0
#guard !groundItemOk #[⟨mkNode .STRING_CONCAT #[.boundVar "b" .string, str], #[]⟩] 0
#guard !groundItemOk #[⟨mkPurifySkolem (.boundVar "b" .integer), #[]⟩] 0

private def isLenUnify {n m : Node} : Certified n m → Bool
  | .lenUnify .. => true
  | _ => false

private def unifyLength (n expected : Node) : Bool := Id.run do
  let some r := Preprocess.strEqLenUnifyPrefix n | return false
  let .ok steps := Proof.emitProof r rewriterExt | return false
  return isLenUnify r.2 && r.1 == expected &&
    Proof.nodeArgs steps && Proof.proves steps n expected

private def u : Node := .var "u" .string
private def v : Node := .var "v" .string
private def uv := mkNode .STRING_CONCAT #[u, v]
private def middle := mkNode .STRING_CONCAT #[u, str, v]
private def substring := mkNode .STRING_SUBSTR #[str, int 0, int 1]
private def bothEmpty (main : Node) :=
  mkNode .AND #[main, eqNode u (lit ""), eqNode v (lit "")]

#guard unifyLength (eqNode str middle) (bothEmpty (eqNode str str))
#guard unifyLength (eqNode middle str) (bothEmpty (eqNode str str))
#guard unifyLength (eqNode (lit "") uv) (bothEmpty (eqNode (lit "") (lit "")))
#guard unifyLength (eqNode (mkNode .STRING_CONCAT #[str, u]) substring)
  (andNode (eqNode str substring) (eqNode u (lit "")))
#guard (Preprocess.strEqLenUnifyPrefix (eqNode str uv)).isNone
#guard (Preprocess.strEqLenUnifyPrefix (eqNode str longer)).isNone

section
open ArithBounds

private def scaleBy (k : Int) (a : Node) := mkNode .MULT #[int k, a]

-- Check the single CPC command for the proposed lower bound before
-- normalization can cancel the changed summands.
private def lowerStep (a b : Node) : Bool := Id.run do
  let n := ArithEntail.geqZero a
  let m := ArithEntail.geqZero b
  let some r := checkBy .arith_string_pred_safe_approx n m | return false
  let .static (.arithString true) _ (.refl _) := r.2 | return false
  return replay r m

private def upperStep (a b : Node) :=
  lowerStep (add b (scaleBy (-1) a)) (add b (scaleBy (-1) b))

private def rejectedBound (a b : Node) :=
  (checkBy .arith_string_pred_safe_approx (ArithEntail.geqZero a) (ArithEntail.geqZero b)).isNone

private def sliceLen (i c : Node) := len (mkNode .STRING_SUBSTR #[str, i, c])
private def replaceLen (r : Node) := len (mkNode .STRING_REPLACE #[str, u, r])
private def digits (i : Node) := len (mkNode .STRING_ITOS #[i])
private def index (t : Node) := mkNode .STRING_INDEXOF #[str, t, x]

#guard upperStep (sliceLen x (int 1)) (int 1)
#guard upperStep (sliceLen x (int 1)) (len str)
#guard upperStep (sliceLen (int 0) (int 1)) (sub (len str) (int 0))
-- The count must be distinguishable from the other proposed upper bounds.
private def boundCount := Node.boundVar "k" .integer
#guard upperStep (sliceLen x boundCount) (len str)
#guard upperStep (sliceLen (int 0) boundCount) (sub (len str) (int 0))
#guard boundCount.eoNe (.boundVar "j" .integer)
#guard !boundCount.eoNe boundCount
#guard Id.run do
  let f := Node.boundVar "f" (.function .integer .integer)
  let c := Node.app (.node .APPLY_UF f) #[x]
  return upperStep (sliceLen x c) (len str)
#guard lowerStep (sliceLen (int 0) (len str)) (len str)
#guard lowerStep (sliceLen (int 0) (add (len str) (int 1))) (sub (len str) (int 0))
#guard lowerStep (replaceLen str) (len str)
#guard lowerStep (replaceLen u) (len str)
#guard upperStep (replaceLen u) (len str)
#guard upperStep (replaceLen v) (add (len str) (len v))
#guard lowerStep (add (len u) (replaceLen v)) (add (len u) (sub (len str) (len u)))
#guard upperStep (digits (len str)) (add (len str) (int 1))
#guard upperStep (digits (int 2)) (int 2)
#guard lowerStep (digits (int 0)) (int 1)
#guard upperStep (index u) (len str)
#guard upperStep (index str) (sub (len str) (len str))
#guard lowerStep (add (int 1) (index u)) (add (int 1) (int (-1)))
#guard lowerStep (mkNode .ADD #[int 3, scaleBy 2 (mkNode .STRING_STOI #[str]), len v])
  (mkNode .ADD #[int 3, scaleBy 2 (int (-1)), len v])
#guard rejectedBound (sliceLen x (int 1)) (int 1)
#guard rejectedBound (add (int 1) (index u)) (add (int 1) (len str))
#guard rejectedBound (index u) (int (-1))
#guard rejectedBound (add (int 1) (scaleBy (-2) (len substring))) (add (int 1) (scaleBy (-1) (int 1)))
#guard rejectedBound (mkNode .STRING_STOI #[x]) (int 0)
#guard rejectedBound (add (int 1) (index u)) (int 0)

#guard Id.run do
  let product := mkNode .MULT #[len str, len u]
  let n := ArithEntail.geqZero (sub (add x product) x)
  let some r := checkBy .arith_string_pred_entail n mkTrue | return false
  let .static (.arithString false) _ (.refl _) := r.2 | return false
  return replay r mkTrue
#guard (checkBy .arith_string_pred_entail (ArithEntail.geqZero (sub (len str) (len u))) mkTrue).isNone

end

private def unitsLength (s : Node) (k : Int) : Bool := Id.run do
  let some r := seqLengthStatic (StringsRewriter.len s) | return false
  return staticSteps r.2 && replay r (int k)

private def singleton := mkNode .SEQ_UNIT #[x]
#guard unitsLength (.const (.emptySeq .integer)) 0
#guard unitsLength singleton 1
#guard unitsLength (mkNode .STRING_CONCAT #[singleton, singleton, singleton]) 3
#guard !unitsLength (mkNode .STRING_CONCAT #[singleton, str]) 2
#guard staticRule "str-contains-emp"
  (mkNode .STRING_CONTAINS #[.var "xs" (.sequence .integer), .const (.emptySeq .integer)]) mkTrue
#guard (byRule "str-contains-emp" (mkNode .STRING_CONTAINS #[singleton, singleton])).isNone

private def unitOf (a : Node) := mkNode .SEQ_UNIT #[a]
private def seqOf (xs : Array Node) := mkNode .STRING_CONCAT (xs.map unitOf)
private def trySeqNe (a b : Node) :=
  StringsRewriter.seqValuesDistinct (fun t => rewriteCert t) (eqNode a b)
private def seqNe (a b : Node) : Bool := Id.run do
  let some r := trySeqNe a b | return false
  let .seqNe .. := r.2 | return false
  return staticSteps r.2 && replay r mkFalse

#guard seqNe (.const (.emptySeq .integer)) (unitOf (int 1))
#guard seqNe (unitOf mkTrue) (.const (.emptySeq .boolean))
#guard seqNe (unitOf (int 1)) (unitOf (int 2))
#guard seqNe (unitOf (lit "a")) (unitOf (lit "b"))
#guard seqNe (unitOf bits) (unitOf (bv 4 0))
#guard seqNe (unitOf (int 1)) (seqOf #[int 1, int 2])
#guard seqNe (seqOf #[int 1, int 2, int 3]) (seqOf #[int 1, int 2])
#guard seqNe (seqOf #[int 1, int 2, int 3]) (seqOf #[int 1, int 2, int 4])
#guard seqNe (seqOf #[mkTrue, mkFalse]) (seqOf #[mkFalse, mkTrue])
#guard (trySeqNe (seqOf #[int 1, int 2]) (seqOf #[int 1, int 2])).isNone
#guard (trySeqNe singleton (unitOf (int 2))).isNone
#guard (trySeqNe (unitOf (int 1)) (unitOf mkTrue)).isNone
#guard (trySeqNe (seqOf #[int 1]) (unitOf (int 2))).isNone
#guard (trySeqNe (seqOf #[int 1, int 2]) (mkNode .STRING_CONCAT #[unitOf (int 1), singleton])).isNone

private def strip : IndexofStrip :=
  ⟨str, .const (.string [98, 99]), .const (.string [99]),
    mkNode .ADD #[StringsRewriter.len str, int 1], int 1⟩

private def strips (c : IndexofStrip) : Bool := Id.run do
  let some r := StringsRewriter.indexofStrip (fun t => rewriteCert t) c c.lhs | return false
  return staticSteps r.2 && replay r c.rhs

#guard strips strip
#guard Id.run do
  let s := Node.var "s" (.sequence .integer)
  let t := Node.var "t" (.sequence .integer)
  return strips ⟨s, t, t, StringsRewriter.len s, int 0⟩

-- The containment premise can itself use the generic rewriter.
#guard Id.run do
  let s := Node.var "s" (.sequence .integer)
  let u := mkNode .SEQ_UNIT #[x]
  let c : IndexofStrip := ⟨s, u, u, StringsRewriter.len s, int 0⟩
  let some r := StringsRewriter.indexofStrip (fun t => rewriteCert t) c c.lhs | return false
  return replay r c.rhs

private def cannotStrip (c : IndexofStrip) : Bool :=
  (StringsRewriter.indexofStrip (fun t => rewriteCert t) c c.lhs).isNone

#guard cannotStrip { strip with offset := int 0 }
#guard cannotStrip { strip with needle := .const (.string [98]) }
#guard cannotStrip { strip with needle := int 1 }

#guard staticRule "re-all-elim" (mkNode .REGEXP_ALL #[]) StringsRewriter.reAllStar
#guard staticRule "re-star-none" (mkNode .REGEXP_STAR #[StringsRewriter.reNone]) StringsRewriter.emptyRe
#guard staticRule "re-star-emp" (mkNode .REGEXP_STAR #[StringsRewriter.emptyRe]) StringsRewriter.emptyRe

private def digitStar := mkNode .REGEXP_STAR #[StringsRewriter.digRange]

-- A symbolic premise needs a proof. In particular, a residual expression
-- from CPC evaluation cannot act as its value.
#guard Id.run do
  let σ : Subst := #[some (.node str), some (.node StringsRewriter.reAllStar)]
  let expr := Pat.app .STRING_IN_REGEXP [.var 0, .var 1]
  let prem : Premise := { expr, value := .const (.boolean true) }
  if (expr.eval σ).isSome || !(bindPremise none σ prem).isEmpty then return false
  let [(_, some pf)] := bindPremise (some fun t _ => some (rewriteCert t)) σ prem | return false
  return pf.e == ReSigma.membership str StringsRewriter.reAllStar && replay ⟨pf.v, pf.proof⟩ mkTrue

#guard Id.run do
  let σ : Subst := #[some (.node (int 5)), none]
  let expr := Pat.app .SUB [.var 0, .const (.integer 2)]
  let prem : Premise := { expr, value := .var 1, symm := true }
  let [(out, none)] := bindPremise none σ prem | return false
  return out[1]? == some (some (.node (int 3)))

-- A stuck derivative prevents evaluation even when a sibling alone
-- would determine the answer. The general rewriter can still try other rules.
private def blockedEval (re : Node) : Bool :=
  let n := ReSigma.membership (lit "ab") re
  ReComposite.blocked n && [mkTrue, mkFalse].all fun v =>
    (checkBy .str_in_re_eval n v).isNone && !(accepts .str_in_re_eval n v)

#guard blockedEval (ReConcat.literal str)
#guard blockedEval (mkNode .REGEXP_INTER #[StringsRewriter.digRange, ReConcat.literal str, digitStar])
#guard blockedEval (mkNode .REGEXP_UNION #[StringsRewriter.reAllStar, .var "r" .regExp])
#guard blockedEval (mkNode .REGEXP_INTER #[.boundVar "r" .regExp, StringsRewriter.reNone])
#guard blockedEval (ReConcat.literal (.boundVar "s" .string))
#guard !(ReComposite.blocked (ReSigma.membership (lit "") (ReConcat.literal str)))
#guard blockedEval (mkNode .REGEXP_COMPLEMENT #[mkNode .REGEXP_STAR #[ReConcat.literal str]])
#guard blockedEval (mkNode .REGEXP_UNION #[StringsRewriter.digRange,
  mkNode .REGEXP_INTER #[StringsRewriter.reNone, ReConcat.literal str]])
#guard !(ReComposite.blocked (ReSigma.membership (lit "ab")
  (mkNode .REGEXP_INTER #[ReConcat.literal (lit "ab"), StringsRewriter.digRange])))
#guard blockedEval (mkNode .REGEXP_CONCAT #[ReConcat.literal str, StringsRewriter.digRange])
#guard blockedEval (mkNode .REGEXP_CONCAT #[digitStar, StringsRewriter.reAllStar, ReConcat.literal str])
#guard blockedEval (mkNode .REGEXP_COMPLEMENT #[mkNode .REGEXP_CONCAT #[digitStar, ReConcat.literal str]])

-- A failed first component can settle concatenation without deriving the suffix.
#guard Id.run do
  let re := mkNode .REGEXP_CONCAT #[ReConcat.literal (lit "b"), ReConcat.literal str]
  let n := ReSigma.membership (lit "a") re
  let some r := checkBy .str_in_re_eval n mkFalse | return false
  return !ReComposite.blocked n && staticSteps r.2 && replay r mkFalse

-- CPC takes a list argument for the operands after the first two.
-- The second membership drops a singleton wrapper and preserves longer tails.
open StringsRewriter ReSigma in
#guard staticRule "str-in-re-union-elim" (membership str (mkNode .REGEXP_UNION #[digRange, digitStar]))
  (mkNode .OR #[membership str digRange, membership str digitStar])
open StringsRewriter ReSigma in
#guard staticRule "str-in-re-inter-elim" (membership str (mkNode .REGEXP_INTER #[digitStar, digRange]))
  (mkNode .AND #[membership str digitStar, membership str digRange])
open StringsRewriter ReSigma in
#guard staticRule "str-in-re-union-elim"
  (membership str (mkNode .REGEXP_UNION #[digRange, digitStar, emptyRe, reNone]))
  (mkNode .OR #[membership str digRange, membership str (mkNode .REGEXP_UNION #[digitStar, emptyRe, reNone])])
open StringsRewriter ReSigma in
#guard staticRule "str-in-re-inter-elim" (membership str (mkNode .REGEXP_INTER #[digitStar, digRange, emptyRe]))
  (mkNode .AND #[membership str digitStar, membership str (mkNode .REGEXP_INTER #[digRange, emptyRe])])
#guard (byRule "str-in-re-union-elim" (ReSigma.membership str (mkNode .REGEXP_UNION #[digitStar]))).isNone
#guard (byRule "str-in-re-inter-elim" (ReSigma.membership str (mkNode .REGEXP_INTER #[digitStar, digitStar, x]))).isNone
#guard (byRule "str-in-re-union-elim" (ReSigma.membership x (mkNode .REGEXP_UNION #[digitStar, digitStar]))).isNone

private def reElim (inter : Bool) (cs : Array Node) :=
  StringsRewriter.byRuleE (fun t => rewriteCert t)
    (if inter then "re-inter-const-elim" else "re-union-const-elim")
    (mkNode (ReSplit.kind inter) cs)

private def reElimCert {n m : Node} : Certified n m → Bool
  | .reConstElim _ _ p rest => staticSteps p && staticSteps rest
  | _ => false

private def reElimStep (inter : Bool) (cs : Array Node) (expected : Node) : Bool := Id.run do
  let some r := reElim inter cs | return false
  return reElimCert r.2 && replay r expected

private def fiveRe := ReConsume.literal [53]
open StringsRewriter in
#guard reElimStep false #[fiveRe, digRange] digRange
open StringsRewriter in
#guard reElimStep true #[fiveRe, digRange] fiveRe
open StringsRewriter in
#guard reElimStep false #[fiveRe, digRange, emptyRe, digitStar]
  (mkNode .REGEXP_UNION #[digRange, emptyRe, digitStar])
open StringsRewriter in
#guard reElimStep true #[fiveRe, digRange, digitStar] (mkNode .REGEXP_INTER #[fiveRe, digitStar])
#guard (reElim false #[StringsRewriter.emptyRe, StringsRewriter.digRange]).isNone
#guard (reElim true #[fiveRe, StringsRewriter.digRange, x]).isNone
#guard (reElim false #[fiveRe]).isNone
#guard (byRule "re-union-const-elim" (mkNode .REGEXP_UNION #[fiveRe, digitStar])).isNone

-- Here the membership premise is about the entire intersection.
private def wholeInter (member : Bool) (cs : Array Node) :=
  StringsRewriter.byRuleE (fun t => rewriteCert t)
    (if member then "re-inter-cstring" else "re-inter-cstring-neg")
    (mkNode .REGEXP_INTER cs)

private def wholeInterStep (member : Bool) (cs : Array Node) (expected : Node) : Bool := Id.run do
  let some r := wholeInter member cs | return false
  return reElimCert r.2 && replay r expected

open StringsRewriter in
#guard wholeInterStep true #[fiveRe, digRange] fiveRe
open StringsRewriter in
#guard wholeInterStep true #[fiveRe, digRange, digitStar] fiveRe
open StringsRewriter in
#guard wholeInterStep false #[fiveRe, emptyRe] reNone
open StringsRewriter in
#guard wholeInterStep false #[fiveRe, digRange, emptyRe] reNone
#guard (wholeInter false #[fiveRe, StringsRewriter.digRange]).isNone
#guard (wholeInter true #[fiveRe, StringsRewriter.emptyRe]).isNone
#guard (wholeInter false #[fiveRe, StringsRewriter.emptyRe, x]).isNone

section
open StringsRewriter
open ReSigma (star allchar)

private def starUnion (xs : Array Node) := star (mkNode .REGEXP_UNION xs)

#guard staticRule "re-star-union-char" (starUnion #[fiveRe, allchar, digRange]) reAllStar
#guard staticRule "re-star-union-drop-emp" (starUnion #[emptyRe, digRange]) digitStar
#guard staticRule "re-star-union-drop-emp" (starUnion #[digRange, emptyRe]) digitStar
#guard staticRule "re-star-union-drop-emp" (starUnion #[fiveRe, emptyRe, digRange])
  (starUnion #[fiveRe, digRange])
#guard (byRule "re-star-union-char" (starUnion #[fiveRe, digRange])).isNone
#guard (byRule "re-star-union-char" (starUnion #[allchar, x])).isNone
#guard (byRule "re-star-union-drop-emp" (starUnion #[emptyRe])).isNone
#guard (byRule "re-star-union-drop-emp" (starUnion #[fiveRe, reNone])).isNone

private def conflictCert {n m : Node} : Certified n m → Bool
  | .reInterConflict _ _ p rest => staticSteps p && staticSteps rest
  | _ => false

private def tryConflict (xs : Array Node) :=
  byRule "re-inter-const-const-conflict" (mkNode .REGEXP_INTER xs)

private def conflictStep (xs : Array Node) : Bool := Id.run do
  let some r := tryConflict xs | return false
  return conflictCert r.2 && replay r reNone

#guard conflictStep #[emptyRe, fiveRe]
#guard conflictStep #[allchar, fiveRe, digRange, emptyRe, digitStar]
-- Equal singleton languages do not conflict. A later operand may still disagree.
#guard conflictStep #[fiveRe, fiveRe, emptyRe]
#guard (tryConflict #[fiveRe, digRange, fiveRe]).isNone
#guard (tryConflict #[fiveRe, x, emptyRe]).isNone

end

private def rev (x : Node) := mkNode .STRING_REV #[x]
private def concat (xs : Array Node) := mkNode .STRING_CONCAT xs

section
open StrConcat (substr indexOf contains)

private def seqEmptyCert {n m : Node} : Certified n m → Bool
  | .seqEmpty .. => true
  | _ => false

private def seqEmptyStep (name : String) (n expected : Node) : Bool := Id.run do
  let some r := StringsRewriter.byRuleE (fun t => rewriteCert t) name n | return false
  return seqEmptyCert r.2 && replay r expected

private def seqVar := Node.var "seq" (.sequence .integer)
private def nilInt := Node.const (.emptySeq .integer)

#guard seqEmptyStep "str-substr-empty-range" (substr seqVar x (int 0)) nilInt
#guard seqEmptyStep "str-substr-empty-start" (substr seqVar (StringsRewriter.len seqVar) y) nilInt
#guard seqEmptyStep "str-substr-empty-start-neg" (substr seqVar (int (-1)) x) nilInt
#guard seqEmptyStep "str-substr-substr-start-geq-len" (substr (substr seqVar x (int 2)) (int 3) y) nilInt
#guard seqEmptyStep "str-substr-char-start-eq-len" (substr (unitOf x) y y) nilInt
#guard seqEmptyStep "str-contains-char" (contains (unitOf x) seqVar)
  (orNode (eqNode nilInt seqVar) (eqNode (unitOf x) seqVar))
#guard seqEmptyStep "str-len-eq-zero-base" (eqNode (StringsRewriter.len seqVar) (int 0)) (eqNode seqVar nilInt)
#guard seqEmptyStep "str-indexof-self" (indexOf seqVar seqVar x) (indexOf nilInt nilInt x)
#guard (byRule "str-substr-empty-range" (substr seqVar x (int 1))).isNone
#guard (byRule "str-substr-empty-start-neg" (substr seqVar (int 0) x)).isNone
#guard (byRule "str-contains-char" (contains (unitOf x) (unitOf mkTrue))).isNone

private def seqEvalStep (n expected : Node) : Bool := Id.run do
  let some r := StringsRewriter.seqEval n | return false
  let .static .seqEval .. := r.2 | return false
  return replay r expected

private def oneTwoOne := seqOf #[int 1, int 2, int 1]
private def seqTail := concat #[unitOf x, seqVar]

-- Nested comparisons must distinguish an undecided prefix from a mismatch.
#guard SeqEval.compareValue? (.sequence .integer) nilInt (unitOf x) == some true
#guard SeqEval.compareValue? (.sequence .integer) (unitOf x) (seqOf #[x, y]) == some true
#guard SeqEval.compareValue? (.sequence .integer) (seqOf #[x, y]) (unitOf x) == some true
#guard SeqEval.compareValue? (.sequence .integer) (seqOf #[x, int 1]) (seqOf #[y, int 2]) == some true
#guard SeqEval.compareValue? (.sequence .integer) (seqOf #[x, int 1]) (seqOf #[y, int 1]) == some false
#guard SeqEval.compareValue? (.sequence .integer) seqTail (unitOf x) == some false
#guard SeqEval.compareValue? (.sequence .integer) seqTail nilInt == some true
#guard SeqEval.compareValue? (.sequence .integer) (concat #[seqVar, unitOf x]) nilInt == some false
#guard SeqEval.compareValue? (.sequence .integer) (rev seqVar) (unitOf x) == none
#guard SeqEval.compareValue? (.sequence .boolean) nilInt (unitOf mkTrue) == none
#guard seqEvalStep (contains (unitOf oneTwoOne) (unitOf (seqOf #[int 1, int 2]))) mkFalse
#guard seqEvalStep (contains (unitOf (seqOf #[unitOf x, nilInt]))
  (unitOf (seqOf #[unitOf x, unitOf y]))) mkFalse
#guard (StringsRewriter.seqEval (contains (unitOf (seqOf #[x, int 1]))
  (unitOf (seqOf #[y, int 1])))).isNone

#guard seqEvalStep (contains (unitOf (concat #[unitOf (int 1), seqVar]))
  (unitOf (concat #[unitOf (int 2), seqVar]))) mkFalse
#guard seqEvalStep (contains (unitOf seqTail) (unitOf nilInt)) mkFalse
#guard (StringsRewriter.seqEval (contains (unitOf seqTail) (unitOf (unitOf x)))).isNone

private def missingUnitCert {n m : Node} : Certified n m → Bool
  | .containsConcat _ _ (.static .seqMultiset ..) _ => true
  | _ => false

private def missingUnitStep (n : Node) : Bool := Id.run do
  let some r := checkBy .str_ctn_multiset_subset n mkFalse | return false
  return missingUnitCert r.2 && replay r mkFalse

#guard missingUnitStep (contains nilInt (concat #[unitOf x, seqVar]))
#guard missingUnitStep (contains nilInt (concat #[seqVar, unitOf x, seqVar]))
#guard missingUnitStep (contains nilInt (concat #[seqVar, unitOf x]))
#guard (checkBy .str_ctn_multiset_subset (contains nilInt seqTail) mkTrue).isNone

-- A unit may be symbolic. Skip a candidate only after proving a mismatch.
#guard seqEvalStep (contains oneTwoOne (seqOf #[int 2, int 1])) mkTrue
#guard seqEvalStep (contains oneTwoOne (seqOf #[int 1, int 1])) mkFalse
#guard seqEvalStep (contains nilInt nilInt) mkTrue
#guard seqEvalStep (contains (unitOf (unitOf (int 1))) (unitOf (unitOf (int 2)))) mkFalse
#guard seqEvalStep (contains (unitOf (unitOf (unitOf (int 1))))
  (unitOf (unitOf (unitOf (int 2))))) mkFalse
#guard (StringsRewriter.seqEval (contains (unitOf seqVar) (unitOf (unitOf x)))).isNone
#guard (StringsRewriter.seqEval (contains (unitOf (unitOf x)) (unitOf seqVar))).isNone
#guard seqEvalStep (mkNode .STRING_PREFIX #[unitOf x, seqOf #[x, y]]) mkTrue
#guard seqEvalStep (mkNode .STRING_SUFFIX #[unitOf y, seqOf #[x, y]]) mkTrue
#guard (StringsRewriter.seqEval (contains (seqOf #[x, int 1]) (unitOf (int 1)))).isNone
#guard (StringsRewriter.seqEval (contains (unitOf x) (unitOf mkTrue))).isNone
#guard seqEvalStep (indexOf oneTwoOne (unitOf (int 1)) (int 1)) (int 2)
#guard seqEvalStep (indexOf oneTwoOne nilInt (int 3)) (int 3)
#guard seqEvalStep (indexOf oneTwoOne nilInt (int 4)) (int (-1))
#guard seqEvalStep (indexOf oneTwoOne nilInt (int (-1))) (int (-1))

-- Extraction can stop before an unknown suffix. An invalid nth has no value.
#guard seqEvalStep (substr seqTail (int 0) (int 1)) (unitOf x)
#guard (StringsRewriter.seqEval (substr seqTail (int 0) (int 2))).isNone
#guard seqEvalStep (substr oneTwoOne (int 1) (int 20)) (seqOf #[int 2, int 1])
#guard seqEvalStep (substr oneTwoOne (int (-2)) (int 1)) nilInt
#guard seqEvalStep (mkNode .STRING_CHARAT #[oneTwoOne, int 3]) nilInt
#guard seqEvalStep (mkNode .SEQ_NTH #[seqOf #[x, y], int 1]) y
#guard (StringsRewriter.seqEval (mkNode .SEQ_NTH #[oneTwoOne, int 3])).isNone
#guard (StringsRewriter.seqEval (mkNode .SEQ_NTH #[oneTwoOne, int (-1)])).isNone
#guard seqEvalStep (rev (seqOf #[x, y])) (seqOf #[y, x])

-- Replace the first match or all non-overlapping matches. Keep the typed nil.
#guard seqEvalStep (mkNode .STRING_REPLACE #[oneTwoOne, unitOf (int 2), seqVar])
  (concat #[unitOf (int 1), seqVar, unitOf (int 1)])
#guard seqEvalStep (mkNode .STRING_REPLACE #[oneTwoOne, unitOf (int 4), nilInt]) oneTwoOne
#guard seqEvalStep (mkNode .STRING_REPLACE #[oneTwoOne, oneTwoOne, nilInt]) nilInt
#guard seqEvalStep (mkNode .STRING_REPLACE_ALL #[oneTwoOne, nilInt, seqVar]) oneTwoOne
#guard seqEvalStep (mkNode .STRING_REPLACE_ALL #[seqOf #[x, x, x], seqOf #[x, x], unitOf y])
  (seqOf #[y, x])

end

section
open StrConcat (stoi leq negOne changeCase nth update)

private def strConcatCert {n m : Node} : Certified n m → Bool
  | .strConcat c _ ps rest =>
    (List.finRange c.premises.length).all (fun i => staticSteps (ps i i.isLt)) && staticSteps rest
  | _ => false

private def strConcatStep (name : String) (n expected : Node) : Bool := Id.run do
  let some r := byRule name n | return false
  return strConcatCert r.2 && replay r expected

-- A two-piece conversion unwraps the tail. A longer tail remains a concatenation.
#guard strConcatStep "str-to-lower-concat" (changeCase true uv)
  (concat #[changeCase true u, changeCase true v])
#guard strConcatStep "str-to-upper-concat" (changeCase false (concat #[str, u, v]))
  (concat #[changeCase false str, changeCase false uv])
#guard (byRule "str-to-lower-concat" (changeCase true (seqOf #[x, y]))).isNone
#guard (byRule "str-to-upper-concat" (changeCase false (concat #[u, x]))).isNone
#guard (byRule "str-to-lower-concat" (changeCase true (concat #[u]))).isNone

-- Length uses the actual empty sequence for a datatype element sort.
#guard Id.run do
  let ty := TypeNode.sequence (.datatype "D" (.cons "D" (.sum .unit .null) .nil))
  let a := Node.var "a" ty
  let b := Node.var "b" ty
  let len := StringsRewriter.len
  return staticRule "str-len-concat-rec" (len (concat #[a, b])) (mkNode .ADD #[len a, len b]) &&
    staticRule "str-len-concat-rec" (len (concat #[a, b, a])) (mkNode .ADD #[len a, len (concat #[b, a])])
#guard (byRule "str-len-concat-rec" (StringsRewriter.len (concat #[singleton, unitOf mkTrue]))).isNone

-- Cancel exactly one common component. Keep the order of both remainders.
#guard strConcatStep "str-concat-unify" (eqNode (concat #[str, u, v]) (concat #[str, v])) (eqNode uv v)
#guard strConcatStep "str-concat-unify-rev" (eqNode (concat #[u, str]) (concat #[u, v, str])) (eqNode u uv)
#guard strConcatStep "str-concat-unify-base" (eqNode str (concat #[str, u, v])) (eqNode (lit "") uv)
#guard strConcatStep "str-concat-unify-base-rev" (eqNode str (concat #[u, str])) (eqNode (lit "") u)
#guard (byRule "str-concat-unify" (eqNode uv (concat #[str, v]))).isNone
#guard (byRule "str-concat-unify-rev" (eqNode uv (concat #[u, str]))).isNone
#guard (byRule "str-concat-unify-base" (eqNode str (concat #[str, x]))).isNone

-- Sequence cancellation must reconstruct the type argument even for an empty list binding.
#guard strConcatStep "str-concat-unify" (eqNode (seqOf #[x, y]) (seqOf #[x, x, y]))
  (eqNode (unitOf y) (seqOf #[x, y]))
#guard strConcatStep "str-concat-unify-base" (eqNode (unitOf x) (seqOf #[x, y]))
  (eqNode (.const (.emptySeq .integer)) (unitOf y))
#guard strConcatStep "str-concat-unify-base-rev" (eqNode (unitOf x) (seqOf #[y, x, x]))
  (eqNode (.const (.emptySeq .integer)) (seqOf #[y, x]))

-- A clash needs both disequality and equal lengths, including for a single left operand.
#guard strConcatStep "str-concat-clash" (eqNode (concat #[lit "a", u]) (concat #[lit "b", v])) mkFalse
#guard strConcatStep "str-concat-clash-rev" (eqNode (concat #[u, v, lit "β"]) (concat #[str, lit "z"])) mkFalse
#guard strConcatStep "str-concat-clash2" (eqNode (lit "ab") (concat #[lit "ba", v, u])) mkFalse
#guard strConcatStep "str-concat-clash2-rev" (eqNode (lit "a") (concat #[u, lit "b"])) mkFalse
#guard (byRule "str-concat-clash" (eqNode (concat #[lit "a", u]) (concat #[lit "a", v]))).isNone
#guard (byRule "str-concat-clash2-rev" (eqNode (lit "aa") (concat #[v, lit "b"]))).isNone

-- Skip empty and numeric pieces. Only a nonempty failed conversion suffices.
#guard strConcatStep "str-to-int-concat-neg-one" (stoi (concat #[str, lit "x", u])) negOne
#guard strConcatStep "str-to-int-concat-neg-one" (stoi (concat #[lit "", lit "07", rev (lit "1β")])) negOne
#guard (byRule "str-to-int-concat-neg-one" (stoi (concat #[str, lit "", lit "07"]))).isNone
#guard (byRule "str-to-int-concat-neg-one" (stoi (concat #[lit "x", x]))).isNone
#guard (byRule "str-to-int-concat-neg-one" (stoi (concat #[lit "x"]))).isNone

#guard strConcatStep "str-leq-concat-base-1" (leq (concat #[lit "ab", str, u]) (lit "ba"))
  (leq (lit "ab") (lit "ba"))
#guard strConcatStep "str-leq-concat-base-2" (leq (lit "b") (concat #[lit "a", str]))
  (leq (lit "b") (lit "a"))
#guard strConcatStep "str-leq-concat-true"
  (leq (concat #[str, lit "a", u]) (concat #[str, lit "b"])) mkTrue
#guard strConcatStep "str-leq-concat-false"
  (leq (concat #[lit "b", str]) (concat #[lit "a", u])) mkFalse
#guard (byRule "str-leq-concat-true" (leq (concat #[lit "a", str]) (concat #[lit "a", u]))).isNone
#guard (byRule "str-leq-concat-false" (leq (concat #[lit "z", str]) (concat #[lit "aa", u]))).isNone
#guard (byRule "str-leq-concat-base-1" (leq (concat #[lit "b", str]) (lit "b"))).isNone
#guard (byRule "str-leq-concat-base-2" (leq (lit "b") (concat #[lit "a", x]))).isNone

open StrConcat (contains indexOf replace)

private def searchStep (name : String) (n expected : Node) : Bool := Id.run do
  let some r := StringsRewriter.byRuleE (fun t => rewriteCert t) name n | return false
  return strConcatCert r.2 && replay r expected

-- The index and length premises are certified independently.
#guard strConcatStep "str-update-concat-fit0" (update (concat #[lit "ab", u, v]) (int 0) (lit "XY"))
  (concat #[lit "XY", u, v])
#guard searchStep "str-update-concat-fit0" (update (concat #[singleton, seqVar]) (int 0) (unitOf y))
  (concat #[unitOf y, seqVar])
#guard (byRule "str-update-concat-fit0" (update (concat #[lit "a", u]) (int 1) (lit "b"))).isNone
#guard (byRule "str-update-concat-fit0" (update (concat #[lit "a", u]) (int 0) (lit "bb"))).isNone
#guard strConcatStep "str-replace-prefix-concat" (replace (concat #[u, v, str]) uv u) (concat #[u, str])
#guard strConcatStep "str-replace-prefix-concat" (replace (seqOf #[x, y]) (seqOf #[x, y]) seqVar) seqVar
#guard (byRule "str-replace-prefix-concat" (replace (concat #[u, str, v]) uv str)).isNone

-- Select at zero or after a symbolic prefix, including an empty remainder.
#guard strConcatStep "seq-nth-concat-unit" (nth (concat #[singleton, seqVar]) (int 0)) x
#guard (byRule "seq-nth-concat-unit-gen" (nth seqTail (int 1))).isNone
#guard searchStep "seq-nth-concat-unit-gen"
  (nth (concat #[seqVar, singleton]) (StringsRewriter.len seqVar)) x
#guard searchStep "seq-nth-concat-unit-gen"
  (nth (concat #[seqVar, singleton, unitOf y, seqVar]) (mkNode .ADD #[StringsRewriter.len seqVar, int 1])) y
#guard (byRule "seq-nth-concat-unit" (nth (concat #[singleton, seqVar]) (int 1))).isNone
#guard (byRule "seq-nth-concat-unit" (nth (concat #[singleton, unitOf mkTrue]) (int 0))).isNone

#guard strConcatStep "str-contains-cnst-split-leq-one"
  (contains (concat #[lit "β", str]) (lit "")) (orNode (eqNode (lit "β") (lit "")) (contains str (lit "")))
#guard searchStep "str-contains-cnst-split-leq-one"
  (contains (concat #[singleton, unitOf y, singleton]) singleton)
  (orNode (eqNode singleton singleton) (contains (seqOf #[y, x]) singleton))
#guard (byRule "str-contains-cnst-split-leq-one" (contains (concat #[lit "a", str]) (lit "ab"))).isNone
#guard (byRule "str-contains-cnst-split-leq-one" (contains (concat #[lit "ab", str]) (lit "a"))).isNone
#guard strConcatStep "str-indexof-strip-char-pre"
  (indexOf (concat #[lit "a", lit "bc"]) (lit "b") (int 0))
  (mkNode .ADD #[int 1, indexOf (lit "bc") (lit "b") (int 0)])
#guard (byRule "str-indexof-strip-char-pre" (indexOf (concat #[lit "a", lit "b"]) (lit "a") (int 0))).isNone
#guard (byRule "str-indexof-strip-char-pre" (indexOf (concat #[lit "a", lit "b"]) (lit "c") (int 0))).isNone
#guard strConcatStep "str-indexof-contains-pre" (indexOf (concat #[lit "abc", str, u]) (lit "bc") (int 1))
  (indexOf (lit "abc") (lit "bc") (int 1))
#guard (byRule "str-indexof-contains-pre" (indexOf (concat #[lit "abc", str]) (lit "bc") (int 2))).isNone
#guard (byRule "str-indexof-contains-pre" (indexOf (concat #[lit "abc", str]) (lit "") (int 0))).isNone
-- The needle has a component as long as the haystack and another that
-- has positive length. Both orders allow a tail and a symbolic start.
#guard strConcatStep "str-indexof-len-oob"
  (indexOf (lit "ab") (concat #[lit "cd", lit "e", u]) x) negOne
#guard strConcatStep "str-indexof-len-oob2"
  (indexOf (lit "ab") (concat #[lit "e", lit "cd"]) (int 0)) negOne
#guard (byRule "str-indexof-len-oob" (indexOf (lit "ab") (concat #[lit "cd", lit ""]) x)).isNone
#guard (byRule "str-indexof-len-oob2" (indexOf (lit "ab") (concat #[lit "e", lit "f"]) x)).isNone
#guard (byRule "str-indexof-len-oob" (indexOf (lit "ab") (concat #[lit "ab", u]) x)).isNone
#guard strConcatStep "str-replace-prefix" (replace (concat #[singleton, unitOf y]) singleton (unitOf (int 2)))
  (seqOf #[int 2, y])
#guard (byRule "str-replace-prefix" (replace (concat #[str, u]) str singleton)).isNone
#guard strConcatStep "str-replace-find-first-concat" (replace (concat #[lit "ababa", str, u]) (lit "ba") u)
  (concat #[lit "a", u, lit "ba", str, u])
#guard strConcatStep "str-replace-find-first-concat" (replace (concat #[lit "a", str]) (lit "a") u)
  (concat #[lit "", u, lit "", str])
#guard (byRule "str-replace-find-first-concat" (replace (concat #[lit "a", str]) (lit "ab") u)).isNone

-- A known occurrence bounds the prefix, including when it is the first component.
#guard strConcatStep "str-indexof-contains-concat-pre"
  (indexOf (concat #[str, u]) str (int 0)) (indexOf str str (int 0))
#guard strConcatStep "str-indexof-contains-concat-pre"
  (indexOf (seqOf #[x, y, x, int 2]) (unitOf y) (int 0))
  (indexOf (seqOf #[x, y]) (unitOf y) (int 0))
#guard (byRule "str-indexof-contains-concat-pre" (indexOf (concat #[str, u]) u (int 0))).isNone
#guard strConcatStep "str-replace-find-pre"
  (replace (concat #[str, u, str, u]) u (lit "r"))
  (concat #[replace (concat #[str, u]) u (lit "r"), str, u])
#guard strConcatStep "str-replace-find-pre"
  (replace (concat #[str, u]) str u) (concat #[replace str str u, u])
#guard (byRule "str-replace-find-pre" (replace (concat #[str, u]) (lit "b") u)).isNone

-- The last component can be a proper substring of an earlier one. Check
-- both premises independently, including symbolic containment by reflexivity.
#guard searchStep "str-replace-one-pre"
  (replace (concat #[str, str]) (lit "β") u) (concat #[replace str (lit "β") u, str])
#guard strConcatStep "str-replace-one-pre"
  (replace (concat #[lit "abc", str, lit "b"]) (lit "b") u)
  (concat #[replace (concat #[lit "abc", str]) (lit "b") u, lit "b"])
#guard strConcatStep "str-replace-one-pre"
  (replace (concat #[lit "abc", lit "b"]) (lit "") u)
  (concat #[replace (lit "abc") (lit "") u, lit "b"])
#guard searchStep "str-replace-one-pre"
  (replace (seqOf #[y, x, y, x]) (unitOf y) singleton)
  (concat #[replace (seqOf #[y, x, y]) (unitOf y) singleton, singleton])
#guard (byRule "str-replace-one-pre" (replace (concat #[lit "abc", lit "b"]) (lit "ab") u)).isNone
#guard (byRule "str-replace-one-pre" (replace (concat #[lit "abc", lit "d"]) (lit "a") u)).isNone
#guard (StringsRewriter.byRuleE (fun t => rewriteCert t) "str-replace-one-pre"
  (replace (concat #[str, str]) (lit "ab") u)).isNone
#guard (StringsRewriter.byRuleE (fun t => rewriteCert t) "str-replace-one-pre"
  (replace (concat #[str, u]) (lit "a") u)).isNone

-- The tested end of the needle must be a nondigit.
#guard searchStep "str-contains-strip-from-int-pre"
  (contains (concat #[StrConcat.itos x, str, u]) (lit "a2")) (contains (concat #[str, u]) (lit "a2"))
#guard searchStep "str-contains-strip-from-int-post"
  (contains (concat #[str, StrConcat.itos x]) (lit "2a")) (contains str (lit "2a"))
#guard (byRule "str-contains-strip-from-int-pre" (contains (concat #[StrConcat.itos x, str]) (lit "2a"))).isNone
#guard (byRule "str-contains-strip-from-int-post" (contains (concat #[str, StrConcat.itos x]) (lit "a2"))).isNone

end

section
open StringsRewriter

private def regexCat (xs : Array Node) := mkNode .REGEXP_CONCAT xs

section
open ReSigma (membership allchar star)
open ReConcat (literal)

-- CPC fixes the binder name. A free occurrence must block the rewrite.
#guard Id.run do
  let a := star (literal str)
  let b := star (literal u)
  let v := mkBoundVar "@var.re_eq" .string
  let some r := Preprocess.reEqualityElim (eqNode a b) | return false
  let .static (.reEqElim ..) .. := r.2 | return false
  return replay r (forallNode #[v] (eqNode (membership v a) (membership v b)))
#guard (Preprocess.reEqualityElim (eqNode (literal (mkBoundVar "@var.re_eq" .string)) (literal u))).isNone
#guard (Preprocess.reEqualityElim (eqNode str u)).isNone

-- Inclusion on flattened regexes must decide both successes and failures.
-- Replay a positive result independently with CPC's own program.
private def nodeIncludes (a b : Node) : Bool := Id.run do
  if ReIncl.nodeSearch a b != some true then return false
  let some r := byReIncl true (ReIncl.node true b a) | return false
  return staticSteps r.2 && replay r reNone

#guard nodeIncludes (regexCat #[literal (lit "a"), allchar, reAllStar])
  (regexCat #[literal (lit "abc"), digitStar])
#guard nodeIncludes (regexCat #[reAllStar, literal (lit "ab"), reAllStar])
  (regexCat #[literal (lit "zab"), reAllStar])
#guard ReIncl.nodeSearch (regexCat #[literal (lit "a"), digitStar])
  (regexCat #[literal (lit "b"), digitStar]) == some false
#guard nodeIncludes digRange (mkNode .REGEXP_RANGE #[lit "1", lit "4"])
#guard ReIncl.nodeSearch digRange (mkNode .REGEXP_RANGE #[lit "1", lit "a"]) == some false
#guard nodeIncludes (mkNode .REGEXP_UNION #[digRange, allchar]) digRange
#guard nodeIncludes digitStar (mkNode .REGEXP_INTER #[digRange, allchar])
#guard nodeIncludes (regexCat #[reAllStar, literal (lit "x")]) (literal (lit "x"))
#guard ReIncl.nodeSearch (regexCat #[allchar, reAllStar]) emptyRe == some false
-- A string variable stays one token. Comparing different symbolic
-- words can block CPC even when a later wildcard would otherwise match.
#guard nodeIncludes (literal str) (literal str)
#guard nodeIncludes (literal longer) (regexCat #[literal str, literal (lit "a")])
#guard nodeIncludes (regexCat #[literal substring, digitStar]) (regexCat #[literal substring, digRange])
#guard nodeIncludes (star (literal (.boundVar "s" .string))) (star (literal (.boundVar "s" .string)))
#guard ReIncl.nodeSearch (literal str) emptyRe == some false
#guard ReIncl.nodeSearch emptyRe (literal str) == some false
#guard ReIncl.nodeSearch (literal str) (literal u) == some false
#guard ReIncl.nodeSearch (literal str) (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (regexCat #[reAllStar, literal str]) (literal u) == some false
#guard ReIncl.nodeSearch (regexCat #[literal str, digitStar]) (regexCat #[literal u, digitStar]) == some false
-- A star is nullable even when its body has no derivative. A constant
-- prefix can consume the only character and leave just that star.
#guard nodeIncludes (star (literal str)) emptyRe
#guard nodeIncludes (regexCat #[literal (lit "a"), star (literal str)]) (literal (lit "a"))
#guard nodeIncludes (regexCat #[allchar, star (literal str)]) (literal (lit "z"))
#guard ReIncl.nodeSearch (regexCat #[literal (lit "a"), star (literal str)]) (literal (lit "b")) == some false
#guard ReIncl.nodeSearch (star (mkNode .REGEXP_UNION #[literal str, literal (lit "a")]))
  (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (star (literal str)) (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (regexCat #[reAllStar, literal str]) (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (star (mkNode .REGEXP_COMPLEMENT #[literal str])) (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (star (regexCat #[literal (lit "a"), literal str])) (literal (lit "a")) == some false
#guard nodeIncludes (regexCat #[reAllStar, literal (lit "a"), star (literal str)]) (literal (lit "a"))
#guard ReIncl.nodeSearch (regexCat #[reAllStar, literal (lit "a"), star (literal str)]) (literal (lit "b")) == some false
#guard ReIncl.nodeSearch (regexCat #[reAllStar, literal (lit "ab"), literal str]) (literal (lit "a")) == some false
#guard ReIncl.nodeSearch reNone digitStar == some false
#guard nodeIncludes (mkNode .REGEXP_ALL #[]) (literal (lit "a"))
#guard nodeIncludes (.var "r" .regExp) (.var "r" .regExp)
#guard nodeIncludes (.boundVar "r" .regExp) (.boundVar "r" .regExp)
#guard ReIncl.nodeSearch (.var "r" .regExp) (.boundVar "r" .regExp) == some false
#guard ReIncl.nodeSearch (.var "r" .regExp) (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (.boundVar "r" .regExp) emptyRe == some false
#guard ReIncl.nodeSearch (mkNode .REGEXP_COMPLEMENT #[literal str]) emptyRe == some false
#guard ReIncl.nodeSearch (mkNode .REGEXP_COMPLEMENT #[star (literal str)]) emptyRe == some false
#guard nodeIncludes (mkNode .REGEXP_COMPLEMENT #[regexCat #[digRange, star (literal str)]]) emptyRe
#guard ReIncl.nodeSearch (mkNode .REGEXP_COMPLEMENT #[regexCat #[digRange, literal str]]) emptyRe == some false
#guard ReIncl.nodeSearch (mkNode .REGEXP_COMPLEMENT #[literal (mkNode .STRING_SUBSTR #[str, int 0, int 1])])
  (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (mkNode .REGEXP_COMPLEMENT #[literal (mkNode .STRING_CONCAT #[str, lit "a"])])
  emptyRe == some false

-- A symbolic star accepts an empty suffix, but a bare variable blocks the test.
private def symbolTail := regexCat #[literal (lit "a"), star (literal str)]
private def exceptTail := mkNode .REGEXP_COMPLEMENT #[symbolTail]

#guard nodeIncludes exceptTail (literal (lit "b"))
#guard nodeIncludes (star exceptTail) (literal (lit "b"))
#guard ReIncl.nodeSearch exceptTail (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (star exceptTail) (literal (lit "a")) == some false
#guard nodeIncludes (mkNode .REGEXP_COMPLEMENT #[regexCat #[digRange, literal str]]) (literal (lit "a"))
#guard ReIncl.nodeSearch (mkNode .REGEXP_COMPLEMENT #[regexCat #[digRange, literal str]])
  (literal (lit "5")) == some false
#guard ReIncl.nodeSearch (star (mkNode .REGEXP_COMPLEMENT #[regexCat #[digitStar, literal str]]))
  (literal (lit "a")) == some false

private def charStep (s re expected : Node) : Bool := Id.run do
  let n := membership s re
  let some r := checkBy .str_in_re_eval n expected | return false
  let .static .reComposite .. := r.2 | return false
  return replay r expected

#guard charStep (lit "a") symbolTail mkTrue
#guard charStep (lit "b") exceptTail mkTrue
#guard charStep (lit "a") (star exceptTail) mkFalse
#guard charStep (lit "a") (regexCat #[literal (lit "ab"), star (literal str)]) mkFalse
#guard charStep (lit "a") (regexCat #[literal (lit "a"), digitStar, star (literal str)]) mkTrue
#guard Id.run do
  let n := membership (lit "5") (regexCat #[digRange, literal str])
  let some .stuck := ReComposite.single? n | return false
  return [mkTrue, mkFalse].all fun v =>
    (checkBy .str_in_re_eval n v).isNone && !(accepts .str_in_re_eval n v)

-- Merging derivatives keeps CPC's order and removes duplicates before
-- testing the remaining word. A blocked nullability test is not a rejection.
private def unionTail := mkNode .REGEXP_UNION #[literal (lit "b"), symbolTail]
private def interTail := mkNode .REGEXP_INTER #[literal (lit "b"), symbolTail]
private def compOf (r : Node) := mkNode .REGEXP_COMPLEMENT #[r]

#guard charStep (lit "a") unionTail mkTrue
#guard charStep (lit "a") interTail mkFalse
#guard nodeIncludes (regexCat #[compOf unionTail, reAllStar]) (literal (lit "a"))
#guard nodeIncludes unionTail (literal (lit "a"))
#guard ReIncl.nodeSearch interTail (literal (lit "a")) == some false
#guard ReIncl.nodeSearch (mkNode .REGEXP_UNION #[literal (lit "a"),
  literal (mkNode .STRING_CONCAT #[lit "a", str])]) (literal (lit "a")) == some false
#guard nodeIncludes (compOf interTail) (literal (lit "a"))
#guard nodeIncludes (star (compOf unionTail)) (literal (lit "c"))
#guard ReIncl.nodeSearch (compOf unionTail) (literal (lit "a")) == some false
#guard charStep (lit "a") (mkNode .REGEXP_UNION #[symbolTail, literal (lit "b"), symbolTail]) mkTrue
#guard charStep (lit "a") (mkNode .REGEXP_INTER #[symbolTail, symbolTail, allchar]) mkTrue
#guard charStep (lit "b") (compOf (mkNode .REGEXP_INTER #[star symbolTail, allchar])) mkTrue
#guard charStep (lit "a") (mkNode .REGEXP_UNION #[mkNode .REGEXP_ALL #[], symbolTail]) mkTrue

-- An empty left derivative discards the right language in an intersection.
-- Reversing them retains the symbolic suffix and blocks the test.
#guard Id.run do
  let a := literal (lit "b")
  let b := regexCat #[literal (lit "a"), literal str]
  let n := membership (lit "a") (mkNode .REGEXP_INTER #[b, a])
  let some .stuck := ReComposite.single? n | return false
  return charStep (lit "a") (mkNode .REGEXP_INTER #[a, b]) mkFalse &&
    [mkTrue, mkFalse].all fun v => !(accepts .str_in_re_eval n v)

-- The character can skip a nullable prefix even when that prefix also
-- matches. Several skipped prefixes share the same symbolic suffix.
private def optionalDigits := regexCat #[digitStar, digRange, star (literal str)]
private def twoStars := regexCat #[star (literal (lit "a")), digitStar, allchar, star (literal str)]

#guard charStep (lit "5") optionalDigits mkTrue
#guard charStep (lit "a") optionalDigits mkFalse
#guard charStep (lit "a") (regexCat #[digitStar, allchar, star (literal str)]) mkTrue
#guard charStep (lit "a") (regexCat #[star (literal (lit "a")), digRange, star (literal str)]) mkFalse
#guard charStep (lit "a") twoStars mkTrue
#guard charStep (lit "5") twoStars mkTrue
#guard charStep (lit "b") (compOf twoStars) mkFalse
#guard nodeIncludes twoStars (literal (lit "b"))
#guard nodeIncludes (compOf optionalDigits) (literal (lit "a"))
#guard nodeIncludes (regexCat #[compOf digRange, allchar, star (literal str)]) (literal (lit "5"))
#guard ReIncl.nodeSearch (compOf twoStars) (literal (lit "5")) == some false
#guard Id.run do
  let ax := literal (mkNode .STRING_CONCAT #[lit "a", str])
  let either := mkNode .REGEXP_UNION #[ax, literal (lit "b")]
  let b := literal (lit "b")
  -- The flattened star body adds an empty-word terminator. Deciding
  -- whether to skip the union is blocked by the symbolic string.
  let some r := ReIncl.flat? (star either) | return false
  let some .stuck := r.char? 98 | return false
  return nodeIncludes either b && ReIncl.nodeSearch (star either) b == some false
#guard Id.run do
  let r := regexCat #[digitStar, digRange, literal str]
  let n := membership (lit "5") r
  let some .stuck := ReComposite.single? n | return false
  return charStep (lit "a") r mkFalse && [mkTrue, mkFalse].all fun v =>
    (checkBy .str_in_re_eval n v).isNone && !(accepts .str_in_re_eval n v)

-- A flattened star body ends with an explicit empty word. Both
-- alternatives must survive that terminator, including under another star.
private def bothTail := mkNode .REGEXP_INTER #[symbolTail, allchar]
#guard nodeIncludes (star unionTail) (literal (lit "a"))
#guard nodeIncludes (star (star unionTail)) (literal (lit "b"))
#guard nodeIncludes (star bothTail) (literal (lit "a"))
#guard ReIncl.nodeSearch (star unionTail) (literal (lit "c")) == some false
#guard ReIncl.nodeSearch (star bothTail) (literal (lit "b")) == some false
#guard nodeIncludes (star (mkNode .REGEXP_UNION #[symbolTail, digitStar])) (literal (lit "a"))

-- The character can match the set operation or skip a nullable prefix.
#guard nodeIncludes (regexCat #[unionTail, star (literal str)]) (literal (lit "a"))
#guard nodeIncludes (regexCat #[bothTail, reAllStar]) (literal (lit "a"))
#guard nodeIncludes (regexCat #[star unionTail, allchar]) (literal (lit "c"))
#guard nodeIncludes (regexCat #[star unionTail, digRange, star (literal str)]) (literal (lit "5"))
#guard ReIncl.nodeSearch (regexCat #[star unionTail, digRange]) (literal (lit "a")) == some false
#guard nodeIncludes (regexCat #[mkNode .REGEXP_UNION #[symbolTail, digitStar], allchar])
  (literal (lit "c"))

-- A star can also be an operand of the merge. Preserve the distinction
-- between a failed derivative and a blocked test on the symbolic suffix.
#guard nodeIncludes (mkNode .REGEXP_INTER #[allchar, star symbolTail]) (literal (lit "a"))
#guard nodeIncludes (mkNode .REGEXP_UNION #[digRange, star (star symbolTail)]) (literal (lit "a"))
#guard Id.run do
  let ax := literal (mkNode .STRING_CONCAT #[lit "a", str])
  let some r := ReIncl.flat? (mkNode .REGEXP_INTER #[allchar, star ax]) | return false
  let .binary .concat body .epsilon := r | return false
  let some .stuck := body.char? 97 | return false
  let some (.value false) := body.char? 98 | return false
  return true

-- A nested set operation is one operand of the other operation, even
-- when CPC finds the same derivative twice in the outer list.
private def nestedInter := mkNode .REGEXP_INTER #[unionTail, allchar]
private def nestedUnion := mkNode .REGEXP_UNION #[bothTail, literal (lit "b")]

#guard nodeIncludes nestedInter (literal (lit "a"))
#guard nodeIncludes (star nestedUnion) (literal (lit "a"))
#guard nodeIncludes (mkNode .REGEXP_INTER #[unionTail, allchar, unionTail]) (literal (lit "b"))
#guard ReIncl.nodeSearch nestedUnion (literal (lit "c")) == some false
#guard charStep (lit "a") nestedInter mkTrue
#guard charStep (lit "b") nestedUnion mkTrue
#guard charStep (lit "c") (star (compOf nestedUnion)) mkTrue
#guard charStep (lit "a") (mkNode .REGEXP_UNION #[bothTail, bothTail]) mkTrue
#guard Id.run do
  let letters := mkNode .REGEXP_UNION #[literal (lit "a"), literal (lit "b")]
  let repeated := star (mkNode .REGEXP_UNION #[letters, allchar])
  return nodeIncludes (mkNode .REGEXP_INTER #[repeated, symbolTail]) (literal (lit "a"))
#guard Id.run do
  let blocked := regexCat #[allchar, literal str]
  let n := membership (lit "c") (mkNode .REGEXP_INTER #[blocked, unionTail])
  let some .stuck := ReComposite.single? n | return false
  return charStep (lit "c") (mkNode .REGEXP_INTER #[unionTail, blocked]) mkFalse &&
    [mkTrue, mkFalse].all fun v => !(accepts .str_in_re_eval n v)

-- Inside a complement the concatenation is still a node. A symbolic
-- prefix may consume the character or leave it to the final operand.
private def pairTail := regexCat #[unionTail, allchar]
private def skipTail := regexCat #[star symbolTail, literal (lit "b")]

#guard nodeIncludes (star (compOf pairTail)) (literal (lit "a"))
#guard charStep (lit "a") (compOf pairTail) mkTrue
#guard charStep (lit "a") (regexCat #[bothTail, star (literal str)]) mkTrue
#guard charStep (lit "b") (regexCat #[bothTail, literal str]) mkFalse
#guard charStep (lit "a") skipTail mkFalse
#guard charStep (lit "b") skipTail mkTrue
#guard charStep (lit "a") (regexCat #[star symbolTail, digitStar]) mkTrue
#guard charStep (lit "b") (regexCat #[compOf symbolTail, allchar]) mkTrue
#guard charStep (lit "a") (regexCat #[digitStar, star symbolTail, bothTail]) mkTrue
#guard charStep (lit "b") (regexCat #[star symbolTail, unionTail]) mkTrue
#guard nodeIncludes (compOf (regexCat #[star symbolTail, unionTail])) (literal (lit "c"))
#guard ReIncl.nodeSearch (compOf skipTail) (literal (lit "b")) == some false
#guard Id.run do
  let head := regexCat #[digRange, literal str]
  let r := regexCat #[star head, allchar]
  let some .stuck := ReComposite.single? (membership (lit "5") r) | return false
  let n := membership (lit "a") (regexCat #[compOf head, allchar])
  return charStep (lit "a") r mkTrue && ReComposite.blocked n &&
    [mkTrue, mkFalse].all fun v => !(accepts .str_in_re_eval n v)

-- Skipping the star leaves a choice that can be merged into another
-- set operation. For "a" the two unions share the empty word, while
-- for "b" the derivatives of anyLast and skipTail are identical.
private def anyLast := regexCat #[star symbolTail, allchar]
private def aLast := regexCat #[star symbolTail, literal (lit "a")]
private def sharedChoice := mkNode .REGEXP_UNION #[anyLast, aLast]
private def onlyLastB := mkNode .REGEXP_INTER #[anyLast, literal (lit "b")]

#guard charStep (lit "a") sharedChoice mkTrue
#guard charStep (lit "b") (mkNode .REGEXP_UNION #[anyLast, skipTail]) mkTrue
#guard charStep (lit "c") onlyLastB mkFalse
#guard charStep (lit "b") onlyLastB mkTrue
#guard nodeIncludes (star (compOf onlyLastB)) (literal (lit "c"))
#guard ReIncl.nodeSearch (compOf sharedChoice) (literal (lit "a")) == some false
#guard Id.run do
  -- Consuming the prefix or skipping to its star gives the same
  -- concatenation. CPC keeps that operand without constructing a list.
  let prefixRe := mkNode .REGEXP_UNION #[emptyRe, symbolTail]
  let r := regexCat #[prefixRe, star prefixRe]
  return charStep (lit "a") (mkNode .REGEXP_INTER #[r, allchar]) mkTrue
#guard Id.run do
  let blocked := regexCat #[star (regexCat #[digRange, literal str]), allchar]
  let n := membership (lit "5") (mkNode .REGEXP_UNION #[blocked, anyLast])
  let some .stuck := ReComposite.single? n | return false
  return [mkTrue, mkFalse].all fun v =>
    (checkBy .str_in_re_eval n v).isNone && !(accepts .str_in_re_eval n v)

-- Flattened operands use the same skip and merge rules without a
-- surrounding complement. Exercise both branches and the terminator.
#guard nodeIncludes (star onlyLastB) (literal (lit "b"))
#guard ReIncl.nodeSearch (star onlyLastB) (literal (lit "a")) == some false
#guard nodeIncludes sharedChoice (literal (lit "a"))
#guard nodeIncludes (mkNode .REGEXP_INTER #[anyLast, allchar]) (literal (lit "b"))
#guard nodeIncludes (regexCat #[star symbolTail, compOf symbolTail]) (literal (lit "b"))
#guard nodeIncludes (regexCat #[reAllStar, star symbolTail, bothTail]) (literal (lit "a"))
#guard nodeIncludes (mkNode .REGEXP_UNION #[regexCat #[bothTail, star (literal str)], digRange])
  (literal (lit "a"))
#guard Id.run do
  let r := regexCat #[star (regexCat #[digRange, literal str]), allchar]
  let both := mkNode .REGEXP_INTER #[r, allchar]
  let some flat := ReIncl.flat? both | return false
  let some .stuck := flat.char? 53 | return false
  return nodeIncludes both (literal (lit "c")) &&
    ReIncl.nodeSearch (star both) (literal (lit "5")) == some false

private def consumeStep (s re expected : Node) : Bool := Id.run do
  let some (some r) := byReConsume (membership s re) | return false
  let .static .reConsume .. := r.2 | return false
  return replay r expected

-- A regex variable stops its end of the pass. Other components can
-- still match, leaving the variable in the result.
private def reVar : Node := .var "r" .regExp
private def reBound : Node := .boundVar "r" .regExp
#guard (byReConsume (membership str reVar)).any Option.isNone
#guard (byReConsume (membership str (star reVar))).any Option.isNone
#guard consumeStep (lit "5abc") (regexCat #[digRange, reVar]) (membership (lit "abc") reVar)
#guard consumeStep (lit "abc5") (regexCat #[reBound, digRange]) (membership (lit "abc") reBound)
#guard consumeStep (lit "x") (regexCat #[reVar, digRange]) mkFalse
#guard nodeIncludes (star reVar) (star reVar)
#guard ReIncl.nodeSearch (star reVar) (literal (lit "a")) == some false

-- Flattening preserves the function and all its arguments. Only the
-- surrounding components can consume characters.
private def reFn := Node.var "f" (.function .string .regExp)
private def reCall := applyUF reFn #[str]
private def reFn2 := Node.boundVar "g" (.function .string (.function .string .regExp))
private def reCall2 := applyUF reFn2 #[u, concat #[str, lit "a"]]
#guard (ReConsume.pieces? (applyUF reFn #[])).isNone
#guard (byReConsume (membership (lit "a") reCall)).any Option.isNone
#guard consumeStep (lit "5ab") (regexCat #[digRange, reCall]) (membership (lit "ab") reCall)
#guard consumeStep (lit "ab5") (regexCat #[reCall2, digRange]) (membership (lit "ab") reCall2)
#guard consumeStep (concat #[lit "5", str, lit "6"]) (regexCat #[digRange, reCall2, digRange])
  (membership str reCall2)
#guard consumeStep (lit "a") (regexCat #[reCall, digRange]) mkFalse
#guard nodeIncludes (star reCall) reCall
#guard nodeIncludes (star reCall2) reCall2
#guard nodeIncludes (star reCall) emptyRe
#guard ReIncl.nodeSearch (star reCall) (applyUF reFn #[u]) == some false
#guard ReIncl.nodeSearch (star reCall2) (applyUF reFn2 #[u, str]) == some false
#guard [reCall, reCall2].all fun r => Id.run do
  let some flat := ReIncl.flat? r | return false
  let some .stuck := flat.nullable? | return false
  let some .stuck := flat.char? 97 | return false
  return blockedEval (compOf r) && ReIncl.nodeSearch (star r) (literal (lit "a")) == some false

-- CPC keeps the whole conditional as one component. Both ends can
-- consume their literals, leaving the original branches in place.
private def reIte := iteNode p (literal (lit "a")) (literal (lit "b"))
#guard (byReConsume (membership str reIte)).any Option.isNone
#guard consumeStep (lit "5ab") (regexCat #[digRange, reIte]) (membership (lit "ab") reIte)
#guard consumeStep (lit "ab5") (regexCat #[reIte, digRange]) (membership (lit "ab") reIte)
#guard consumeStep (concat #[lit "5", str, lit "6"]) (regexCat #[digRange, reIte, digRange])
  (membership str reIte)
#guard consumeStep (lit "a") (regexCat #[reIte, digRange]) mkFalse
#guard nodeIncludes (star reIte) reIte
#guard nodeIncludes (star reIte) emptyRe
#guard nodeIncludes (regexCat #[allchar, star reIte]) (literal (lit "b"))
#guard ReIncl.nodeSearch (star reIte) (iteNode q (literal (lit "a")) (literal (lit "b"))) == some false
#guard ReIncl.nodeSearch (star reIte) (iteNode p allchar (literal (lit "b"))) == some false
#guard ReIncl.nodeSearch (star reIte) (iteNode p (literal (lit "a")) allchar) == some false
#guard Id.run do
  let some flat := ReIncl.flat? reIte | return false
  let some .stuck := flat.nullable? | return false
  let some .stuck := flat.char? 97 | return false
  let r := compOf reIte
  let n := membership (lit "a") r
  return ReComposite.blocked n && ReIncl.nodeSearch (star r) (literal (lit "a")) == some false &&
    [mkTrue, mkFalse].all fun v => !(accepts .str_in_re_eval n v)

-- A symbolic range stalls consumption at one end. Its endpoints stay
-- intact even when they contain concatenations or substrings.
private def symRange (l h : Node) := mkNode .REGEXP_RANGE #[l, h]
private def openRange := symRange str u
private def highRange := symRange (lit "a") (concat #[str, u])
private def lowRange := symRange substring (lit "z")
#guard (byReConsume (membership (lit "a") openRange)).any Option.isNone
#guard consumeStep (lit "5ab") (regexCat #[digRange, highRange]) (membership (lit "ab") highRange)
#guard consumeStep (lit "ab5") (regexCat #[lowRange, digRange]) (membership (lit "ab") lowRange)
#guard consumeStep (lit "x") (regexCat #[openRange, digRange]) mkFalse
#guard nodeIncludes (star openRange) openRange
#guard nodeIncludes (star highRange) highRange
#guard ReIncl.nodeSearch (star openRange) (symRange u str) == some false
-- A blocked comparison prevents the search from trying the next branch.
#guard Id.run do
  let r := mkNode .REGEXP_UNION #[openRange, digRange]
  return ReIncl.nodeSearch r digRange == some false &&
    !(accepts .re_inter_inclusion (ReIncl.node true digRange r) reNone)
#guard nodeIncludes (mkNode .REGEXP_UNION #[digRange, openRange]) digRange
#guard [highRange, lowRange, openRange].all fun r => Id.run do
  let some flat := ReIncl.flat? r | return false
  let some (.value false) := flat.nullable? | return false
  let some .stuck := flat.char? 97 | return false
  return ReIncl.nodeSearch r digRange == some false && ReIncl.nodeSearch digRange r == some false &&
    blockedEval (compOf r) &&
    !ReComposite.blocked (membership (lit "") (compOf r))

-- Match from either end, stopping at an unknown string. A mismatch at
-- the other end can still decide the whole membership.
#guard consumeStep (lit "5ab") (regexCat #[digRange, literal str]) (membership (lit "ab") (literal str))
#guard consumeStep (lit "ab5") (regexCat #[literal str, allchar]) (membership (lit "ab") (literal str))
#guard consumeStep (lit "a") (regexCat #[digRange, literal str]) mkFalse
#guard consumeStep (lit "a") (regexCat #[literal str, digRange]) mkFalse
#guard consumeStep (lit "5") (regexCat #[literal (concat #[lit "a", str, u, lit "bc"]), allchar])
  (membership (lit "") (literal (concat #[lit "a", str, u, lit "bc"])))
#guard consumeStep (lit "a5") (regexCat #[mkNode .REGEXP_COMPLEMENT #[literal str], digRange])
  (membership (lit "a") (mkNode .REGEXP_COMPLEMENT #[literal str]))

-- A matching variable consumes one component, regardless of its length.
private def boundStr := Node.boundVar "str" .string
#guard consumeStep (concat #[str, u, lit "5"]) (regexCat #[literal str, digRange]) (membership u emptyRe)
#guard consumeStep (concat #[u, boundStr]) (star (literal boundStr)) (membership u (star (literal boundStr)))
#guard consumeStep str (star (literal str)) (membership (lit "") (star (literal str)))
#guard (byReConsume (membership str (star (literal u)))).any Option.isNone
#guard (byReConsume (membership str (star (literal boundStr)))).any Option.isNone

-- A partial suffix match under a star must be rolled back before trying
-- the prefix. A rejecting branch is enough to reject an intersection.
private def pairStar := star (regexCat #[literal str, digRange])
#guard consumeStep (concat #[str, lit "55"]) pairStar (membership (lit "5") pairStar)
#guard consumeStep (lit "a") (star (mkNode .REGEXP_INTER #[literal str, digRange])) mkFalse
#guard consumeStep (lit "a5") (regexCat #[mkNode .REGEXP_UNION #[literal str, allchar], digRange])
  (membership (lit "a") (mkNode .REGEXP_UNION #[literal str, allchar]))
private def digitOrA := star (mkNode .REGEXP_UNION #[digRange, literal (lit "a")])
#guard consumeStep (concat #[lit "5a", str, lit "x"]) (regexCat #[digitOrA, literal (lit "x")])
  (membership (concat #[lit "5a", str]) digitOrA)
#guard (byReConsume (membership (lit "a") (regexCat #[star emptyRe, literal str]))).any Option.isNone

-- Whole string expressions can match, or remain in a partially consumed star.
#guard (byReConsume (membership substring (star (literal str)))).any Option.isNone
#guard consumeStep (concat #[u, substring]) (star (literal substring)) (membership u (star (literal substring)))
private def replacedStar := star (literal (mkNode .STRING_REPLACE_ALL #[str, str, lit ""]))
#guard consumeStep (lit "bz") (regexCat #[literal (lit "b"), replacedStar]) (membership (lit "z") replacedStar)
#guard consumeStep (lit "z") (regexCat #[literal (lit "b"), replacedStar]) mkFalse
private def unfoldRegex := regexCat #[star (literal str), literal (lit "b")]
private def component := ReUnfold.component str unfoldRegex 0
#guard consumeStep (concat #[component, lit "b"]) unfoldRegex (membership component (star (literal str)))
#guard Id.run do
  let s := concat #[component, lit "b"]
  let r := star (literal s)
  return consumeStep s (regexCat #[r, literal (lit "b")]) (membership component r)

-- Leave unsupported comparisons and malformed regexes to the caller.
#guard Id.run do
  let branch := fun q => mkNode .ITE #[forallNode #[boundStr] q, str, u]
  return (byReConsume (membership (branch mkTrue) (star (literal (branch mkFalse))))).isNone
#guard (byReConsume (membership (lit "a") (regexCat #[literal str]))).isNone

end

#guard staticRule "re-concat-star-swap" (regexCat #[fiveRe, digitStar, digRange, emptyRe])
  (regexCat #[fiveRe, digRange, digitStar, emptyRe])
#guard staticRule "re-concat-star-repeat" (regexCat #[digitStar, digitStar]) digitStar
#guard staticRule "re-concat-star-repeat" (regexCat #[fiveRe, digitStar, digitStar, emptyRe])
  (regexCat #[fiveRe, digitStar, emptyRe])
#guard staticRule "re-concat-merge" (regexCat #[ReConcat.literal str, ReConcat.literal u])
  (ReConcat.literal (concat #[str, u]))
#guard staticRule "re-concat-merge"
  (regexCat #[digitStar, ReConcat.literal str, ReConcat.literal u, digRange])
  (regexCat #[digitStar, ReConcat.literal (concat #[str, u]), digRange])
#guard (byRule "re-concat-star-swap" (regexCat #[digitStar, fiveRe])).isNone
#guard (byRule "re-concat-star-repeat" (regexCat #[digitStar, reAllStar])).isNone
#guard (byRule "re-concat-star-repeat" (regexCat #[digitStar, digitStar, x])).isNone
#guard (byRule "re-concat-merge" (regexCat #[ReConcat.literal x, fiveRe])).isNone

private def tryNullable (allFirst : Bool) (xs : Array Node) :=
  byRuleE (fun t => rewriteCert t)
    (if allFirst then "re-concat-star-nullable1" else "re-concat-star-nullable2") (regexCat xs)

private def nullableCert {n m : Node} : Certified n m → Bool
  | .reConcatNullable _ _ p rest => staticSteps p && staticSteps rest
  | _ => false

private def nullableStep (allFirst : Bool) (xs : Array Node) (expected : Node) : Bool := Id.run do
  let some r := tryNullable allFirst xs | return false
  return nullableCert r.2 && replay r expected

#guard nullableStep true #[reAllStar, digitStar] reAllStar
#guard nullableStep false #[digitStar, reAllStar] reAllStar
-- The first candidate is not nullable. Keep looking for another pair.
#guard nullableStep true #[reAllStar, fiveRe, reAllStar, digitStar, digRange]
  (regexCat #[reAllStar, fiveRe, reAllStar, digRange])
#guard nullableStep false #[digRange, digitStar, reAllStar, fiveRe]
  (regexCat #[digRange, reAllStar, fiveRe])
#guard (tryNullable true #[reAllStar, fiveRe]).isNone
#guard (tryNullable false #[digitStar, reAllStar, x]).isNone
#guard (byRule "re-concat-star-nullable1" (regexCat #[reAllStar, digitStar])).isNone

end

section
open ArithBounds

private def substrAt (s i k : Node) := mkNode .STRING_SUBSTR #[s, i, k]

private def tryInclude (takePrefix : Bool) (n : Node) :=
  StringsRewriter.byRuleE (fun t => rewriteCert t)
    (if takePrefix then "str-substr-len-include-pre" else "str-substr-len-include") n

private def includeCert {n m : Node} : Certified n m → Bool
  | .substrInclude _ _ p rest => staticSteps p && staticSteps rest
  | _ => false

private def includeStep (takePrefix : Bool) (n expected : Node) : Bool := Id.run do
  let some r := tryInclude takePrefix n | return false
  return includeCert r.2 && replay r expected

#guard includeStep false (substrAt (concat #[lit "ab", str, u]) (int 1) (int 1))
  (substrAt (lit "ab") (int 1) (int 1))
#guard includeStep false (substrAt (concat #[str, u]) (int 0) (len str))
  (substrAt str (int 0) (len str))
#guard includeStep true (substrAt (concat #[str, u]) (int 0) (len str))
  (concat #[str, substrAt u (int 0) (sub (len str) (len str))])
#guard includeStep true (substrAt (concat #[lit "ab", str, u]) (int 0) (int 3))
  (concat #[lit "ab", substrAt (concat #[str, u]) (int 0) (sub (int 3) (len (lit "ab")))])
#guard Id.run do
  let a := Node.var "a" (.sequence .integer)
  let b := Node.var "b" (.sequence .integer)
  return includeStep true (substrAt (concat #[a, b]) (int 0) (len a))
    (concat #[a, substrAt b (int 0) (sub (len a) (len a))])
#guard (tryInclude false (substrAt (concat #[lit "a", str]) (int 1) (int 1))).isNone
#guard (tryInclude true (substrAt (concat #[lit "ab", str]) (int 0) (int 1))).isNone
#guard (tryInclude true (substrAt (concat #[str, u]) (int 1) (len str))).isNone
#guard (tryInclude true (substrAt (concat #[str, u, x]) (int 0) (len str))).isNone
#guard (tryInclude false (substrAt (concat #[str, u]) (int 0) str)).isNone

end

-- Replay every premise, including the reversed prefix and suffix
-- equations that supply the replacement rule's last two arguments.
private def replaceAt (s t r : Node) := mkNode .STRING_REPLACE #[s, t, r]
private def replaceAllAt (s t r : Node) := mkNode .STRING_REPLACE_ALL #[s, t, r]
private def findAt (s t : Node) (i : Int) := mkNode .STRING_INDEXOF #[s, t, int i]
private def hasText (s t : Node) := mkNode .STRING_CONTAINS #[s, t]

#guard staticRule "str-replace-find-base" (replaceAt (lit "abcb") (lit "b") str)
  (concat #[lit "a", str, lit "cb"])
#guard staticRule "str-replace-empty" (replaceAt u (lit "") str) (concat #[str, u])
#guard staticRule "str-replace-all-find" (replaceAllAt (lit "abcb") (lit "b") str)
  (concat #[lit "a", str, replaceAllAt (lit "cb") (lit "b") str])
#guard staticRule "str-replace-all-find-pre" (replaceAllAt (lit "bcb") (lit "b") str)
  (concat #[str, replaceAllAt (lit "cb") (lit "b") str])
#guard (byRule "str-replace-find-base" (replaceAt (lit "a") (lit "b") str)).isNone
#guard (byRule "str-replace-all-find" (replaceAllAt (lit "a") (lit "") str)).isNone
#guard (byRule "str-replace-empty" (replaceAt u (lit "") x)).isNone
#guard staticRule "str-replace-dual-ctn"
  (hasText (replaceAt (lit "ab") u (lit "bc")) (lit "b")) mkTrue
#guard staticRule "str-replace-dual-ctn-false"
  (hasText (lit "a") (replaceAt (lit "b") u (lit "c"))) mkFalse
#guard staticRule "str-repl-repl-src-inv-no-ctn3"
  (replaceAt (lit "a") (replaceAt u (lit "b") (lit "c")) v) (replaceAt (lit "a") u v)
#guard staticRule "str-repl-repl-dual-ite2" (replaceAt u (replaceAt u (lit "a") (lit "b")) v)
  (mkNode .ITE #[hasText u (lit "a"), u, v])
#guard staticRule "str-repl-repl-lookahead-id-simp" (replaceAt (replaceAt u (lit "ab") u) u (lit "b"))
  (replaceAt (replaceAt u (lit "ab") (lit "b")) u (lit "b"))
#guard staticRule "str-replace-substr-idx-single"
  (replaceAt (lit "a") (mkNode .STRING_SUBSTR #[u, x, int 3]) v)
  (replaceAt (lit "a") (mkNode .STRING_SUBSTR #[u, x,
    mkNode .ADD #[StringsRewriter.len (lit "a"), int 1]]) v)

#guard staticRule "str-indexof-no-contains" (findAt (lit "abc") (lit "a") 1) (int (-1))
#guard staticRule "str-indexof-find-emp" (findAt (lit "abc") (lit "") 3) (int 3)
#guard (byRule "str-indexof-find-emp" (findAt (lit "abc") (lit "") 4)).isNone
#guard staticRule "str-indexof-strip-prefix-len" (findAt (concat #[lit "a", lit "bc"]) (lit "c") 1)
  (mkNode .ADD #[mkNode .STRING_LENGTH #[lit "a"], findAt (lit "bc") (lit "c") 0])
#guard staticRule "str-indexof-strip-sym-len" (findAt (concat #[lit "a", lit "bc"]) (lit "c") 2)
  (mkNode .ADD #[StringsRewriter.len (lit "a"), findAt (lit "bc") (lit "c") 1])
#guard staticRule "str-indexof-eq-irr"
  (eqNode (findAt (lit "ab") u 1) (findAt (lit "cb") u 1)) mkTrue
#guard Id.run do
  let n := mkNode .STRING_INDEXOF_RE #[lit "abc", digitStar, int 1]
  let some r := StringsRewriter.byRuleE Rw.id "str-indexof-re-emp-re" n | return false
  return staticSteps r.2 && replay r (int 1)

#guard staticRule "str-substr-eq-empty" (eqNode substring (lit "")) (eqNode str (lit ""))
#guard staticRule "str-len-substr-in-range"
  (StringsRewriter.len (mkNode .STRING_SUBSTR #[lit "abc", int 1, int 2])) (int 2)
#guard staticRule "str-contains-strip-char-post"
  (hasText (concat #[lit "ab", lit "c"]) (lit "b")) (hasText (lit "ab") (lit "b"))
#guard staticRule "re-range-emp" (mkNode .REGEXP_RANGE #[lit "z", lit "a"]) (mkNode .REGEXP_NONE #[])

-- Sequences use a typed empty sequence in place of the empty string.
#guard Id.run do
  let xs := Node.var "xs" (.sequence .integer)
  let ys := unitOf x
  return staticRule "str-replace-empty" (replaceAt xs (.const (.emptySeq .integer)) ys)
    (concat #[ys, xs])

#guard staticRule "seq-rev-concat" (rev (concat #[str, lit "ab"])) (concat #[rev (lit "ab"), rev str])
#guard staticRule "seq-rev-concat" (rev (concat #[str, lit "ab", str, lit "c"]))
  (concat #[rev (lit "c"), rev (concat #[str, lit "ab", str])])
#guard staticRule "seq-rev-concat" (rev (seqOf #[x, y, int 0]))
  (concat #[rev (unitOf (int 0)), rev (seqOf #[x, y])])
#guard Id.run do
  let ty := TypeNode.sequence (.datatype "D" (.cons "D" (.sum .unit .null) .nil))
  let s := Node.var "s" ty
  let t := Node.var "t" ty
  return staticRule "seq-rev-concat" (rev (concat #[s, t])) (concat #[rev t, rev s])
#guard (byRule "seq-rev-concat" (rev (concat #[str, unitOf x, str]))).isNone
#guard (byRule "seq-rev-concat" (rev (concat #[str]))).isNone

private def flattenRegex (n expected : Node) : Bool := Id.run do
  let some r := StringsRewriter.rewriteAndOrFlatten (fun t => rewriteCert t) n | return false
  return staticSteps r.2 && replay r expected

open StringsRewriter in
#guard flattenRegex (mkNode .REGEXP_UNION #[digRange, reAllStar, digitStar]) reAllStar
open StringsRewriter in
#guard flattenRegex (mkNode .REGEXP_INTER #[digitStar, reAllStar]) digitStar
open StringsRewriter in
#guard flattenRegex (mkNode .REGEXP_INTER #[reAllStar, digRange, reAllStar, digitStar])
  (mkNode .REGEXP_INTER #[digRange, digitStar])
open StringsRewriter in
#guard flattenRegex (mkNode .REGEXP_INTER #[reAllStar, reAllStar]) reAllStar

-- Reuse the certificate for the selected pair, both on its own and
-- after grouping it with the other operands. Union reverses inclusion.
open StringsRewriter in
#guard Id.run do
  let some r := reInterUnionInclusion (ReIncl.node false digitStar digRange) | return false
  return staticSteps r.2 && replay r reAllStar

open StringsRewriter in
#guard Id.run do
  let neg := fun r => mkNode .REGEXP_COMPLEMENT #[r]
  let n := mkNode .REGEXP_INTER #[digRange, neg emptyRe, neg digitStar]
  let some r := reInterUnionInclusion n | return false
  return staticSteps r.2 && replay r (mkNode .REGEXP_INTER #[reNone, neg emptyRe])

open StringsRewriter in
#guard Id.run do
  let g := mkNode .REGEXP_CONCAT #[reAllStar, ReConcat.literal str, reAllStar]
  if (reInterUnionInclusion (ReIncl.node true g emptyRe)).isSome then return false
  let eps := mkNode .REGEXP_CONCAT #[emptyRe, emptyRe]
  let some r := reInterUnionInclusion (ReIncl.node true eps emptyRe) | return false
  return replay r reNone

private def fromInt (t : Node) := mkNode .STRING_ITOS #[t]
private def inclusion (s g : Node) : Bool := Id.run do
  let some r := StringsRewriter.inReInclusion (StringsInference.mem s g) | return false
  return staticSteps r.2 && replay r mkTrue

-- Nonnegativity changes the generalized language from zero or more digits to one or more.
#guard inclusion (fromInt x) digitStar
#guard inclusion (fromInt (StringsRewriter.len str)) (mkNode .REGEXP_CONCAT #[StringsRewriter.digRange, digitStar])
#guard Id.run do
  let a := Node.const (.string [97])
  let s := mkNode .STRING_CONCAT #[a, str, fromInt x]
  let g := mkNode .REGEXP_CONCAT #[mkNode .STRING_TO_REGEXP #[a], StringsRewriter.reAllStar, digitStar]
  return inclusion s g
#guard (StringsRewriter.inReInclusion (StringsInference.mem (fromInt x) StringsRewriter.reNone)).isNone
#guard (StringsRewriter.inReInclusion (StringsInference.mem (fromInt (.boundVar "x" .integer)) digitStar)).isNone

#guard Id.run do
  let n := eqNode (StringsRewriter.len longer)
    (mkNode .ADD #[int 1, StringsRewriter.len str])
  let some r := ArithEntail.proveEq n | return false
  return staticSteps r.2 && replay r mkTrue
#guard (ArithEntail.proveEq (eqNode x y)).isNone
#guard (ArithEntail.proveEq (mkNode .LEQ #[x, x])).isNone
#guard Id.run do
  let some r := StringsRewriter.ctnLenIneq (mkNode .STRING_CONTAINS #[str, longer]) | return false
  return staticSteps r.2 && replay r mkFalse
#guard (StringsRewriter.ctnLenIneq (mkNode .STRING_CONTAINS #[str, str])).isNone

#guard Id.run do
  let n := mkNode .STRING_UPDATE #[str, int 0, mkNode .STRING_REV #[str]]
  let some r := StringsRewriter.rewriteUpdate (fun t => rewriteCert t) n | return false
  return staticSteps r.2 && replay r (mkNode .STRING_REV #[str])
#guard Id.run do
  let n := mkNode .STRING_UPDATE #[str, int (-1), str]
  let some r := StringsRewriter.rewriteUpdate (fun t => rewriteCert t) n | return false
  return staticSteps r.2 && replay r str

#guard (Preprocess.iteLemma (iteNode p x q)).isNone
#guard (Preprocess.purifyLemma (mkNode .NOT #[x])).isNone
#guard (Preprocess.arithPpRewrite (mkNode .ABS #[p])).isNone
#guard (Preprocess.arithPpRewrite (mkNode .INTS_DIVISION_TOTAL #[x, int 0])).isNone
#guard Id.run do
  let n := mkNode .AND #[mkNode .AND #[p, q], p, mkTrue]
  let m := mkNode .AND #[q, p]
  let some r := Preprocess.andReorg n m | return false
  let .semantic .reorg .. := r.2 | return false
  let .ok steps := Proof.emitProof r Preprocess.preprocessExt | return false
  return r.1 == m && Proof.nodeArgs steps && Proof.proves steps n m

-- ACI and absorption keep the entire equation as a node for the shared
-- printer. An early conflict can leave a large, untouched operand here.
#guard Id.run do
  let n := mkNode .AND #[p, mkFalse, q]
  let some r := byAbsorb n mkFalse | return false
  let .ok #[{ args := [.node e], .. }] := Proof.emitProof r | return false
  if h : Absorb.check n mkFalse = true then
    let back : Rw mkFalse := ⟨n, .static .absorb (Absorb.Ok.of_check_symm h) (.refl n)⟩
    return e == eqNode n mkFalse && replay r mkFalse && replay back n
  return false

#guard Id.run do
  let n := mkNode .AND #[p, p]
  let some r := byAci n p | return false
  let .ok #[{ args := [.node e], .. }] := Proof.emitProof r | return false
  return e == eqNode n p && replay r p

-- Reversal should retain the forward derivation until proof export.
#guard Id.run do
  let n := notNode (notNode p)
  let some r := byRule "bool-double-not-elim" n | return false
  let some back := Rw.reverse p r | return false
  let .symm .. := back.2 | return false
  return replay back n && (Rw.reverse q r).isNone

-- A minimum or maximum of the limits falsifies every disjunct.
private def checkBounds (v : Node) (lits : Array Node) : Bool := Id.run do
  let some (_, small, bds) := QuantifiersRewriter.ineqVar #[v] lits | return false
  let some chain := QuantifiersRewriter.ineqChain v small bds | return false
  let n := QuantifiersRewriter.substitute v chain.t (mkNode .OR lits)
  let some r := chain.falsify n | return false
  return staticSteps r.2 && replay r mkFalse && (chain.falsify (mkNode .OR #[p, q])).isNone

private def ge (a b : Node) := mkNode .GEQ #[a, b]

-- Check the certificate first and replay the separately printed proof.
private def learned (l : Node) : Bool := Id.run do
  let some r := Preprocess.staticLemma l | return false
  let .ok steps := Proof.emitProof r Preprocess.preprocessExt | return false
  return r.1 == l && staticSteps r.2 &&
    Proof.nodeArgs steps && Proof.proves steps mkTrue l

private def imp (a b : Node) := mkNode .IMPLIES #[a, b]
private def le (a b : Node) := mkNode .LEQ #[a, b]
private def z : Node := .var "z" .integer
private def oneHalf : Node := .const (.rational (mkRat 1 2))
private def path₁ := andNode (eqNode x y) (eqNode y z)
private def path₂ := andNode (eqNode (int 1) z) (eqNode x (int 1))

#guard learned (imp (orNode path₁ path₂) (eqNode x z))
#guard learned (imp (orNode (andNode (eqNode y x) (eqNode z y)) path₂) (eqNode x z))
#guard (Preprocess.staticLemma (imp (orNode path₁ path₂) (eqNode x y))).isNone
#guard (Preprocess.staticLemma (imp (orNode path₁ (andNode (eqNode x y) (eqNode p q))) (eqNode x z))).isNone
#guard learned (ge (iteNode p (int 2) (int 4)) (int 2))
#guard learned (ge (iteNode (ge x z) x z) z)
#guard learned (le (iteNode (ge x z) z x) z)
#guard learned (imp (ge x (int 5)) (ge (iteNode p x (int 3)) (int 3)))
#guard learned (imp (andNode (ge x (int 5)) (ge z (int 2))) (ge (iteNode p x z) (int 2)))
#guard learned (imp (le x (int 2)) (le (iteNode p (int 3) x) (int 3)))
#guard learned (imp (ge realX oneHalf) (ge (iteNode p realX half) half))
#guard learned (imp (le realX half) (le (iteNode p oneHalf realX) oneHalf))
#guard (Preprocess.staticLemma (imp (ge x (int 2)) (ge (iteNode p x (int 5)) (int 3)))).isNone
#guard (Preprocess.staticLemma (imp (ge x (int 2)) (ge (iteNode p x z) (int 2)))).isNone
#guard (Preprocess.staticLemma (imp (le x (int 2)) (ge (iteNode p x (int 5)) (int 2)))).isNone
#guard (Preprocess.staticLemma (imp (ge x (int 2)) (ge (iteNode x x (int 5)) (int 2)))).isNone

private def boundI := mkBoundVar "i" .integer
private def boundR := mkBoundVar "r" .real
#guard checkBounds boundI #[ge boundI x, notNode (ge y boundI), eqNode boundI (int 2)]
#guard checkBounds boundI #[ge x boundI, notNode (ge boundI y), eqNode boundI (int 2)]
#guard checkBounds boundR #[ge boundR realX, eqNode boundR half]
#guard checkBounds boundR #[ge half boundR, ge realX boundR]
#guard (QuantifiersRewriter.ineqVar #[boundI] #[ge boundI x, ge x boundI]).isNone

-- Pulling a quantifier under an outer binder can leave an unrelated
-- variable free. The renaming must still reject capture.
#guard Id.run do
  let a := mkBoundVar "a" .integer
  let b := mkBoundVar "b" .integer
  let z := mkBoundVar "z" .integer
  let n := forallNode #[a] (eqNode a z)
  let some r := Rw.alpha n [a] [b] | return false
  let .static (.quantAlpha ..) .. := r.2 | return false
  return replay r (forallNode #[b] (eqNode b z)) &&
    (Rw.alpha n [a] [z]).isNone && (Rw.alpha n [z] [b]).isNone

#guard staticRule "bool-and-conf" (mkNode .AND #[q, p, mkTrue, notNode p, q]) mkFalse
#guard staticRule "bool-and-conf2" (mkNode .AND #[notNode p, p]) mkFalse
#guard staticRule "bool-or-taut" (mkNode .OR #[p, notNode p]) mkTrue
#guard staticRule "bool-or-taut2" (mkNode .OR #[q, notNode p, mkFalse, p, q]) mkTrue
#guard staticRule "bool-or-and-distrib" (mkNode .OR #[mkNode .AND #[p, q], mkTrue])
  (mkNode .AND #[mkNode .OR #[p, mkTrue], mkNode .OR #[q, mkTrue]])
#guard staticRule "bool-or-and-distrib" (mkNode .OR #[mkNode .AND #[p, q, p], q, p])
  (mkNode .AND #[mkNode .OR #[p, q, p], mkNode .OR #[mkNode .AND #[q, p], q, p]])

-- Typed set arguments are emitted only when exporting these certificates.
private def emptyStep (r : EmptySetRule) (a : Node) (n expected : Node) : Bool := Id.run do
  let some rw := SetsRewriter.byEmptyRule r a (some .integer) n | return false
  let .static (.setsEmpty ..) .. := rw.2 | return false
  return replay rw expected

private def s : Node := .var "s" (.set .integer)
private def e : Node := .const (.emptySet .integer)

#guard emptyStep .unionL s (mkNode .SET_UNION #[e, s]) s
#guard emptyStep .unionR s (mkNode .SET_UNION #[s, e]) s
#guard emptyStep .interL s (mkNode .SET_INTER #[e, s]) e
#guard emptyStep .interR s (mkNode .SET_INTER #[s, e]) e
#guard emptyStep .minusL s (mkNode .SET_MINUS #[e, s]) e
#guard emptyStep .minusR s (mkNode .SET_MINUS #[s, e]) s
#guard emptyStep .minusSelf s (mkNode .SET_MINUS #[s, s]) e
#guard emptyStep .isEmpty s (mkNode .SET_IS_EMPTY #[s]) (eqNode s e)
#guard emptyStep .member x (mkNode .SET_MEMBER #[x, e]) mkFalse
#guard emptyStep .eqSingleton x (eqNode e (mkNode .SET_SINGLETON #[x])) mkFalse
#guard (SetsRewriter.byEmptyRule .isEmpty s (some .boolean) (mkNode .SET_IS_EMPTY #[s])).isNone
#guard (SetsRewriter.byEmptyRule .member p (some .integer) (mkNode .SET_MEMBER #[p, e])).isNone

private def setNe (a b : Node) : Bool := Id.run do
  let some r := SetsRewriter.eqDistinctConsts a b (eqNode a b) | return false
  let .setNe .. := r.2 | return false
  return staticSteps r.2 && replay r mkFalse

private def intSet (xs : List Int) := SetsRewriter.elementsToSet .integer (xs.map int)

private def evalSet (k : Kind) (a b expected : Node) : Bool := Id.run do
  let some r := SetsRewriter.evalOp (mkNode k #[a, b]) | return false
  let .static .setsEval .. := r.2 | return false
  return replay r expected

private def singleSet (a : Node) := mkNode .SET_SINGLETON #[a]

-- Membership in a sequence of sets distinguishes missing elements.
-- A permutation of one enumeration is not a mismatch.
private def pairSet (a b : Node) := mkNode .SET_UNION #[singleSet a, singleSet b]

#guard SeqEval.compareSets? .integer (pairSet x (int 0)) (singleSet (int 1)) == some true
#guard SeqEval.compareSets? .integer (singleSet (int 1)) (pairSet x (int 0)) == some true
#guard SeqEval.compareSets? .integer (pairSet x (int 0)) (pairSet (.var "y" .integer) (int 1)) == some false
-- The reverse test compares 1 with x + 1. It finds no evidence of a difference.
#guard SeqEval.compareSets? .integer (pairSet (int 0) y) (singleSet (int 1)) == some true
#guard SeqEval.compareSets? .integer (singleSet (int 1)) (pairSet (int 0) y) == some true
#guard SeqEval.compareSets? .integer (singleSet y) (singleSet (int 1)) == some false
#guard SeqEval.compareSets? .integer (pairSet x (int 0)) (pairSet (int 0) x) == some false
#guard SeqEval.compareSets? .integer (pairSet x x) (singleSet x) == some false
#guard SeqEval.compareSets? .integer (mkNode .SET_UNION #[singleSet x, e]) e == some true
#guard seqEvalStep (StrConcat.contains (unitOf (pairSet x (int 0))) (unitOf (singleSet (int 1)))) mkFalse
#guard seqEvalStep (StrConcat.contains (unitOf (singleSet (unitOf (int 1))))
  (unitOf (pairSet (unitOf x) (unitOf (int 0))))) mkFalse
#guard SeqEval.compareSets? .integer (singleSet x) (singleSet y) == some false
#guard SeqEval.compareSets? .integer (singleSet x) e == some true
#guard SeqEval.compareSets? .integer e (singleSet x) == some true
#guard seqEvalStep (StrConcat.contains (unitOf (singleSet x)) (unitOf e)) mkFalse
#guard seqEvalStep (StrConcat.contains (unitOf (singleSet (unitOf (int 1))))
  (unitOf (singleSet (unitOf (int 2))))) mkFalse
#guard seqEvalStep (StrConcat.contains (seqOf #[intSet [0], intSet [1, 2]])
  (unitOf (intSet [1, 3]))) mkFalse
#guard seqEvalStep (StrConcat.contains (unitOf (singleSet (intSet [0, 1])))
  (unitOf (singleSet (intSet [1])))) mkFalse

-- Symbolic set members can occur inside another set or a longer sequence.
#guard Id.run do
  let a := singleSet (pairSet x (int 0))
  let b := singleSet (singleSet (int 1))
  let c := singleSet (pairSet (.var "y" .integer) (int 1))
  return SeqEval.compareSets? (.set .integer) a b == some true &&
    SeqEval.compareSets? (.set .integer) b a == some true &&
    SeqEval.compareSets? (.set .integer) a c == some false &&
    seqEvalStep (StrConcat.indexOf (seqOf #[a, b]) (unitOf b) (int 0)) (int 1)

-- The first pair may agree. A difference at the second unit still counts.
#guard Id.run do
  let a := seqOf #[singleSet x, singleSet (int 0)]
  let b := seqOf #[singleSet (.var "y" .integer), singleSet (int 1)]
  let c := seqOf #[singleSet (.var "y" .integer), singleSet (int 0)]
  let T := TypeNode.sequence (.set .integer)
  return SeqEval.compareValue? T a b == some true &&
    SeqEval.compareValue? T a c == some false &&
    SeqEval.compareSets? T (singleSet a) (singleSet b) == some true &&
    SeqEval.compareSets? T (singleSet a) (singleSet c) == some false &&
    seqEvalStep (StrConcat.contains (unitOf (singleSet a)) (unitOf (singleSet b))) mkFalse

-- Distinct set variables block non-inclusion, including beneath a singleton.
#guard Id.run do
  let T := TypeNode.set .integer
  let t := Node.var "t" T
  let u := Node.boundVar "u" T
  return (SeqEval.compareValue? T s t).isNone &&
    (SeqEval.compareValue? T u e).isNone &&
    (SeqEval.compareValue? T (singleSet x) u).isNone &&
    (SeqEval.compareValue? (.set T) (singleSet s) (singleSet t)).isNone &&
    SeqEval.compareValue? T u u == some false

-- A witness in one direction cannot override a blocked reverse test.
#guard Id.run do
  let T := TypeNode.set (.set .integer)
  let a := pairSet (singleSet (int 0)) s
  let b := singleSet (singleSet (int 1))
  return (SeqEval.compareValue? T a b).isNone &&
    (SeqEval.compareValue? T b a).isNone

-- A blocked first unit prevents a later mismatch from deciding the search.
#guard Id.run do
  let T := TypeNode.set .integer
  let a := seqOf #[s, singleSet (int 0)]
  let b := seqOf #[.var "t" T, singleSet (int 1)]
  let c := seqOf #[s, singleSet (int 1)]
  return (SeqEval.compareValue? (.sequence T) a b).isNone &&
    (StringsRewriter.seqEval (StrConcat.indexOf (seqOf #[a, b]) (unitOf b) (int 0))).isNone &&
    seqEvalStep (StrConcat.indexOf (seqOf #[a, c]) (unitOf c) (int 0)) (int 1)

-- The same rule applies to opaque sets, including intersections and
-- differences. The search cannot use the later mismatch.
#guard Id.run do
  let t := Node.var "t" (.set .integer)
  let b := seqOf #[singleSet (int 5), singleSet (int 1)]
  return [mkNode .SET_INTER #[s, t], mkNode .SET_MINUS #[s, t], iteNode p s t].all fun u =>
    let a := seqOf #[u, singleSet (int 0)]
    (SeqEval.compareValue? (.sequence (.set .integer)) a b).isNone &&
    (StringsRewriter.seqEval (StrConcat.indexOf (seqOf #[a, b]) (unitOf b) (int 0))).isNone

-- Descend through constructor fields and containers in either order.
#guard Id.run do
  let field := fun n => DtRewrite.mkTupleNode [singleSet (int n), x]
  let elem := fun n => DtRewrite.mkTupleNode [x, unitOf (field n)]
  let a := singleSet (elem 0)
  let b := singleSet (elem 1)
  return SeqEval.mismatch a b && SeqEval.mismatch b a &&
    seqEvalStep (StrConcat.contains (unitOf a) (unitOf b)) mkFalse

-- An arithmetic expression is not a literal. The next unit can decide the search.
#guard Id.run do
  let T := TypeNode.sequence (.set .integer)
  let a := seqOf #[singleSet y, singleSet (int 0)]
  let b := seqOf #[singleSet (int 5), singleSet (int 1)]
  let c := seqOf #[singleSet (int 5), singleSet (int 0)]
  return SeqEval.compareValue? T a b == some true &&
    SeqEval.compareValue? T b a == some true &&
    SeqEval.compareValue? T a c == some false &&
    seqEvalStep (StrConcat.indexOf (seqOf #[a, b]) (unitOf b) (int 0)) (int 1) &&
    (StringsRewriter.seqEval (StrConcat.indexOf (seqOf #[a, c]) (unitOf c) (int 0))).isNone

-- Compare tuple fields in order, including a symbolic first field.
#guard Id.run do
  let a := DtRewrite.mkTupleNode [y, int 0]
  let b := DtRewrite.mkTupleNode [int 5, int 1]
  let c := DtRewrite.mkTupleNode [int 5, int 0]
  return !DtRewrite.opaqueHead a && !DtRewrite.opaqueHead (DtRewrite.mkTupleNode []) &&
    DtRewrite.clash? a b == some true && DtRewrite.clash? a c == some false &&
    seqEvalStep (StrConcat.contains (unitOf a) (unitOf b)) mkFalse

#guard DtRewrite.clash? (mkNode .MULT #[x, z, int 2]) (int 3) == some false
#guard DtRewrite.clash? half (mkNode .ADD #[realX, half]) == some false
#guard DtRewrite.clash? (notNode p) mkTrue == some false
#guard DtRewrite.clash? (concat #[str, lit "x"]) (lit "x") == some false
#guard DtRewrite.clash? (bv 8 0) (mkNode .BITVECTOR_NOT #[word]) == some false
#guard (DtRewrite.clash? (mkNode .ADD #[x]) (int 1)).isNone
#guard (DtRewrite.clash? (int 1) (mkNode .ADD #[x])).isNone

-- A successful first direction cannot mask an unsupported reverse comparison.
#guard Id.run do
  let a := pairSet mkTrue (mkNode .DISTINCT #[x, z])
  let b := singleSet mkFalse
  return (SeqEval.compareSets? .boolean a b).isNone &&
    (SeqEval.compareSets? (.set .boolean) (singleSet a) (singleSet b)).isNone &&
    (SeqEval.compareValue? (.sequence (.set .boolean))
      (seqOf #[a, singleSet mkTrue]) (seqOf #[b, b])).isNone

#guard Id.run do
  let a := mkNode .SET_UNION #[intSet [1], intSet [2]]
  let b := mkNode .SET_UNION #[intSet [2], intSet [1]]
  return (StringsRewriter.seqEval (StrConcat.contains (unitOf a) (unitOf b))).isNone

#guard evalSet .SET_UNION (intSet [1, 2]) (intSet [2, 3]) (intSet [1, 2, 3])
#guard evalSet .SET_INTER (intSet [1, 2, 3]) (intSet [2, 3, 4]) (intSet [2, 3])
#guard evalSet .SET_MINUS (intSet [1, 2, 3]) (intSet [2, 3, 4]) (intSet [1])
#guard evalSet .SET_INTER (intSet [1]) (intSet [2]) e
#guard evalSet .SET_MINUS (intSet [1]) e (intSet [1])
#guard evalSet .SET_INTER (singleSet (bv 4 1)) (singleSet (bv 4 2)) (.const (.emptySet (.bitVector 4)))
#guard evalSet .SET_MINUS (singleSet (intSet [1, 2])) (singleSet (intSet [1])) (singleSet (intSet [1, 2]))
#guard evalSet .SET_INTER (singleSet e) (singleSet (intSet [1])) (.const (.emptySet (.set .integer)))
#guard evalSet .SET_MINUS (singleSet (intSet [1])) (singleSet (intSet [1])) (.const (.emptySet (.set .integer)))

-- A different enumeration of the same inner set cannot witness a missing element.
#guard Id.run do
  let a := singleSet (mkNode .SET_UNION #[intSet [1], intSet [2]])
  let b := singleSet (mkNode .SET_UNION #[intSet [2], intSet [1]])
  return !SetEval.check (mkNode .SET_MINUS #[a, b]) a

#guard !SetEval.check (mkNode .SET_MINUS #[intSet [1], intSet [2]]) e
#guard !SetEval.check (mkNode .SET_INTER #[intSet [1], intSet [2]]) (intSet [1])
#guard !SetEval.check (mkNode .SET_UNION #[intSet [1], intSet [1]])
  (mkNode .SET_UNION #[intSet [1], intSet [1]])
#guard !SetEval.check (mkNode .SET_UNION #[intSet [1], singleSet mkTrue]) (intSet [1])

-- A singleton can be moved in front of a singleton or a longer normal tail.
private def swapUnion (xs : List Int) : Bool := Id.run do
  let expected := intSet xs
  let #[a, b] := expected.getChildren | return false
  let some r := SetsRewriter.evalOp (mkNode .SET_UNION #[b, a]) | return false
  return staticSteps r.2 && replay r expected

#guard swapUnion [1, 2]
#guard swapUnion [1, 2, 3]

#guard Id.run do
  let r := rewriteCert (mkNode .DISTINCT #[intSet [1], e, intSet [2]])
  let .semantic .distinctElim .. := r.2 | return false
  return staticSteps r.2 && replay r mkTrue

#guard seqNe (unitOf (intSet [1])) (unitOf (intSet [2]))
#guard setNe e (intSet [1])
#guard setNe (intSet [1]) (intSet [2])
#guard setNe (intSet [3, 2, 1]) (intSet [3, 1])
#guard setNe (intSet [3, 2]) (intSet [3, 2, 1])
#guard setNe (intSet [3, 2]) (intSet [2, 1])
#guard setNe (mkNode .SET_SINGLETON #[intSet [1]]) (mkNode .SET_SINGLETON #[intSet [2]])
#guard (SetsRewriter.eqDistinctConsts e e (eqNode e e)).isNone
#guard (SetsRewriter.eqDistinctConsts e (intSet [1]) (eqNode e e)).isNone
#guard (SetsRewriter.eqDistinctConsts e (mkNode .SET_SINGLETON #[mkTrue])
  (eqNode e (mkNode .SET_SINGLETON #[mkTrue]))).isNone

private def bit : Node := .var "bit" (.bitVector 1)
private def zero := bv 1 0
private def one := bv 1 1
private def bvIte (c t e : Node) := mkNode .BITVECTOR_ITE #[c, t, e]

#guard staticRule "bv-ite-const-cond-1" (bvIte one word (bv 8 0)) word
#guard staticRule "bv-ite-const-cond-2" (bvIte zero word (bv 8 0)) (bv 8 0)
#guard staticRule "bv-ite-const-children-1" (bvIte bit zero one) (mkNode .BITVECTOR_NOT #[bit])
#guard staticRule "bv-ite-const-children-2" (bvIte bit one zero) bit
#guard staticRule "bv-ite-width-one" (iteNode (eqNode bit one) one zero) bit
#guard staticRule "bv-ite-width-one-not" (iteNode (eqNode bit zero) one zero) (mkNode .BITVECTOR_NOT #[bit])
#guard staticRule "bv-comp-eliminate" (mkNode .BITVECTOR_COMP #[word, bv 8 1])
  (iteNode (eqNode word (bv 8 1)) one zero)
#guard (byRule "bv-ite-const-cond-1" (bvIte (bv 2 1) word word)).isNone

-- Rotation amounts are reduced modulo the width of the symbolic operand.
private def rot (k : Kind) (i : Int) (a : Node) := mkIndexedNode k #[i] #[a]

#guard evals (mkNode .BITVECTOR_SIZE #[word]) (int 8)
#guard
  let p := Pat.app .BITVECTOR_SIZE [.var 0]
  p.foldBvSize #[some (.node (extract 6 2 word))] matches .const (.integer 5)
#guard
  let p := Pat.app .BITVECTOR_SIZE [.var 0]
  p.foldBvSize #[some (.node (extract 8 0 word))] matches .app .BITVECTOR_SIZE [.var 0]
#guard evals (mkNode .INTS_MODULUS #[int (-3), int 8]) (int 5)
#guard evals (mkNode .SUB #[int 1, int 3]) (int (-2))
#guard (RuleSpec.evalStatic (mkNode .INTS_MODULUS #[int 3, int 0])).isNone
#guard (RuleSpec.evalStatic (mkNode .BITVECTOR_SIZE #[x])).isNone
#guard staticRule "bv-rotate-left-eliminate-1" (rot .BITVECTOR_ROTATE_LEFT 11 word)
  (cat #[extract 4 0 word, extract 7 5 word])
#guard staticRule "bv-rotate-right-eliminate-1" (rot .BITVECTOR_ROTATE_RIGHT 3 word)
  (cat #[extract 2 0 word, extract 7 3 word])
#guard staticRule "bv-rotate-left-eliminate-2" (rot .BITVECTOR_ROTATE_LEFT 0 word) word
#guard staticRule "bv-rotate-right-eliminate-2" (rot .BITVECTOR_ROTATE_RIGHT 16 word) word
#guard staticRule "bv-rotate-left-eliminate-2" (rot .BITVECTOR_ROTATE_LEFT 3 bit) bit
#guard (byRule "bv-rotate-left-eliminate-1" (rot .BITVECTOR_ROTATE_LEFT 8 word)).isNone
#guard (byRule "bv-rotate-right-eliminate-2" (rot .BITVECTOR_ROTATE_RIGHT 3 word)).isNone
#guard (TRule.bvRotateLeftEliminate2.lhs [word, x]).isNone
#guard (byRule "bv-rotate-right-eliminate-2" (rot .BITVECTOR_ROTATE_RIGHT 0 x)).isNone

-- Literal widths and values may both be bound by the match.
#guard staticRule "bv-shl-by-const-0" (mkNode .BITVECTOR_SHL #[word, bv 8 0]) word
#guard staticRule "bv-shl-by-const-1" (mkNode .BITVECTOR_SHL #[word, bv 8 3])
  (cat #[extract 4 0 word, bv 3 0])
#guard staticRule "bv-shl-by-const-2" (mkNode .BITVECTOR_SHL #[word, bv 8 8]) (bv 8 0)
#guard staticRule "bv-redor-eliminate" (mkNode .BITVECTOR_REDOR #[word])
  (mkNode .BITVECTOR_NOT #[mkNode .BITVECTOR_COMP #[word, bv 8 0]])
#guard staticRule "bv-redand-eliminate" (mkNode .BITVECTOR_REDAND #[word])
  (mkNode .BITVECTOR_COMP #[word, bv 8 255])
#guard staticRule "bv-extract-whole" (extract 7 0 word) word
#guard staticRule "bv-extract-extract" (extract 3 1 (extract 6 2 word)) (extract 5 3 word)
#guard staticRule "bv-zero-extend-eliminate" (mkIndexedNode .BITVECTOR_ZERO_EXTEND #[3] #[word])
  (cat #[bv 3 0, word])

-- Division by zero yields all ones. Remainder by zero returns the dividend.
private def bin (k : Kind) (a b : Node) := mkNode k #[a, b]
private def extend (k : Kind) (i : Int) (a : Node) := mkIndexedNode k #[i] #[a]

#guard evals (bin .BITVECTOR_UDIV (bv 4 11) (bv 4 3)) (bv 4 3)
#guard evals (bin .BITVECTOR_UREM (bv 4 11) (bv 4 3)) (bv 4 2)
#guard evals (bin .BITVECTOR_UDIV (bv 4 11) (bv 4 0)) (bv 4 15)
#guard evals (bin .BITVECTOR_UREM (bv 4 11) (bv 4 0)) (bv 4 11)
#guard evals (bin .BITVECTOR_UDIV zero zero) one
#guard evals (bin .BITVECTOR_UREM one zero) one
#guard evals (bin .BITVECTOR_SLT one zero) mkTrue
#guard evals (bin .BITVECTOR_SLT (bv 4 8) (bv 4 15)) mkTrue
#guard evals (bin .BITVECTOR_SLT (bv 4 7) (bv 4 8)) mkFalse
#guard evals (extend .BITVECTOR_SIGN_EXTEND 7 one) (bv 8 255)
#guard evals (extend .BITVECTOR_SIGN_EXTEND 4 (bv 4 10)) (bv 8 250)
#guard evals (extend .BITVECTOR_SIGN_EXTEND 0 (bv 4 10)) (bv 4 10)
#guard evals (extend .BITVECTOR_SIGN_EXTEND 4 (bv 4 7)) (bv 8 7)
#guard evals (extend .BITVECTOR_ZERO_EXTEND 4 (bv 4 10)) (bv 8 10)
#guard (RuleSpec.evalStatic (extend .BITVECTOR_SIGN_EXTEND (-1) bits)).isNone
#guard (RuleSpec.evalStatic (extend .BITVECTOR_ZERO_EXTEND 4294967292 bits)).isNone
#guard (RuleSpec.evalStatic (bin .BITVECTOR_UDIV bits one)).isNone
#guard (RuleSpec.evalStatic (bin .BITVECTOR_AND bits zero)).isNone

#guard evals (bin .BITVECTOR_SUB (bv 4 1) (bv 4 3)) (bv 4 14)
#guard evals (bin .BITVECTOR_SHL bits (bv 4 2)) (bv 4 12)
#guard evals (bin .BITVECTOR_SHL bits (bv 4 4)) (bv 4 0)
#guard evals (bin .BITVECTOR_LSHR bits (bv 4 2)) (bv 4 3)
#guard evals (bin .BITVECTOR_LSHR bits bits) (bv 4 0)
#guard evals (bin .BITVECTOR_ASHR (bv 4 9) (bv 4 1)) (bv 4 12)
#guard evals (bin .BITVECTOR_ASHR (bv 4 9) bits) bits
#guard evals (bin .BITVECTOR_ASHR (bv 4 7) bits) (bv 4 0)
#guard evals (extend .BITVECTOR_REPEAT 3 (bv 2 2)) (bv 6 42)
#guard (RuleSpec.evalStatic (extend .BITVECTOR_REPEAT (-1) bits)).isNone
#guard (RuleSpec.evalStatic (bin .BITVECTOR_LSHR bits one)).isNone
#guard (RuleSpec.evalStatic (bin .BITVECTOR_ASHR (bv 64 1) (bv 64 4294967296))).isNone

-- Power-of-two rules need both the test and the logarithm, including
-- logarithms nested inside a subtraction in the remainder rule.
#guard staticRule "bv-udiv-pow2-not-one" (bin .BITVECTOR_UDIV word (bv 8 4))
  (cat #[bv 2 0, extract 7 2 word])
#guard staticRule "bv-urem-pow2-not-one" (bin .BITVECTOR_UREM word (bv 8 4))
  (cat #[bv 6 0, extract 1 0 word])
#guard (byRule "bv-urem-pow2-not-one" (bin .BITVECTOR_UREM word (bv 8 3))).isNone

#guard evals (bin .XOR mkTrue mkFalse) mkTrue
#guard evals (mkNode .AND #[mkTrue, mkFalse, mkTrue]) mkFalse
#guard evals (mkNode .OR #[mkFalse, mkTrue, mkFalse]) mkTrue
#guard evals (mkNode .BITVECTOR_AND #[bits, bv 4 11, bv 4 6]) (bv 4 2)
#guard evals (mkNode .BITVECTOR_OR #[bv 4 1, bv 4 4, bv 4 8]) (bv 4 13)
#guard evals (mkNode .BITVECTOR_XOR #[bits, bv 4 3, bv 4 6]) (bv 4 10)
#guard evals (mkNode .BITVECTOR_ADD #[bits, bits, bv 4 3]) (bv 4 1)
#guard evals (mkNode .BITVECTOR_MULT #[bits, bv 4 3, bv 4 2]) (bv 4 10)

-- These rules introduce nested conditionals over extracted signs and
-- unsigned arithmetic. Every intermediate certificate should be static.
#guard staticRule "bv-sdiv-eliminate" (bin .BITVECTOR_SDIV (bv 4 11) (bv 4 2)) (bv 4 14)
#guard staticRule "bv-srem-eliminate" (bin .BITVECTOR_SREM (bv 4 11) (bv 4 2)) (bv 4 15)
#guard staticRule "bv-sdiv-eliminate" (bin .BITVECTOR_SDIV (bv 4 8) bits) (bv 4 8)
#guard staticRule "bv-srem-eliminate" (bin .BITVECTOR_SREM (bv 4 11) (bv 4 0)) (bv 4 11)

-- Signed modulus has two additions with different first operands.
#guard staticRule "bv-smod-eliminate" (bin .BITVECTOR_SMOD (bv 4 11) (bv 4 3)) (bv 4 1)
#guard staticRule "bv-smod-eliminate" (bin .BITVECTOR_SMOD (bv 4 5) (bv 4 13)) (bv 4 15)
#guard staticRule "bv-smod-eliminate" (bin .BITVECTOR_SMOD bits (bv 4 0)) bits
#guard staticRule "bv-uaddo-eliminate" (bin .BITVECTOR_UADDO bits (bv 4 1)) mkTrue
#guard staticRule "bv-saddo-eliminate" (bin .BITVECTOR_SADDO (bv 4 7) (bv 4 1)) mkTrue
#guard (byRule "bv-smod-eliminate" (bin .BITVECTOR_SMOD word bit)).isNone

-- CPC leaves a rotation untouched. A conditional may still select a
-- literal, and a zero divisor fixes the quotient regardless of the dividend.
private def rotated := rot .BITVECTOR_ROTATE_LEFT 1 bits
private def folds (n expected : Node) : Bool := Id.run do
  let r := foldIntToBv n
  return staticSteps r.2 && replay r expected

#guard folds (bin .BITVECTOR_UDIV rotated (mkIndexedNode .INT_TO_BITVECTOR #[4] #[int 0])) bits
#guard folds (bin .BITVECTOR_UDIV rotated symBits) (bin .BITVECTOR_UDIV rotated bits)
#guard folds (bin .BITVECTOR_SLE symBits (bv 4 0)) mkTrue
#guard folds (bin .BITVECTOR_ULE symBits (bv 4 0)) mkFalse
#guard folds (bin .BITVECTOR_UGE symBits bits) mkTrue
#guard folds (bin .BITVECTOR_SGT symBits (bv 4 0)) mkFalse
#guard folds (bin .BITVECTOR_SGE symBits (bv 4 8)) mkTrue
#guard folds (bin .BITVECTOR_UGT symBits (bv 4 8)) mkTrue
#guard folds (iteNode (eqNode symBits bits) mkTrue mkFalse) mkTrue
#guard folds (mkIndexedNode .INT_TO_BITVECTOR #[4] #[bin .INTS_DIVISION
  (bin .MULT (int (-4)) (int 5)) (int 3)]) (bv 4 9)
#guard folds (extend .BITVECTOR_REPEAT 2 (bin .BITVECTOR_LSHR
  (bin .BITVECTOR_SUB symBits (bv 4 3)) (bv 4 2))) (bv 8 51)
#guard Id.run do
  let n := iteNode (eqNode (bv 4 7) bits) rotated symBits
  let some r := RuleSpec.evalStatic n | return false
  return staticSteps r.2 && replay r bits
#guard Id.run do
  let n := iteNode mkTrue symBits rotated
  let some r := RuleSpec.evalStatic n | return false
  return staticSteps r.2 && replay r bits
#guard folds (eqNode (extract 3 0 rotated) symBits) (eqNode (extract 3 0 rotated) bits)

-- The polynomial certificate works on symbolic words. Replay the printed
-- bv_poly_norm step to check the encoding independently of the node check.
private def polyRule (f : Node → Option Node) (n expected : Node) : Bool := Id.run do
  let some r := BvNorm.polyStep f n | return false
  let .semantic .bvPoly .. := r.2 | return false
  return replay r expected

private def other : Node := .var "other" (.bitVector 8)
private def plus := bin .BITVECTOR_ADD
private def times := bin .BITVECTOR_MULT
private def minus := bin .BITVECTOR_SUB
private def opp (x : Node) := mkNode .BITVECTOR_NEG #[x]

#guard polyRule (BvNorm.addCombineLikeTerms {}) (plus word word) (times word (bv 8 2))
#guard polyRule (BvNorm.addCombineLikeTerms {}) (plus word (opp word)) (bv 8 0)
#guard polyRule (BvNorm.addCombineLikeTerms {}) (plus bit bit) zero
#guard polyRule (BvNorm.multSimplify {}) (times word (bv 8 255)) (opp word)
#guard polyRule BvNorm.negSub (opp (minus word other)) (minus other word)
#guard polyRule BvNorm.negAdd (opp (plus word other)) (plus (opp word) (opp other))
#guard polyRule BvNorm.negIdemp (opp (opp word)) word
#guard polyRule BvNorm.multDistrib (times word (plus word other))
  (plus (times word word) (times other word))
#guard polyRule BvNorm.multDistribConst (times (minus word other) (bv 8 5))
  (minus (times word (bv 8 5)) (times other (bv 8 5)))
#guard polyRule BvNorm.flattenAssocCommut (plus word (plus other word))
  (mkNode .BITVECTOR_ADD #[word, other, word])
#guard BvPoly.check (plus (times word other) (times other word))
  (mkNode .BITVECTOR_MULT #[other, bv 8 2, word])
#guard !BvPoly.check (plus word word) word
#guard !BvPoly.check (minus word other) (minus other word)
#guard !BvPoly.check (times word word) (times word other)
#guard !BvPoly.check word bit
#guard !BvPoly.check (plus word bit) word
#guard !BvPoly.check x x
-- A large product stays opaque when expanding it would exceed the limit.
#guard Id.run do
  let s := mkNode .BITVECTOR_ADD ((List.range 12).map fun i => Node.var s!"v{i}" (.bitVector 8)).toArray
  let t := times s s
  return BvPoly.lookup (BvPoly.normalize 8 [t]) t == BvPoly.atom t

-- The tree has over a million leaves, but only twenty additions.
#guard Id.run do
  let s := (List.range 20).foldl (fun n _ => plus n n) word
  return BvPoly.check s (bv 8 0) && !BvPoly.check s (bv 8 1)
#guard BvPoly.check (mkNode .BITVECTOR_ADD (Array.replicate 512 word)) (bv 8 0)
-- Like monomials are collected before the length of a sum is limited.
#guard Id.run do
  let vs := ((List.range 100).map fun i => Node.var s!"v{i}" (.bitVector 8)).toArray
  return BvPoly.check (mkNode .BITVECTOR_ADD (vs ++ vs.reverse ++ vs.map opp))
    (mkNode .BITVECTOR_ADD vs.reverse)
#guard Id.run do
  let t := (List.range 7).foldl (fun n _ => times n n) word
  return BvPoly.lookup (BvPoly.normalize 8 [t]) t == BvPoly.atom t

private def polyEq (flip : Bool) (a b : Node) : Bool := Id.run do
  let n := eqNode (plus word other) other
  let some r := Preprocess.bvPolyNormEq n 8 a b | return false
  let .semantic (.bvPolyEq _ sign ..) .. := r.2 | return false
  return sign == flip && replay r (eqNode a b)

#guard polyEq false word (bv 8 0)
#guard polyEq true (bv 8 0) word
#guard (Preprocess.bvPolyNormEq (eqNode word other) 8 word (bv 8 0)).isNone
#guard (Preprocess.bvPolyNormEq (eqNode word other) 4 word other).isNone

private def overflowStep (n expected : Node) : Bool := Id.run do
  let some r := BvRewriter.eliminateOverflows n | return false
  let .static (.bvMulOverflow ..) .. := r.2 | return false
  return replay r expected

#guard overflowStep (bin .BITVECTOR_UMULO bit one) mkFalse
#guard overflowStep (bin .BITVECTOR_SMULO bit one) (eqNode (bin .BITVECTOR_AND bit one) one)
#guard Id.run do
  let a := bv 2 2
  let b := bv 2 3
  let p := times (extend .BITVECTOR_SIGN_EXTEND 1 a) (extend .BITVECTOR_SIGN_EXTEND 1 b)
  let q := times (cat #[bv 1 0, a]) (cat #[bv 1 0, b])
  let high := bin .BITVECTOR_AND (extract 1 1 b) (extract 1 1 a)
  return overflowStep (bin .BITVECTOR_SMULO a b)
      (eqNode (bin .BITVECTOR_XOR (extract 2 2 p) (extract 1 1 p)) one) &&
    overflowStep (bin .BITVECTOR_UMULO a b)
      (eqNode (bin .BITVECTOR_OR high (extract 2 2 q)) one)
#guard overflowStep (bin .BITVECTOR_SMULO (bv 3 4) (bv 3 7)) (MulOverflow.signed (bv 3 4) (bv 3 7) 3)
#guard overflowStep (bin .BITVECTOR_SMULO word other) (MulOverflow.signed word other 8)
#guard overflowStep (bin .BITVECTOR_UMULO word other) (MulOverflow.unsigned word other 8)
#guard (checkBy .bv_umulo_elim (bin .BITVECTOR_UMULO word other) mkFalse).isNone
#guard (checkBy .bv_umulo_elim (bin .BITVECTOR_SMULO bit one) mkFalse).isNone
#guard (BvRewriter.eliminateOverflows (bin .BITVECTOR_SMULO word bit)).isNone
#guard (BvRewriter.eliminateOverflows (bin .BITVECTOR_UMULO (bv 0 0) (bv 0 0))).isNone

private def wordStep (step : BvRewriter.Step) (n expected : Node) : Bool := Id.run do
  let some r := step n | return false
  let .semantic (.bvWord _) .. := r.2 | return false
  let .ok steps := Proof.emitProof r rewriterExt | return false
  return r.1 == expected && Proof.nodeArgs steps && Proof.proves steps n expected

-- Try each split explicitly. The usual strategy takes the last group first.
private def pullUpSteps (k : Kind) (name : String) : Bool := Id.run do
  let hi := bv 2 0
  let mid := extract 5 3 word
  let lo := bv 3 1
  let c := cat #[hi, mid, lo]
  let n := mkNode k #[word, c, other]
  let rest := bin k word other
  let part := fun i j p => bin k (extract i j rest) p
  return wordStep (byRule name) n (cat #[part 7 3 (cat #[hi, mid]), part 2 0 lo]) &&
    wordStep (byRule (name ++ "2")) n (cat #[part 7 6 hi, part 5 0 (cat #[mid, lo])]) &&
    wordStep (byRule (name ++ "3")) n (cat #[part 7 6 hi, part 5 3 mid, part 2 0 lo])

#guard pullUpSteps .BITVECTOR_AND "bv-and-concat-pullup"
#guard pullUpSteps .BITVECTOR_OR "bv-or-concat-pullup"
#guard pullUpSteps .BITVECTOR_XOR "bv-xor-concat-pullup"
#guard wordStep (BvRewriter.concatPullUp "xor") (bin .BITVECTOR_XOR (cat #[bit, bv 7 0]) word)
  (cat #[bin .BITVECTOR_XOR (extract 7 7 word) bit, bin .BITVECTOR_XOR (extract 6 0 word) (bv 7 0)])
-- A zero-width suffix cannot be extracted. Keep looking for a usable split.
#guard Id.run do
  let a := cat #[word, bv 0 0]
  let b := cat #[bv 7 1, bit]
  return wordStep (byRule "bv-or-concat-pullup") (bin .BITVECTOR_OR a b)
    (cat #[bin .BITVECTOR_OR (extract 7 1 a) (bv 7 1), bin .BITVECTOR_OR (extract 0 0 a) bit])
#guard (byRule "bv-or-concat-pullup3" (bin .BITVECTOR_OR word (cat #[bit, bv 7 0]))).isNone
#guard (byRule "bv-and-concat-pullup" (bin .BITVECTOR_AND word (cat #[bit, bv 6 0]))).isNone

-- Every rule matching a bit-vector literal has a template or an explicit
-- certificate for its list operands. Keep new literal rules visible here.
#guard generatedRules.all fun r =>
  !r.lhs.hasBvLit || (TRule.ofRule r.rule).isSome ||
    (r.rule matches .bv_xor_ones | .bv_concat_merge_const | .bv_mult_pow2_1 | .bv_mult_pow2_2)

#guard staticRule "bv-ult-ones" (bin .BITVECTOR_ULT word (bv 8 255))
  (bin .DISTINCT word (bv 8 255))
#guard (byRule "bv-ult-ones" (bin .BITVECTOR_ULT word (bv 8 254))).isNone
#guard (byRule "bv-ult-ones" (bin .BITVECTOR_ULT word (bv 4 15))).isNone

private def signedWord := extend .BITVECTOR_SIGN_EXTEND 4 word
#guard staticRule "bv-sign-extend-ult-const-1" (bin .BITVECTOR_ULT signedWord (bv 12 77))
  (bin .BITVECTOR_ULT word (bv 8 77))
#guard staticRule "bv-sign-extend-ult-const-2" (bin .BITVECTOR_ULT signedWord (bv 12 200))
  (eqNode (extract 7 7 word) (bv 1 0))
#guard staticRule "bv-sign-extend-ult-const-3" (bin .BITVECTOR_ULT (bv 12 77) signedWord)
  (bin .BITVECTOR_ULT (bv 8 77) word)
#guard staticRule "bv-sign-extend-ult-const-4" (bin .BITVECTOR_ULT (bv 12 200) signedWord)
  (eqNode (extract 7 7 word) (bv 1 1))
#guard (byRule "bv-sign-extend-ult-const-1" (bin .BITVECTOR_ULT signedWord (bv 12 200))).isNone

private def wideProduct := bin .BITVECTOR_MULT (cat #[bv 64 0, word]) (cat #[bv 64 0, other])
#guard staticRule "bv-extract-mult-leading-bit" (extract 71 16 wideProduct) (bv 56 0)
#guard (byRule "bv-extract-mult-leading-bit" (extract 71 15 wideProduct)).isNone
#guard staticRule "bv-mult-pow2-2b" (bin .BITVECTOR_MULT word (bv 8 252))
  (cat #[extract 5 0 (mkNode .BITVECTOR_NEG #[word]), bv 2 0])
#guard staticRule "bv-concat-merge-const" (cat #[word, bv 4 10, bv 4 11, other])
  (cat #[word, bv 8 171, other])

#guard wordStep (byRule "bv-mult-pow2-1") (mkNode .BITVECTOR_MULT #[word, bv 8 4, other])
  (cat #[extract 5 0 (bin .BITVECTOR_MULT word other), bv 2 0])
#guard wordStep (byRule "bv-mult-pow2-2") (mkNode .BITVECTOR_MULT #[word, other, bv 8 252])
  (cat #[extract 5 0 (mkNode .BITVECTOR_NEG #[bin .BITVECTOR_MULT word other]), bv 2 0])
#guard wordStep (byRule "bv-xor-ones") (mkNode .BITVECTOR_XOR #[word, bv 8 255, other])
  (mkNode .BITVECTOR_NOT #[bin .BITVECTOR_XOR word other])
#guard (byRule "bv-mult-pow2-1" (bin .BITVECTOR_MULT word (bv 8 3))).isNone
#guard (byRule "bv-mult-pow2-2" (bin .BITVECTOR_MULT word (bv 8 253))).isNone
#guard (byRule "bv-xor-ones" (bin .BITVECTOR_XOR word (bv 8 127))).isNone

private def copies (k : Int) (x : Node) := mkIndexedNode .BITVECTOR_REPEAT #[k] #[x]
private def inv (x : Node) := mkNode .BITVECTOR_NOT #[x]

-- The conditional merges use one-bit conjunctions even on wider branches.
private def cond2 : Node := .var "cond2" (.bitVector 1)
private def band := bin .BITVECTOR_AND
#guard staticRule "bv-ite-merge-then-if" (bvIte bit (bvIte cond2 word other) word)
  (bvIte (band bit (inv cond2)) other word)
#guard staticRule "bv-ite-merge-else-if" (bvIte bit (bvIte cond2 word other) other)
  (bvIte (band bit cond2) word other)
#guard staticRule "bv-ite-merge-then-else" (bvIte bit word (bvIte cond2 word other))
  (bvIte (band (inv bit) (inv cond2)) other word)
#guard staticRule "bv-ite-merge-else-else" (bvIte bit other (bvIte cond2 word other))
  (bvIte (band (inv bit) cond2) word other)
#guard (byRule "bv-ite-merge-then-if" (bvIte word (bvIte cond2 word other) word)).isNone
#guard staticRule "bv-commutative-add" (plus word other) (plus other word)
#guard staticRule "bv-commutative-xor" (bin .BITVECTOR_XOR word other) (bin .BITVECTOR_XOR other word)
#guard staticRule "bv-eq-xor-solve"
  (eqNode (eqNode (bin .BITVECTOR_XOR word other) (bv 8 7))
    (eqNode word (bin .BITVECTOR_XOR (bv 8 7) other))) mkTrue
#guard staticRule "bv-sub-eliminate" (minus word other) (plus word (opp other))
#guard staticRule "bv-xor-duplicate" (bin .BITVECTOR_XOR word word) (bv 8 0)
#guard staticRule "bv-xor-not" (bin .BITVECTOR_XOR (inv word) (inv other)) (bin .BITVECTOR_XOR word other)
#guard staticRule "bv-nand-eliminate" (bin .BITVECTOR_NAND word other) (inv (band word other))
#guard staticRule "bv-nor-eliminate" (bin .BITVECTOR_NOR word other) (inv (bin .BITVECTOR_OR word other))
#guard staticRule "bv-xnor-eliminate" (bin .BITVECTOR_XNOR word other) (inv (bin .BITVECTOR_XOR word other))

-- An operand that is left alone may itself be an application of the operator.
private def bitStep {n : Node} (r : Option (Rw n)) (expected : Node) : Bool := Id.run do
  let some r := r | return false
  let .ok steps := Proof.emitProof r rewriterExt | return false
  return r.1 == expected && Proof.nodeArgs steps && Proof.proves steps n expected
private def bitRule (op : BitOp) (f : Node → Option Node) (n expected : Node) : Bool :=
  bitStep (BvNorm.bitwiseStep op f n) expected
private def xorRule (f : Node → Option Node) (n expected : Node) : Bool :=
  bitStep (BvNorm.xorStep f n) expected
#guard bitRule .and (BvNorm.andOrSimplify {} true) (band (bv 8 255) (band word other)) (band word other)
#guard bitRule .or (BvNorm.andOrSimplify {} false) (bin .BITVECTOR_OR (bv 8 0) (bin .BITVECTOR_OR word other))
  (bin .BITVECTOR_OR word other)
#guard xorRule BvNorm.xorZero (bin .BITVECTOR_XOR (bv 8 0) (bin .BITVECTOR_XOR word other))
  (bin .BITVECTOR_XOR word other)
#guard xorRule BvNorm.xorOnes (bin .BITVECTOR_XOR (bv 8 255) (bin .BITVECTOR_XOR word other))
  (inv (bin .BITVECTOR_XOR word other))
#guard (BvNorm.bitwiseStep .and (fun _ => some word) (band (bv 8 255) (band word other))).isNone
#guard (BvNorm.xorStep (fun _ => some word) (bin .BITVECTOR_XOR (bv 8 0) (bin .BITVECTOR_XOR word other))).isNone

private def compareProducts (ext : Kind) (amount : Int) :=
  let product := fun v => times (extend ext amount v) (extend .BITVECTOR_SIGN_EXTEND amount word)
  bin .BITVECTOR_SLT (product word) (product other)

private def compareFactors (cmp : Kind) :=
  mkNode .AND #[notNode (eqNode (minus word other) (bv 8 0)), notNode (eqNode word (bv 8 0)),
    eqNode (bin cmp word other) (bin .BITVECTOR_SGT word (bv 8 0))]

#guard staticRule "bv-mult-slt-mult-1" (compareProducts .BITVECTOR_SIGN_EXTEND 8) (compareFactors .BITVECTOR_SLT)
#guard staticRule "bv-mult-slt-mult-2" (compareProducts .BITVECTOR_ZERO_EXTEND 8) (compareFactors .BITVECTOR_ULT)
#guard (byRule "bv-mult-slt-mult-1" (compareProducts .BITVECTOR_SIGN_EXTEND 7)).isNone

#guard wordStep BvRewriter.repeatEliminate (copies 1 word) word
#guard wordStep BvRewriter.repeatEliminate (copies 3 word) (cat #[word, word, word])
#guard wordStep BvRewriter.repeatEliminate (copies 2 one) (cat #[one, one])
#guard (BvRewriter.repeatEliminate (copies 0 word)).isNone
#guard (BvRewriter.repeatEliminate (copies (-1) word)).isNone
#guard (BvRewriter.repeatEliminate (copies 4294967296 word)).isNone
#guard wordStep (BvRewriter.negatedBitOp .and) (bin .BITVECTOR_NAND word other)
  (inv (bin .BITVECTOR_AND word other))
#guard wordStep (BvRewriter.negatedBitOp .or) (bin .BITVECTOR_NOR bit one)
  (inv (bin .BITVECTOR_OR bit one))
#guard wordStep (BvRewriter.negatedBitOp .xor) (bin .BITVECTOR_XNOR word other)
  (inv (bin .BITVECTOR_XOR word other))
#guard (BvRewriter.negatedBitOp .and (bin .BITVECTOR_NAND word bit)).isNone
#guard (BvRewriter.negatedBitOp .xor (bin .BITVECTOR_NOR word other)).isNone

end TelosTests.NodeRewrites
