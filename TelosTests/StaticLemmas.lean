import TelosTests.ProofCheck
import Telos.Solver.Theory.Strings.LemmaProof
import Telos.Solver.Theory.Arith.Nl.LemmaProof
import Telos.Solver.Theory.Datatypes.LemmaProof
import Telos.Solver.Theory.EqBuild
import Telos.Solver.Theory.Quantifiers.LemmaProof
import Telos.Solver.Theory.Sets.LemmaProof
import Telos.Rewriter.Rules.Rules
import Telos.Preprocess.Theory.StringsPreprocess

/-! Check solver lemmas on nodes. Replay the commands separately to check
the CPC that a printed proof will use. -/

namespace TelosTests.StaticLemmas

open Telos Node Solver

private def staticProof (lem : Node) (p : EqProof) : Bool :=
  match p with
  | .symm (.staticT proc n m _) =>
    EqProof.check #[] p == some (lem, mkTrue) && Telos.Proof.checkStatic proc n m
  | _ => false

private def check (id : String) (lem : Node) : Bool :=
  match Strings.LemmaProof.proveBase id lem with
  | some (.proof p) => staticProof lem p
  | _ => false

private def s : Node := .var "s" .string
private def t : Node := .var "t" .string

/-! Set lemmas -/

private def setA : Node := .var "A" (.set .string)
private def setB : Node := .var "B" (.set .string)

#guard
  let lem := SetsLemma.chooseMember (mkNode .SET_UNION #[setA, setB]) .string
  (Sets.LemmaProof.prove "SETS_CHOOSE_MEMBER" lem).any (staticProof lem)
#guard
  let a := Node.var "A" (.set (.set .integer))
  let lem := SetsLemma.chooseMember a (.set .integer)
  (Sets.LemmaProof.prove "SETS_CHOOSE_MEMBER" lem).any (staticProof lem)
#guard
  let lem := SetsLemma.ext setA setB
  (Sets.LemmaProof.prove "SETS_DEQ" lem).any (staticProof lem)

-- Reject incorrect sorts, a choice from another set, an open premise and
-- a witness with the arguments reversed, even when the result is well typed.
#guard (Sets.LemmaProof.prove "SETS_CHOOSE_MEMBER" (SetsLemma.chooseMember setA .integer)).isNone
#guard
  let lem := orNode (eqNode setA (.const (.emptySet .string)))
    (SetsLemma.member (SetsLemma.choose setB) setA)
  (Sets.LemmaProof.prove "SETS_CHOOSE_MEMBER" lem).isNone
#guard (Sets.LemmaProof.prove "SETS_DEQ" (SetsLemma.ext (mkBoundVar "x" (.set .string)) setB)).isNone
#guard
  let d := Node.skolem .SETS_DEQ_DIFF #[setB, setA]
  let conc := notNode (eqNode (SetsLemma.member d setA) (SetsLemma.member d setB))
  let lem := mkNode .IMPLIES #[SetsLemma.extHyp setA setB, conc]
  (Sets.LemmaProof.prove "SETS_DEQ" lem).isNone

-- Check the template and replay the entire proof that uses it under the
-- explanation of a proxy membership.
private def proxyMember (id : String) (a : Node) (hyp : Option Node) : Bool := Id.run do
  let some ⟨_, .static (.template ..) ..⟩ := Sets.LemmaProof.memberRule s a | return false
  let mem := SetsLemma.member s (mkPurifySkolem a)
  let lem := match hyp with
    | none => mem
    | some h => mkNode .IMPLIES #[h, mem]
  let some p := Sets.LemmaProof.prove id lem | return false
  let .ok (_, st) := (emitEq #[] #[] p).run {} | return false
  return EqProof.check #[] p == some (lem, mkTrue) &&
    decide (ProvesEq ((Telos.Proof.toCmds st.steps).foldr .cons .nil) lem mkTrue)

#guard proxyMember "SETS_PROXY_SINGLETON" (mkNode .SET_SINGLETON #[s]) none
#guard proxyMember "SETS_UP_CLOSURE" (mkNode .SET_UNION #[setA, setB]) (some (SetsLemma.member s setA))
#guard proxyMember "SETS_UP_CLOSURE_2" (mkNode .SET_UNION #[setA, setB]) (some (SetsLemma.member s setB))
#guard proxyMember "SETS_UP_CLOSURE" (mkNode .SET_INTER #[setA, setB])
  (some (andNode (SetsLemma.member s setA) (SetsLemma.member s setB)))
#guard proxyMember "SETS_UP_CLOSURE" (mkNode .SET_MINUS #[setA, setB])
  (some (andNode (SetsLemma.member s setA) (notNode (SetsLemma.member s setB))))
#guard (Sets.LemmaProof.memberRule mkTrue (mkNode .SET_UNION #[setA, setB])).isNone

/-! Strings -/

private def lit : Node := mkNode .STRING_TO_REGEXP #[.const (.string [97, 98])]
private def anyChar := ReSigma.allchar
private def many := ReSigma.star anyChar
private def cat (rs : Array Node) := mkNode .REGEXP_CONCAT rs

private def positive (r : Node) : Bool :=
  match Strings.reduceRegExpPos (ReSigma.membership s r) with
  | some c => check "STRINGS_RE_UNFOLD_POS" (ReUnfold.lemma true s r c)
  | none => false

private def negative (r : Node) (fixed : Option Bool) : Bool :=
  match Strings.reduceRegExpNeg s r with
  | some (c, f) => f == fixed && check "STRINGS_RE_UNFOLD_NEG" (ReUnfold.lemma false s r c)
  | none => false

-- Literal-only concatenations omit the conjunction. Mixed concatenations
-- number the skolems by position in the original regular expression.
#guard positive (cat #[lit, lit])
#guard positive (cat #[lit, anyChar, lit, many])
#guard positive many
#guard negative many none
#guard negative (cat #[many, many]) none
#guard negative (cat #[lit, many]) (some false)
#guard negative (cat #[many, lit]) (some true)
#guard negative (cat #[many, lit, anyChar, lit]) (some true)
#guard negative (cat #[mkNode .REGEXP_UNION #[lit, lit], anyChar]) (some false)

-- No certificate for the wrong conclusion or an open premise.
#guard (Strings.LemmaProof.proveBase "STRINGS_RE_UNFOLD_POS" (ReUnfold.lemma true s many mkFalse)).isNone
#guard
  let u := mkBoundVar "u" .string
  (ReUnfold.pos? u many).any fun c =>
    (Strings.LemmaProof.proveBase "STRINGS_RE_UNFOLD_POS" (ReUnfold.lemma true u many c)).isNone

#guard check "STRINGS_CODE_INJ" (StringsLemma.codeInj s t)

/-! Eager reductions, as the solver registers them and as preprocessing
purifies `str.from_code`. -/

private def idx : Node := .var "i" .integer
private def eagerOf (t : Node) : Node := (StringsLemma.eager t).getD mkTrue

#guard check "STRINGS_REGISTER_TERM" (eagerOf (StringsLemma.code s))
#guard check "STRINGS_REGISTER_TERM" (eagerOf (mkNode .STRING_INDEXOF #[s, t, idx]))
#guard check "STRINGS_REGISTER_TERM" (eagerOf (mkNode .STRING_INDEXOF_RE #[s, many, idx]))
#guard check "STRINGS_REGISTER_TERM" (eagerOf (mkNode .STRING_STOI #[s]))
#guard (Solver.Strings.eagerReduce (mkNode .STRING_FROM_CODE #[idx])).isNone
#guard
  match Preprocess.stringsPpRewrite (mkNode .STRING_FROM_CODE #[idx]) with
  | some (_, some ⟨m, .static (p@(.stringEagerReduction _)) _ (.refl _)⟩) =>
    m == eagerOf (mkNode .STRING_FROM_CODE #[idx]) && Telos.Proof.checkStatic p mkTrue m
  | _ => false

/-! Reductions of the extended functions, in CPC's form (skolems of terms not
rewritten): a static step for every kind, on strings and on sequences. -/

private def reduction (t : Node) : Bool :=
  match StringsReduce.reduceExtfCpc t with
  | some F => check "STRINGS_REDUCTION" F
  | none => false

private def u : Node := .var "u" .string
private def re : Node := .var "re" .regExp
private def xs : Node := .var "xs" (.sequence .integer)
private def ys : Node := .var "ys" (.sequence .integer)
private def zs : Node := .var "zs" (.sequence .integer)
private def jdx : Node := .var "j" .integer

#guard reduction (mkNode .STRING_SUBSTR #[s, idx, jdx])
#guard reduction (mkNode .STRING_SUBSTR #[xs, idx, jdx])
#guard reduction (mkNode .STRING_UPDATE #[s, idx, t])
#guard reduction (mkNode .STRING_UPDATE #[s, idx, .const (.string [97])])
#guard reduction (mkNode .STRING_UPDATE #[s, idx, .const (.string [97, 98])])
#guard reduction (mkNode .STRING_UPDATE #[xs, idx, ys])
#guard reduction (mkNode .STRING_UPDATE #[xs, idx, mkNode .SEQ_UNIT #[jdx]])
-- (a replacement word CPC tells apart from a word of length one by its shape)
#guard reduction (mkNode .STRING_UPDATE #[s, idx, mkNode .STRING_CONCAT #[t, u]])
#guard reduction (mkNode .STRING_UPDATE #[s, idx, mkNode .STRING_SUBSTR #[t, idx, jdx]])
#guard reduction (mkNode .STRING_UPDATE #[xs, idx, mkNode .STRING_CONCAT #[ys, mkNode .SEQ_UNIT #[jdx]]])
#guard reduction (mkNode .SEQ_NTH #[xs, idx])
#guard reduction (mkNode .STRING_INDEXOF #[s, t, idx])
#guard reduction (mkNode .STRING_INDEXOF #[xs, ys, idx])
#guard reduction (mkNode .STRING_REPLACE #[s, t, u])
#guard reduction (mkNode .STRING_REPLACE #[xs, ys, zs])
#guard reduction (mkNode .STRING_CONTAINS #[s, t])
#guard reduction (mkNode .STRING_CONTAINS #[xs, ys])
#guard reduction (mkNode .STRING_LEQ #[s, t])
#guard reduction (mkNode .STRING_REV #[s])
#guard reduction (mkNode .STRING_REV #[xs])
#guard reduction (mkNode .STRING_ITOS #[idx])
#guard reduction (mkNode .STRING_STOI #[s])
#guard reduction (mkNode .STRING_REPLACE_ALL #[s, t, u])
#guard reduction (mkNode .STRING_REPLACE_ALL #[xs, ys, zs])
#guard reduction (mkNode .STRING_REPLACE_RE #[s, re, u])
#guard reduction (mkNode .STRING_REPLACE_RE_ALL #[s, re, u])
#guard reduction (mkNode .STRING_TO_LOWER #[s])
#guard reduction (mkNode .STRING_TO_UPPER #[s])
#guard reduction (mkNode .STRING_INDEXOF_RE #[s, re, idx])

-- No certificate for an open term nor for ill-typed ones.
#guard !reduction (mkNode .STRING_SUBSTR #[mkBoundVar "v" .string, idx, jdx])
#guard !reduction (mkNode .STRING_SUBSTR #[s, t, jdx])
#guard !reduction (mkNode .STRING_REPLACE #[s, xs, u])
-- No certificate for a sequence value of several elements as a replacement word
-- (its value length is not checked on nodes).
#guard !reduction (mkNode .STRING_UPDATE #[xs, idx,
  mkNode .STRING_CONCAT #[mkNode .SEQ_UNIT #[jdx], mkNode .SEQ_UNIT #[idx]]])

-- No certificate for the bound of another string, nor for an ill-typed term.
#guard
  let t' := mkNode .STRING_INDEXOF #[s, t, idx]
  let lem := andNode (orNode (eqNode t' (.const (.integer (-1)))) (mkNode .GEQ #[t', idx]))
    (mkNode .LEQ #[t', StringsExt.len t])
  (Strings.LemmaProof.proveBase "STRINGS_REGISTER_TERM" lem).isNone
#guard (Strings.LemmaProof.proveBase "STRINGS_REGISTER_TERM" (eagerOf (mkNode .STRING_STOI #[idx]))).isNone
#guard check "STRINGS_REGISTER_TERM_ATOMIC" (StringsLemma.lengthPos s (.const (.string [])))
#guard check "STRINGS_REGISTER_TERM_ATOMIC"
  (StringsLemma.lengthPos (.var "xs" (.sequence .integer)) (.const (.emptySeq .integer)))
#guard (Strings.LemmaProof.proveBase "STRINGS_REGISTER_TERM_ATOMIC"
  (StringsLemma.lengthPos s (.const (.string [97])))).isNone
#guard check "STRINGS_LEN_SPLIT" (orNode (eqNode s t) (notNode (eqNode s t)))
#guard (LemmaProof.split s).isNone
#guard
  let x := eqNode s t
  let lem := orNode (notNode x) x
  (LemmaProof.byNormalForm lem).any fun p => EqProof.check #[] p == some (lem, mkTrue)

private def colorDecl : DtDecl := .cons "Color" (.sum .unit (.sum .unit (.sum .unit .null))) .nil
private def color : Node := .var "color" (.datatype "Color" colorDecl)

#guard
  let lem := DType.mkSplit color (.datatype "Color" colorDecl)
  (Datatypes.LemmaProof.prove "DATATYPES_SPLIT" lem).any (staticProof lem)
#guard
  let tester := DType.mkTester color (.datatype "Color" colorDecl)
  (Datatypes.LemmaProof.prove "DATATYPES_SPLIT" (orNode (tester 0) (tester 1))).isNone

private def listType : TypeNode :=
  .datatype "List" (.cons "List" (.sum .unit (.sum (.cons .integer (.cons (.typeRef "List") .unit)) .null)) .nil)

#guard
  let t := Node.var "xs" listType
  let tester := DType.mkTester t listType 1
  let conc := eqNode t (DType.getInstCons t listType 1)
  match Datatypes.LemmaProof.testerInst tester conc with
  | some (p@(.staticT proc n m _)) =>
    EqProof.check #[] p == some (tester, conc) && Telos.Proof.checkStatic proc n m
  | _ => false
#guard
  let t := Node.var "xs" listType
  (Datatypes.LemmaProof.testerInst (DType.mkTester t listType 1) (eqNode t t)).isNone

-- Tuples have no tester. Check the static proof and replay its dt_inst command.
private def tupleInst (T : TypeNode) : Bool :=
  let t := Node.var "tuple" T
  let lem := eqNode t (DType.getInstCons t T 0)
  (Datatypes.LemmaProof.prove "DATATYPES_INST" lem).any (staticProof lem)

#guard tupleInst .unitTuple
#guard tupleInst (TypeNode.mkTuple [.integer])
#guard tupleInst (TypeNode.mkTuple [.integer, .boolean, TypeNode.mkTuple [.string, .integer]])
-- Swapping two fields of the same type is well typed but is not an instantiation.
#guard
  let T := TypeNode.mkTuple [.integer, .integer]
  let t := Node.var "pair" T
  let swapped := DType.mkCons T 0 #[DType.mkSel T 0 1 t, DType.mkSel T 0 0 t]
  (Datatypes.LemmaProof.prove "DATATYPES_INST" (eqNode t swapped)).isNone
#guard !(DtRewrite.check (.tupleInst s) mkTrue (eqNode s s))

private def treeType : TypeNode :=
  .datatype "Tree" (.cons "Tree" (.sum .unit
    (.sum (.cons (.typeRef "Tree") (.cons (.typeRef "Tree") .unit)) .null)) .nil)
private def branch (l r : Node) := DType.mkCons treeType 1 #[l, r]
private def root : Node := .var "root" treeType
private def child : Node := .var "child" treeType
private def leaf := DType.mkCons treeType 0 #[]

-- The solver records the inner edge first. The rebuilt term reaches root
-- through field 0 then field 1. CPC visits the unrelated right sibling first.
#guard
  let outer := branch child (branch leaf leaf)
  let inner := branch leaf root
  let lits := #[eqNode root outer, eqNode child inner]
  let cf : Datatypes.Conflict :=
    { id := "DATATYPES_CYCLE", conf := lits, cycle := #[(child, inner, 1), (root, outer, 0)] }
  match (Uf.EE.conflictOfDt {} lits cf).run' {} with
  | .ok (as, p@(.trans _ (.cert n m (.static proc@(.dtRewrite (.cycle [0, 1])) ..)))) =>
    EqProof.checkConflict as p && Telos.Proof.checkStatic proc n m
  | _ => false

#guard DtRewrite.check (.cycle [1]) (eqNode root (branch child root)) mkFalse
#guard !(DtRewrite.check (.cycle []) (eqNode root root) mkFalse)
#guard !(DtRewrite.check (.cycle [0]) (eqNode root (branch child root)) mkFalse)
#guard !(DtRewrite.check (.cycle [2]) (eqNode root (branch child root)) mkFalse)
#guard !(DtRewrite.check (.cycle [1]) (eqNode root (branch child root)) mkTrue)
#guard
  let pair := DtRewrite.mkTupleNode [child, root]
  DtRewrite.followCycle? [1, 0] pair == some root &&
    !(DtRewrite.check (.cycle [1, 0]) (eqNode root pair) mkFalse)
#guard
  let f := Node.var "f" (.function treeType treeType)
  let fx := Node.app (.node .APPLY_UF f) #[root]
  !(DtRewrite.check (.cycle [0, 0]) (eqNode root (branch fx leaf)) mkFalse)

private def x := mkBoundVar "x" .integer
private def y := mkBoundVar "y" .integer
private def one : Node := .const (.integer 1)
private def two : Node := .const (.integer 2)

-- The inner binder shadows x while y is still substituted in its body.
private def quantBody (a b : Node) : Node :=
  andNode (eqNode a b) (QuantifiersRewriter.mkQuant .EXISTS #[x] (eqNode x b))

private def universal := QuantifiersRewriter.mkQuant .FORALL #[x, y] (quantBody x y)

#guard
  let lem := mkNode .IMPLIES #[universal, quantBody one two]
  (Quantifiers.LemmaProof.prove
    { id := "QUANTIFIERS_INST_E_MATCHING", lem, inst := some (universal, #[one, two], lem) }).any (staticProof lem)
#guard
  let conc := notNode (quantBody (QuantLemma.skolemAt universal 0) (QuantLemma.skolemAt universal 1))
  let lem := mkNode .IMPLIES #[notNode universal, conc]
  (Quantifiers.LemmaProof.prove
    { id := "QUANTIFIERS_SKOLEMIZE", lem, skolemize := some universal }).any (staticProof lem)
#guard !(QuantLemma.instantiateOk universal [one, mkTrue] (quantBody one two))
#guard
  (QuantSubstitute.runMany (QuantLemma.bindings [y] [x])
    (QuantifiersRewriter.mkQuant .EXISTS #[x] (eqNode x y))).isNone
#guard
  QuantSubstitute.runMany (QuantLemma.bindings [x, x] [one, two]) x == some one

-- The solver substitutes x in both the inner body and the trigger. CPC
-- omits the trigger, so the checked substitution keeps its original copy.
private def patterned (a : Node) : Node :=
  let term := mkNode .ADD #[a, y]
  let pats := mkNode .INST_PATTERN_LIST #[mkNode .INST_PATTERN #[term]]
  mkNode .EXISTS #[mkNode .BOUND_VAR_LIST #[y], eqNode term one, pats]

private def outer := forallNode #[x] (patterned x)

#guard
  let body := Quantifiers.substitute #[x] #[one] (patterned x)
  let lem := mkNode .IMPLIES #[outer, body]
  body == patterned one && (Quantifiers.LemmaProof.prove
    { id := "QUANTIFIERS_INST_E_MATCHING", lem, inst := some (outer, #[one], lem) }).any (staticProof lem)
#guard
  let body := Quantifiers.substitute #[x] #[QuantLemma.skolemAt outer 0] (patterned x)
  let lem := mkNode .IMPLIES #[notNode outer, notNode body]
  (Quantifiers.LemmaProof.prove
    { id := "QUANTIFIERS_SKOLEMIZE", lem, skolemize := some outer }).any (staticProof lem)
#guard !(QuantLemma.instantiateOk outer [one] (patterned two))
#guard !(QuantLemma.skolemizeOk outer (notNode (patterned one)))
#guard
  let bare := forallNode #[x] (existsNode #[y] (eqNode (mkNode .ADD #[x, y]) one))
  let lem := eqNode outer bare
  match Quantifiers.LemmaProof.prove { id := "QUANTIFIERS_REDUCE_ALPHA_EQ", lem } with
  | some p@(.eqTrue (.cert n m (.static proc@(.quantRewrite .patterns) ..))) =>
    EqProof.check #[] p == some (lem, mkTrue) && Telos.Proof.checkStatic proc n m
  | _ => false
#guard !(QuantRewrite.sameModuloPatterns outer (forallNode #[y] (patterned x)))
#guard !(QuantRewrite.sameModuloPatterns (mkNode .ADD #[x, y, one]) (mkNode .ADD #[x, y]))

-- Alpha-equivalence uses node certificates throughout the chain. Replay the
-- printed steps too, including congruence below a binder.
private def alphaSteps : EqProof → Bool
  | .cert .. => true
  | .symm p => alphaSteps p
  | .trans p q => alphaSteps p && alphaSteps q
  | _ => false

private def alpha (a b : Node) : Bool := Id.run do
  let lem := eqNode a b
  let some p@(.eqTrue q) := Quantifiers.LemmaProof.prove
    { id := "QUANTIFIERS_REDUCE_ALPHA_EQ", lem } | return false
  let .ok (_, st) := (emitEq #[] #[] q).run {} | return false
  return alphaSteps q && EqProof.check #[] p == some (lem, mkTrue) &&
    decide (ProvesEq ((Telos.Proof.toCmds st.steps).foldr .cons .nil) a b)

private def z := mkBoundVar "z" .integer
private def w := mkBoundVar "w" .integer

#guard alpha outer (forallNode #[z] (patterned z))
#guard alpha (forallNode #[x, y] (eqNode x one)) (forallNode #[w, z] (eqNode z one))
#guard alpha (forallNode #[x, y] (eqNode (mkNode .ADD #[x, one]) (mkNode .MULT #[y, two])))
  (forallNode #[w, z] (eqNode (mkNode .ADD #[one, z]) (mkNode .MULT #[two, w])))
#guard alpha (forallNode #[x] (eqNode x one)) (forallNode #[x] (eqNode one x))
#guard
  let v := mkBoundVar "@canon_0" .integer
  alpha (forallNode #[v] (eqNode v one)) (forallNode #[y] (eqNode y one))
#guard
  let u := mkBoundVar "u" (.bitVector 8)
  let v := mkBoundVar "v" (.bitVector 8)
  let c := Node.const (.bitVector 8 7)
  let l := eqNode (mkNode .BITVECTOR_ADD #[u, c, c]) (mkNode .BITVECTOR_MULT #[u, c])
  let r := eqNode (mkNode .BITVECTOR_ADD #[c, v, c]) (mkNode .BITVECTOR_MULT #[c, v])
  alpha (forallNode #[x, u] (andNode l (eqNode x one)))
    (forallNode #[v, y] (andNode r (eqNode y one)))
#guard
  let u := mkBoundVar "u" (.bitVector 8)
  let c := Node.const (.bitVector 8 7)
  let f := fun a b => forallNode #[u] (eqNode (mkNode .BITVECTOR_XOR #[a, b]) c)
  alpha (f u c) (f c u) &&
    !(BvAddSolve.permutationOk (mkNode .BITVECTOR_ADD #[u, c, c]) (mkNode .BITVECTOR_ADD #[u, u, c]))
#guard (QuantLemma.alpha? universal [x, y] [z, w]).isSome
#guard (QuantLemma.alpha? universal [x, x] [z, w]).isNone
#guard (QuantLemma.alpha? universal [x, y] [z, z]).isNone
#guard (QuantLemma.alpha? universal [x, y] [z]).isNone
#guard (QuantLemma.alpha? universal [x] [one]).isNone
#guard (QuantLemma.alpha? universal [x] [mkBoundVar "z" .string]).isNone
#guard (QuantLemma.alpha? outer [x] [y]).isNone
-- The free x belongs to an outer scope. Only renamings involving x
-- itself must fail, even when the binder has an annotation.
#guard (QuantLemma.alpha? (patterned x) [y] [z]).isSome
#guard (QuantLemma.alpha? (patterned x) [y] [x]).isNone
#guard (QuantLemma.alpha? (patterned x) [x] [z]).isNone
#guard
  let lem := eqNode (forallNode #[x] (eqNode x one)) (forallNode #[y] (eqNode y two))
  (Quantifiers.LemmaProof.prove { id := "QUANTIFIERS_REDUCE_ALPHA_EQ", lem }).isNone

-- An opaque regular expression component has its own closed scope.
#guard
  let u := mkBoundVar "u" .string
  let k := ReUnfold.component s (cat #[anyChar, many]) 0
  let q := forallNode #[u] (eqNode u k)
  let lem := mkNode .IMPLIES #[q, eqNode t k]
  (Quantifiers.LemmaProof.prove
    { id := "QUANTIFIERS_INST_E_MATCHING", lem, inst := some (q, #[t], lem) }).any (staticProof lem)
#guard
  let u := mkBoundVar "u" .string
  (QuantSubstitute.runMany (QuantLemma.bindings [u] [s]) (ReUnfold.component u (cat #[anyChar, many]) 0)).isNone

private def concatContainment {n : Node} (r : Option (Rw n)) (v : Node) : Bool :=
  match r with
  | some r =>
    let native := match r.2 with | .containsConcat .. => true | _ => false
    native && r.1 == v &&
      (Telos.Proof.cmdsOf r).any (fun cs => decide (ProvesEq (cs.foldr .cons .nil) n r.1))
  | none => false

-- The premise can come from the rewriter, including for a sequence with a typed nil.
#guard
  let a : Node := .var "a" (.sequence .integer)
  let b : Node := .var "b" (.sequence .integer)
  let n := StrOverlap.contains (mkNode .STRING_CONCAT #[a, b]) b
  let prove : PremiseProver := fun p _ => rewriteByNodes "str-contains-refl" p
  concatContainment (rewriteByNodes "str-contains-concat-find" n (some prove)) mkTrue
#guard
  let a : Node := .const (.string [97])
  let b : Node := .const (.string [98])
  let n := StrOverlap.contains a (mkNode .STRING_CONCAT #[a, b])
  concatContainment (rewriteByNodes "str-contains-concat-find-contra" n) mkFalse

-- Replay both the typed empty tail and a typed tail with a component.
#guard
  let a : Node := .var "a" (.sequence (.sequence .boolean))
  let b : Node := .var "b" (.sequence (.sequence .boolean))
  let c : Node := .var "c" (.sequence (.sequence .boolean))
  [[], [c]].all fun cs =>
    let n := LenConcat.lhs a b cs
    (rewriteByNodes "str-len-concat-rec" n).any fun r =>
      let native := match r.2 with | .static (.lenConcat ..) .. => true | _ => false
      native && r.1 == LenConcat.rhs a b cs &&
        (Telos.Proof.cmdsOf r).any (fun cmds => decide (ProvesEq (cmds.foldr .cons .nil) n r.1))

private def isContainsSplit {n m : Node} : Certified n m → Bool
  | .containsSplitChar .. => true
  | _ => false

private def checkedSplit (c : ContainsSplitChar) : Bool :=
  (rewriteByNodes "str-contains-split-char" c.lhs).any fun r =>
    isContainsSplit r.2 && r.1 == c.rhs &&
      (Telos.Proof.cmdsOf r).any (fun cmds => decide (ProvesEq (cmds.foldr .cons .nil) c.lhs r.1))

-- The length premise can be proved by evaluation or by the sequence-unit template.
#guard checkedSplit ⟨s, t, [s], .const (.string [97])⟩
#guard
  let a : Node := .var "a" (.sequence .integer)
  let b : Node := .var "b" (.sequence .integer)
  let w := mkNode .SEQ_UNIT #[.var "i" .integer]
  checkedSplit ⟨a, b, [], w⟩

private def isSubstrConcatTail {n m : Node} : Certified n m → Bool
  | .substrConcatTail .. => true
  | _ => false

private def checkedSubstr (c : SubstrConcatTail) (prove : Option PremiseProver := none) : Bool :=
  (rewriteByNodes "str-substr-concat2" c.lhs prove).any fun r =>
    isSubstrConcatTail r.2 && r.1 == c.rhs &&
      (Telos.Proof.cmdsOf r).any (fun cmds => decide (ProvesEq (cmds.foldr .cons .nil) c.lhs r.1))

-- A nonempty tail uses the string nil, while the sequence case unwraps a singleton tail.
#guard checkedSubstr ⟨.const (.string [97]), s, [t], one, two⟩
#guard
  let a : Node := .var "a" (.sequence .integer)
  let b : Node := .var "b" (.sequence .integer)
  let c : SubstrConcatTail := ⟨a, b, [], LenConcat.lenNode a, one⟩
  checkedSubstr c (some (StringsRewriter.premiseProver (fun n => Telos.rewriteCert n)))
#guard !(checkedSubstr ⟨.const (.string [97, 98]), s, [], one, two⟩)

/-! Nonlinear multiplication. Check the native proof shape and replay the emitted CPC. -/

private def nlProof (lem : Node) (info : Solver.Arith.Nl.Info) :=
  Solver.Arith.Nl.LemmaProof.prove (fun _ => none) ⟨"ARITH_NL", lem, info⟩

private def checkMult (lem : Node) (info : Solver.Arith.Nl.Info) : Bool := Id.run do
  let some p := nlProof lem info | return false
  match info, p with
  | .sign .., .cert _ _ (.semantic (.arithMultSign ..) ..)
  | .bound .., .symm (.staticT (.arithMultBound ..) ..)
  | .bound .., .trans _ (.symm (.staticT (.arithMultBound ..) ..))
  | .tangent .., .eqTrue (.staticT (.arithMultTangent ..) ..) => pure ()
  | _, _ => return false
  let .ok (_, st) := (emitEq #[] #[] p).run {} | return false
  return decide (ProvesEq ((Telos.Proof.toCmds st.steps).foldr .cons .nil) lem mkTrue)

private def multCases (a b u v : Node) : Bool :=
  [false, true].all fun pos =>
    checkMult (ArithMult.tangent a b u v pos) (.tangent a b u v pos) &&
      [Kind.EQUAL, .LT, .LEQ, .GT, .GEQ].all fun k =>
        checkMult (ArithMult.bound pos k a b u) (.bound a (mkNode k #[b, u]) pos)

private def ix : Node := .var "ix" .integer
private def iy : Node := .var "iy" .integer
private def rx : Node := .var "rx" .real
private def ry : Node := .var "ry" .real

#guard multCases ix iy one two
#guard multCases rx ry (ArithRed.ratC (1/2)) (ArithRed.ratC (-2))
#guard (nlProof (ArithMult.tangent ix iy one two true) (.tangent ix iy one two false)).isNone
#guard (nlProof (ArithMult.bound true .LT ix iy one) (.bound ix (mkNode .LT #[iy, one]) false)).isNone
-- The solver can give the original explanation of a normalized bound.
#guard
  let simple := mkNode .LEQ #[iy, one]
  let h := andNode (ArithMult.signLit false ix) (mkNode .GEQ #[one, iy])
  let lem := mkNode .IMPLIES #[h, ArithMult.scaled false .LEQ ix iy one]
  checkMult lem (.bound ix simple false)
#guard !ArithMult.boundOk true .DISTINCT ix iy one
#guard !ArithMult.tangentOk ix iy s t true

private def nonzero (a : Node) := notNode (eqNode a (ArithRed.zeroOf a))
private def signLemma (h m : Node) (pos : Bool) :=
  mkNode .IMPLIES #[h, ArithMult.signLit pos m]

#guard
  let h := nonzero ix
  let m := ArithMult.mul ix ix
  checkMult (signLemma h m true) (.sign h m)
#guard
  let h := andNode (ArithMult.signLit false rx) (nonzero ry)
  let m := mkNode .MULT #[rx, rx, rx, ry, ry, ry, ry]
  checkMult (signLemma h m false) (.sign h m)
#guard
  let h := andNode (ArithMult.signLit false ix) (ArithMult.signLit false iy)
  let m := ArithMult.mul ix iy
  checkMult (signLemma h m true) (.sign h m)

-- Wrong sign, order, factor count, explanation length or zero.
private def rejectSign (h m : Node) (pos : Bool) : Bool :=
  (nlProof (signLemma h m pos) (.sign h m)).isNone

#guard
  let h := andNode (ArithMult.signLit true ix) (ArithMult.signLit false iy)
  let m := ArithMult.mul ix iy
  checkMult (signLemma h m false) (.sign h m) && rejectSign h m true &&
    rejectSign h (ArithMult.mul iy ix) false && rejectSign (ArithMult.signLit true ix) m true
#guard rejectSign (nonzero ix) (mkNode .MULT #[ix, ix, ix]) true
#guard rejectSign (andNode (nonzero ix) (nonzero iy)) (ArithMult.mul ix ix) true
#guard rejectSign (notNode (eqNode ix one)) (ArithMult.mul ix ix) true

/-! Magnitude comparisons use one proof per factor, including the guards
needed to multiply a strict comparison by a magnitude equality. -/

private abbrev Comparison := Kind × Node × Node

private def cmpFormula (c : Comparison) :=
  Solver.Arith.Nl.mkAbsLit c.1 c.2.1 c.2.2

private def comparisonProof (cs : Array Comparison) (guards : Array Node) (goal : Comparison) :=
  let h := Solver.Arith.Nl.mkAnd (cs.map cmpFormula ++ guards)
  let lem := mkNode .IMPLIES #[h, cmpFormula goal]
  let lookup := fun l => (cs.push goal).find? (fun c => cmpFormula c == l)
  Solver.Arith.Nl.LemmaProof.prove lookup ⟨"ARITH_NL_COMPARISON", lem, .compare⟩

private def checkComparison (cs : Array Comparison) (guards : Array Node) (goal : Comparison)
    (copies : List Nat) : Bool := Id.run do
  let some p := comparisonProof cs guards goal | return false
  let .implies h c (.trans (.symm (.staticT (.template ..) ..))
      (.trans _ (.multAbs plan _))) := p | return false
  if plan.factors.map (·.copies) != copies then return false
  let .ok (_, st) := (emitEq #[] #[] p).run {} | return false
  return decide (ProvesEq ((Telos.Proof.toCmds st.steps).foldr .cons .nil)
    (mkNode .IMPLIES #[h, c]) mkTrue)

private def iz : Node := .var "iz" .integer
private def iw : Node := .var "iw" .integer
private def sharedGoal (a b c : Node) : Comparison :=
  (.GT, ArithMult.mul a c, ArithMult.mul b c)

#guard checkComparison #[(.EQUAL, ix, iy)] #[]
  (.EQUAL, ArithMult.mul ix ix, ArithMult.mul iy iy) [2]
#guard checkComparison #[(.GT, rx, ry)] #[]
  (.GT, mkNode .MULT #[rx, rx, rx], mkNode .MULT #[ry, ry, ry]) [3]
-- Move the strict comparison first and guard the equality.
#guard checkComparison #[(.EQUAL, iz, iw), (.GT, ix, iy)] #[nonzero iz]
  (.GT, ArithMult.mul ix iz, ArithMult.mul iy iw) [1, 1]
-- A cancelled common factor still needs a guard, including across a cast.
#guard checkComparison #[(.GT, ix, iy)] #[nonzero iz] (sharedGoal ix iy iz) [1, 1]
#guard checkComparison #[(.GT, rx, ry)] #[nonzero ix]
  (sharedGoal rx ry (mkNode .TO_REAL #[ix])) [1, 1]
#guard (comparisonProof #[(.GT, rx, ry)] #[nonzero iy]
  (sharedGoal rx ry (mkNode .TO_REAL #[ix]))).isNone
#guard (comparisonProof #[(.GT, ix, iy)] #[] (sharedGoal ix iy iz)).isNone
#guard (comparisonProof #[(.GT, ix, iy)] #[nonzero iw] (sharedGoal ix iy iz)).isNone
#guard (comparisonProof #[(.EQUAL, ix, iy)] #[nonzero iz] (sharedGoal ix iy iz)).isNone
#guard (comparisonProof #[(.GT, ix, iy)] #[nonzero iz] (sharedGoal iy ix iz)).isNone

-- Check the certificate independently of the solver's plan builder.
#guard
  let plan : MultAbs.Plan := ⟨true, [⟨ix, iy, true, 1⟩, ⟨iz, iw, false, 1⟩]⟩
  let a := plan.premises.toArray
  let valid := EqProof.multAbs plan [.assume 0, .assume 1, .assume 2]
  EqProof.check a valid == some (plan.conclusion, mkTrue) &&
    (EqProof.check a (.multAbs plan [.assume 0, .assume 1])).isNone &&
    (EqProof.check a (.multAbs plan [.assume 1, .assume 0, .assume 2])).isNone &&
    (EqProof.check a (.multAbs plan [.assume 0, .assume 1, .assume 2, .assume 2])).isNone
#guard !MultAbs.Plan.ok ⟨false, [⟨ix, iy, false, 1⟩]⟩
#guard !MultAbs.Plan.ok ⟨false, [⟨ix, iy, false, 2⟩, ⟨iz, iw, false, 0⟩]⟩
#guard !MultAbs.Plan.ok ⟨true, [⟨ix, iy, false, 1⟩, ⟨iz, iw, true, 1⟩]⟩
#guard !MultAbs.Plan.ok ⟨false, [⟨ix, iy, false, 1⟩, ⟨iz, iw, true, 1⟩]⟩
#guard !MultAbs.Plan.ok ⟨true, [⟨ix, iy, true, 1⟩, ⟨rx, ry, false, 1⟩]⟩

-- Nonlinear factoring must prove the definition of the actual skolem.
private def sum := mkNode .ADD #[.var "x" .integer, .var "y" .integer]
private def factorDef (k : Node) :=
  Solver.Arith.Nl.LemmaProof.prove (fun _ => none) ⟨"ARITH_NL_FACTOR", eqNode k sum, .factorDef⟩

#guard factorDef (mkPurifySkolem sum) matches some (.eqTrue (.symm (.staticT .purify ..)))
#guard (factorDef (mkPurifySkolem (.const (.integer 0)))).isNone
#guard EqProof.check #[] (.purify s) == some (mkPurifySkolem s, s)
#guard (EqProof.check #[] (.purify (mkNode .NOT #[s]))).isNone

end TelosTests.StaticLemmas
