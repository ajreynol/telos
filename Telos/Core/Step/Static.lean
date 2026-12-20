import Telos.Core.Theory.Arith.PolyNorm
import Telos.Core.Theory.Builtin.DistinctCheck
import Telos.Core.Template
import Telos.Core.Theory.Booleans.AciNorm
import Telos.Core.Theory.Booleans.Absorb
import Telos.Core.Theory.Quantifiers.Rewrite
import Telos.Core.Theory.Quantifiers.Lemmas
import Telos.Core.Theory.Strings.LenConcat
import Telos.Core.Theory.Strings.ListRewrite
import Telos.Core.Theory.Strings.ReConcat
import Telos.Core.Theory.Strings.ArithBounds
import Telos.Core.Theory.Booleans.DeMorgan
import Telos.Core.Theory.Datatypes.DtTester
import Telos.Core.Theory.Datatypes.Rewrite
import Telos.Core.Theory.Strings.ReIncl
import Telos.Core.Theory.Strings.ReLoop
import Telos.Core.Theory.Strings.ReSigma
import Telos.Core.Theory.Strings.ReNullable
import Telos.Core.Theory.Strings.ReEvalBoundary
import Telos.Core.Theory.Strings.Overlap
import Telos.Core.Theory.Strings.ReAtom
import Telos.Core.Theory.Strings.ReComposite
import Telos.Core.Theory.Strings.ReSearch
import Telos.Core.Theory.Strings.ReReplaceAll
import Telos.Core.Theory.Strings.ReConsume
import Telos.Core.Theory.Strings.Multiset
import Telos.Core.Theory.Strings.SeqMultiset
import Telos.Core.Theory.Strings.SeqEval
import Telos.Core.Native.EvalConst
import Telos.Core.Theory.Arith.ArithRed
import Telos.Core.Theory.Arith.Mult
import Telos.Core.Theory.Bv.BvConvert
import Telos.Core.Theory.Bv.MulOverflow
import Telos.Core.Theory.Arrays.Lemmas
import Telos.Core.Theory.Sets.Lemmas
import Telos.Core.Theory.Sets.Eval
import Telos.Core.Theory.Strings.Lemmas
import Telos.Core.Theory.Strings.ReUnfold
import Telos.Core.Theory.Strings.Reduce
import Telos.Core.Theory.Strings.Inference

/-!
# Statically justified steps

A `Certified.static p` step rewrites `n` to `m` using the procedure's native
side condition `p.Ok n m`. Its CPC specification is `p.cmds n m`
in `StaticCommands.lean`.
In `verification/TelosProofs/Core/Step/Static.lean`, `StaticProc.provesEq`
establishes `p.Ok n m → ProvesEq (p.cmds n m) n m` for `Certified.equiv`.

For proof export, `Proof.emitStatic` emits the corresponding steps directly
from nodes. When adding a procedure, cover both the specification and the
emitter and check the emitted equation independently in the tests.
-/

namespace Telos

/-- The statically justified procedures. -/
inductive StaticProc where
  /-- `distinct` is false by cardinality, or true for different primitive literals. -/
  | distinct (value : Bool)
  /-- `n` to its arithmetic normal form `arithNorm n o`, by `arith_poly_norm`,
  with its monomials in the order `o`. -/
  | arithNorm (o : NodeOrder)
  /-- Two arithmetic expressions with the same polynomial up to monomial order. -/
  | arithPoly
  /-- `n` to `m` by `arith_poly_norm_rel`, from the premise `(= a b)`, itself an
  `arith_poly_norm` step. -/
  | arithRel (a b : Node)
  /-- `n` to `m` by the template rule `r` with the arguments `args`
  (`Telos/Core/Template.lean`), read right to left with `rev`. -/
  | template (r : TRule) (args : List Node) (rev : Bool)
  /-- `n` to `m`, with the same operands of an associative operator, by
  `aci_norm` (`Telos/Core/Theory/Booleans/AciNorm.lean`). -/
  | aci
  /-- `n` to the zero `m` of its operator, one of its operands, by `absorb`
  (`Telos/Core/Theory/Booleans/Absorb.lean`), or the other way around. -/
  | absorb
  /-- A quantifier rewrite checked on nodes. -/
  | quantRewrite (r : QuantRewrite.Rule)
  /-- A datatype rewrite checked on nodes. -/
  | dtRewrite (r : DtRewrite.Rule)
  /-- The length of `(str.++ a b cs…)`, by `str_len_concat_rec`
  (`Telos/Core/Theory/Strings/LenConcat.lean`). -/
  | lenConcat (a b : Node) (cs : List Node)
  /-- Reverse a concatenation by splitting off the last component. -/
  | revConcat (a : Node) (cs : List Node) (z : Node)
  /-- Split membership in a union or intersection at the first regex. -/
  | reSplit (inter : Bool) (s a b : Node) (cs : List Node)
  /-- Simplify a starred union containing the empty word or all single characters. -/
  | reStarUnion (dropEmpty : Bool) (xs ys : List Node)
  /-- Swap or contract adjacent regex operands. -/
  | reConcatPair (step : ReConcat.Step) (xs ys : List Node)
  /-- Certify an arithmetic predicate on lengths directly or by a lower bound. -/
  | arithString (approx : Bool)
  /-- Complementary literals or distribution with list arguments. -/
  | boolList (c : BoolList)
  /-- The first De Morgan step for a negated conjunction or disjunction. -/
  | deMorgan (conj : Bool) (a b : Node) (cs : List Node)
  /-- A nullary or single-constructor datatype tester, by its CPC rewrite rule. -/
  | dtTester (inst : Bool) (s : String) (d : DtDecl) (i : Nat) (t : Node)
  /-- The disjunction of a datatype term's testers, by `dt_split`. -/
  | dtSplit (s : String) (d : DtDecl) (t : Node)
  /-- `(re.inter r (re.comp s))` to `re.none` by `re_inter_inclusion`, or
  `(re.union r (re.comp s))` to `(re.* re.allchar)` by `re_union_inclusion`
  (`Telos/Core/Theory/Strings/ReIncl.lean`). -/
  | reIncl (inter : Bool) (r s : Node)
  /-- Equality of regular expressions by universal membership equivalence. -/
  | reEqElim (a b : Node)
  /-- Expand a bounded regular-expression loop. -/
  | reLoop
  /-- Reduce membership in concatenations of single-character regexes to length constraints. -/
  | reSigma (starred : Bool)
  /-- Distribute membership in a star of a single-character regex over string concatenation. -/
  | reConcatStar
  /-- Evaluate membership of the empty string. -/
  | reNullable
  /-- Evaluate regex search or replacement when there are no characters to scan. -/
  | reEvalBoundary (rule : ReEvalBoundary.Rule)
  /-- Strip or split a string at constant segments that cannot overlap. -/
  | strOverlap (rule : StrOverlap.Rule)
  /-- Evaluate membership in a wildcard regex or a constant character range. -/
  | reAtom
  /-- Decide regex membership by taking native derivatives, including a symbolic suffix. -/
  | reComposite
  /-- Find the first match of a constant regex from an in-range index. -/
  | reIndexOf
  /-- Replace the first match of a constant regex in a nonempty string. -/
  | reReplace
  /-- Replace every successive nonempty match of a constant regex. -/
  | reReplaceAll
  /-- Consume known characters at the ends of a fixed-width regex. -/
  | reConsume
  /-- Reject containment by counting characters and symbolic components. -/
  | strMultiset
  /-- Reject containment of a singleton in an empty sequence. -/
  | seqMultiset
  /-- Evaluate an operation on sequence units by `seq-eval-op`. -/
  | seqEval
  /-- The length of an empty sequence, by `seq-eval-op`. -/
  | seqEmptyLen (T : TypeNode)
  /-- An operator over constants `n` to its value `m`, by `evaluate`
  (`Telos/Core/Native/EvalConst.lean`). -/
  | evalConst
  /-- Expand a literal to an expression with that value, by `evaluate` and `symm`. -/
  | evalConstRev
  /-- A term `n` to its purification skolem `m = (@purify n)`, by
  `skolem_intro` (`(= (@purify n) n)`) and `symm`. -/
  | purify
  /-- `true` to the lemma `(ite c (= n t) (= n e))` of `n = (ite c t e)`, by
  `ite_eq`, `true_intro` and `symm`. -/
  | iteLemma (c t e : Node)
  /-- `true` to the lemma `(= (@purify n) n)`, by `skolem_intro`, `true_intro`
  and `symm`. -/
  | purifyLemma (n : Node)
  /-- `true` to the conclusion `ArithRed.predOf t` of `arith_reduction` for the
  extended arithmetic operator `t`, by `arith_reduction`, `true_intro` and
  `symm` (`Telos/Core/Theory/Arith/ArithRed.lean`). -/
  | arithRed (t : Node)
  /-- Multiply both sides of a comparison by a factor of known sign. -/
  | arithMultBound (pos : Bool) (k : Kind) (m x y : Node)
  /-- Characterize the two sides of a tangent plane by `arith_mult_tangent`. -/
  | arithMultTangent (x y a b : Node) (geq : Bool)
  /-- `true` to the range constraint on `(ubv_to_int b)`, by `ubv_to_int_range`. -/
  | ubvRange (b : Node) (w : Nat)
  /-- `(sbv_to_int b)` to its sign test, by `uf-sbv-to-int-elim`. -/
  | sbvElim (b : Node) (w : Nat)
  /-- A lower bound on `(ubv_to_int b)` as an unsigned BV comparison. -/
  | ubvGeq (b : Node) (c : Int) (w : Nat)
  /-- A full symbolic conversion reduction. -/
  | bvConvert (dir : BvConvert.Direction) (arg : Node) (w : Nat)
  /-- Signed or unsigned multiplication overflow. -/
  | bvMulOverflow (isSigned : Bool) (a b : Node) (w : Nat)
  /-- Binary XOR commutativity, by `bv-commutative-xor`. -/
  | bvXorComm (a b : Node) (w : Nat)
  /-- The equation for XOR inversion as a rewrite of `true`, by `bv-eq-xor-solve`. -/
  | bvXorSolve (a b c : Node) (w : Nat)
  /-- An arithmetic equality `(= a b)` to `(and (>= a b) (<= a b))`, by
  `arith_eq_elim_int` (`int`) or `arith_eq_elim_real`. -/
  | arithEqElim (int : Bool) (a b : Node)
  /-- `true` to the lemma `ArraysLemma.row contra a i e j`, `(=> h F)`: assume
  `h`, `arrays_read_over_write` (`contra`: `arrays_read_over_write_contra`),
  `scope` (`StaticProc.scopedCmds`). -/
  | arraysRow (contra : Bool) (a i e j : Node)
  /-- `true` to the lemma `ArraysLemma.ext a b`, by `arrays_ext` under its premise. -/
  | arraysExt (a b : Node)
  /-- `true` to `(= (select (store a i e) i) e)`, by `arrays_read_over_write_1`. -/
  | arraysRow1 (a i e : Node)
  /-- A set identity with an explicit element sort. -/
  | setsEmpty (r : EmptySetRule) (x : Node) (E : TypeNode)
  /-- Union, intersection or difference of finite set constants. -/
  | setsEval
  /-- A nonempty set contains its choice, by `sets_choose_member`. -/
  | setsChooseMember (a : Node) (E : TypeNode)
  /-- Disequal sets differ on the witness `(@sets_deq_diff a b)`, by `sets_ext`. -/
  | setsExt (a b : Node)
  /-- A simultaneous renaming of bound variables, by `alpha_equiv`. -/
  | quantAlpha (vs ts : List Node)
  /-- A simultaneous instance of a universal formula, by `instantiate`. -/
  | quantInstantiate (q : Node) (ts : List Node) (body : Node)
  /-- The existential witness lemma of a negated universal formula, by `skolemize`. -/
  | quantSkolemize (q conc : Node)
  /-- `true` to the lemma `StringsExt.lemma str s t`, by `string_ext` under its
  premise `(not (= s t))`. -/
  | stringExt (str : Bool) (s t : Node)
  /-- The length split with the empty word `e`, by `string_length_pos`. -/
  | stringLengthPos (s e : Node)
  /-- Injectivity for strings with a valid character code, by `string_code_inj`. -/
  | stringCodeInj (s t : Node)
  /-- The eager reduction of `t` (`StringsLemma.eager`), by `string_eager_reduction`. -/
  | stringEagerReduction (t : Node)
  /-- The reduction of the extended term `t` (`StringsReduce.reduceExtfCpc`), by
  `string_reduction`. -/
  | stringReduction (t : Node)
  /-- Unfold a positive regular expression membership under its premise. -/
  | reUnfoldPos (s r c : Node)
  /-- Unfold a negative membership, with an optional fixed-length end. -/
  | reUnfoldNeg (s r c : Node) (fixed : Option Bool)
  /-- `true` to `(=> (not (= s t)) (not (= (str.len s) 0)))` for the empty word
  `t`: `string_length_non_empty`. -/
  | stringLengthNonEmpty (s t : Node)
  /-- `true` to `(=> (= s t) C)`: `concat_eq` (from the end when `rev`) on
  nodes (`ConcatEq.conc?`). -/
  | concatEq (rev : Bool) (s t C : Node)
  /-- `true` to `(=> (= s t) (=> (= (str.len s₁) (str.len t₁)) (= s₁ t₁)))`:
  `concat_unify` (from the end when `rev`) on nodes (`ConcatEq.unifyOk`). -/
  | concatUnify (rev : Bool) (s t s₁ t₁ : Node)
  /-- `true` to `(=> (= t s) (=> (not (= (str.len u) 0)) C))`: `concat_csplit`
  (from the end when `rev`) on nodes (`ConcatEq.csplitOk`). -/
  | concatCsplit (rev : Bool) (t s u C : Node)
  /-- `true` to `(=> (= t s) (=> (not (= (str.len a) (str.len b))) C))`:
  `concat_split` (from the end when `rev`) on nodes (`ConcatEq.splitOk`). -/
  | concatSplit (rev : Bool) (t s a b C : Node)
  /-- Propagate a strict length comparison or a constant overlap. -/
  | concatLprop (rev : Bool) (t s a b N : Node)
  | concatCprop (rev : Bool) (t s u : Node) (w v : List Nat)
  /-- Eager reduction of containment. -/
  | stringContains (x y : Node)
  /-- Split off a prefix of known length. -/
  | stringDecompose (x k : Node)
  /-- Injectivity of `seq.unit`. -/
  | seqUnitInj (x y : Node)
  /-- Combine two regular expression memberships. -/
  | reInter (x r s : Node)
  | reConcat (x r y s : Node)
  /-- The case split `(or x (not x))` as a rewrite of `true`. -/
  | split (x : Node)

def StaticProc.bvXor (a b : Node) : Node := Node.mkNode .BITVECTOR_XOR #[a, b]

/-- The conclusion of `arith_eq_elim_int` for `(= a b)`: `(and (>= a b) (<= a b))`. -/
def StaticProc.arithEqElimOf (a b : Node) : Node :=
  Node.mkNode .AND #[Node.mkNode .GEQ #[a, b], Node.mkNode .LEQ #[a, b]]

/-- `arith_eq_elim_int` for integers, `arith_eq_elim_real` for reals. -/
def StaticProc.arithEqElimRule (int : Bool) : Eo.CRule :=
  if int then .arith_eq_elim_int else .arith_eq_elim_real

def StaticProc.bvXorEquation (a b c : Node) : Node :=
  Node.eqNode (Node.eqNode (bvXor a b) c) (Node.eqNode a (bvXor c b))

open Node in
def StaticProc.reEqElimOf (a b : Node) : Node :=
  let v := mkBoundVar "@var.re_eq" .string
  forallNode #[v] (eqNode (mkNode .STRING_IN_REGEXP #[v, a]) (mkNode .STRING_IN_REGEXP #[v, b]))

namespace SbvElim

open Node

def rhs (b : Node) (w : Nat) : Node :=
  let i : Int := (w : Int) - 1
  let sign := mkIndexedNode .BITVECTOR_EXTRACT #[i, i] #[b]
  let zero := mkIndexedNode .INT_TO_BITVECTOR #[1] #[.const (.integer 0)]
  let unsigned := mkNode .BITVECTOR_UBV_TO_INT #[b]
  mkNode .ITE #[eqNode sign zero, unsigned, mkNode .SUB #[unsigned, .const (.integer (2 ^ w))]]

def indexExpr (b : Node) : Node :=
  mkNode .SUB #[mkNode .BITVECTOR_SIZE #[b], .const (.integer 1)]

def boundExpr (b : Node) : Node :=
  mkNode .POW2 #[mkNode .BITVECTOR_SIZE #[b]]

end SbvElim

namespace UbvGeq

open Node

def lhs (b : Node) (c : Int) : Node :=
  mkNode .GEQ #[mkNode .BITVECTOR_UBV_TO_INT #[b], .const (.integer c)]

def rhs (b : Node) (c : Int) (w : Nat) : Node :=
  let k := Node.const (.integer c)
  let width := Node.const (.integer w)
  let high := mkNode .GEQ #[k, mkNode .POW2 #[width]]
  let low := mkNode .LT #[k, .const (.integer 0)]
  let bv := mkNode .BITVECTOR_UGE #[b, mkIndexedNode .INT_TO_BITVECTOR #[(w : Int)] #[k]]
  iteNode high mkFalse (iteNode low mkTrue bv)

end UbvGeq

def StaticProc.ubvRangeOf (b : Node) (w : Nat) : Node :=
  let t := Node.mkNode .BITVECTOR_UBV_TO_INT #[b]
  Node.mkNode .AND #[
    Node.mkNode .LEQ #[.const (.integer 0), t],
    Node.mkNode .LT #[t, .const (.integer ((2 : Int) ^ w))]]

/-- The lemma of `ite_eq` for `(ite c t e)`. -/
def StaticProc.iteLemmaOf (c t e : Node) : Node :=
  let n := Node.mkNode .ITE #[c, t, e]
  Node.mkNode .ITE #[c, Node.eqNode n t, Node.eqNode n e]

open StringsInference in
/-- The side condition of a step from `n` to `m`. -/
def StaticProc.Ok : StaticProc → Node → Node → Prop
  | .distinct b, n, m => DistinctCheck.check b n m = true
  | .arithNorm o, n, m => m = Arith.arithNorm n o ∧ Arith.ArithNormOk n (Arith.polyOf n) (Arith.arithNorm n o)
  | .arithPoly, n, m => Arith.PolyEqOk n m
  | .arithRel a b, n, m => Arith.ArithRelOk n m a b
  | .template r args rev, n, m => if rev then r.Ok args m n else r.Ok args n m
  | .aci, n, m => Aci.Ok n m
  | .absorb, n, m => Absorb.Ok n m
  | .quantRewrite r, n, m => QuantRewrite.Ok r n m
  | .dtRewrite r, n, m => DtRewrite.Ok r n m
  | .lenConcat a b cs, n, m => LenConcat.Ok a b cs n m
  | .revConcat a cs z, n, m => RevConcat.Ok a cs z n m
  | .reSplit inter s a b cs, n, m => ReSplit.Ok inter s a b cs n m
  | .reStarUnion dropEmpty xs ys, n, m => ReStarUnion.Ok dropEmpty xs ys n m
  | .reConcatPair c xs ys, n, m => c.Ok xs ys n m
  | .arithString approx, n, m => ArithBounds.check approx n m = true
  | .boolList c, n, m => c.Ok n m
  | .deMorgan conj a b cs, n, m => DeMorgan.Ok conj a b cs n m
  | .dtTester inst s d i t, n, m => DtTester.Ok inst s d i t n m
  | .reEqElim a b, n, m =>
    n = Node.eqNode a b ∧ m = StaticProc.reEqElimOf a b ∧ QuantFreeVars.closed n = true ∧
      (Node.eqNode n m).checkedBool = true
  | .reIncl inter r s, n, m => ReIncl.Ok inter r s n m
  | .reLoop, n, m => ReLoop.Ok n m
  | .reSigma starred, n, m => ReSigma.Ok starred n m
  | .reConcatStar, n, m => ReSigma.concatStarOk n m
  | .reNullable, n, m => ReNullable.Ok n m
  | .reEvalBoundary rule, n, m => ReEvalBoundary.Ok rule n m
  | .strOverlap rule, n, m => StrOverlap.Ok rule n m
  | .reAtom, n, m => ReAtom.Ok n m
  | .reComposite, n, m => ReComposite.Ok n m
  | .reIndexOf, n, m => ReSearch.IndexOk n m
  | .reReplace, n, m => ReSearch.ReplaceOk n m
  | .reReplaceAll, n, m => ReReplaceAll.Ok n m
  | .reConsume, n, m => ReConsume.Ok n m
  | .strMultiset, n, m => StrMultiset.Ok n m
  | .seqMultiset, n, m => SeqMultiset.Ok n m
  | .seqEval, n, m => SeqEval.Ok n m
  | .seqEmptyLen T, n, m =>
    n = LenConcat.lenNode (.const (.emptySeq T)) ∧ m = .const (.integer 0) ∧
      (Node.eqNode n m).checkedBool = true
  | .evalConst, n, m => EvalConst.Ok n m
  | .evalConstRev, n, m => EvalConst.Ok m n
  | .purify, n, m => m = Node.mkPurifySkolem n ∧ n.checkedType.isSome = true
  | .iteLemma c t e, n, m =>
    n = Node.mkTrue ∧ m = StaticProc.iteLemmaOf c t e ∧ (Node.mkNode .ITE #[c, t, e]).checkedType.isSome = true
  | .purifyLemma k, n, m =>
    n = Node.mkTrue ∧ m = Node.eqNode (Node.mkPurifySkolem k) k ∧ k.checkedType.isSome = true
  | .arithMultBound pos k u x y, n, m =>
    n = Node.mkTrue ∧ m = ArithMult.bound pos k u x y ∧ ArithMult.boundOk pos k u x y = true
  | .arithMultTangent x y a b geq, n, m =>
    n = ArithMult.tangentLhs x y a b geq ∧ m = ArithMult.tangentRhs x y a b geq ∧
      ArithMult.tangentOk x y a b geq = true
  | .arithRed t, n, m =>
    n = Node.mkTrue ∧ m = ArithRed.predOf t ∧ ArithRed.Ok t = true ∧ t.checkedType.isSome = true ∧
      m.checkedBool = true
  | .ubvRange b w, n, m =>
    n = Node.mkTrue ∧ m = StaticProc.ubvRangeOf b w ∧ b.checkedWidth = some w ∧
      w < 4294967296 ∧ m.checkedBool = true
  | .sbvElim b w, n, m =>
    n = Node.mkNode .BITVECTOR_SBV_TO_INT #[b] ∧ m = SbvElim.rhs b w ∧ b.checkedWidth = some w ∧
      w < 4294967296 ∧ (Node.eqNode n m).checkedBool = true
  | .ubvGeq b c w, n, m =>
    n = UbvGeq.lhs b c ∧ m = UbvGeq.rhs b c w ∧ b.checkedWidth = some w ∧ (Node.eqNode n m).checkedBool = true
  | .bvConvert dir arg w, n, m =>
    n = BvConvert.lhs dir arg w ∧ m = BvConvert.rhs dir arg w ∧ arg.checkedType = some (dir.argType w) ∧
      w < 4294967296 ∧ (Node.eqNode n m).checkedBool = true
  | .bvMulOverflow s a b w, n, m =>
    n = MulOverflow.lhs s a b ∧ m = MulOverflow.rhs s a b w ∧
      a.checkedWidth = some w ∧ b.checkedWidth = some w ∧
      0 < w ∧ w + 1 < 4294967296 ∧ (Node.eqNode n m).checkedBool = true
  | .bvXorComm a b w, n, m =>
    n = bvXor a b ∧ m = bvXor b a ∧ a.checkedWidth = some w ∧ b.checkedWidth = some w ∧
      w < 4294967296 ∧ (Node.eqNode n m).checkedBool = true
  | .bvXorSolve a b c w, n, m =>
    n = Node.mkTrue ∧ m = bvXorEquation a b c ∧
      a.checkedWidth = some w ∧ b.checkedWidth = some w ∧ c.checkedWidth = some w ∧
      w < 4294967296 ∧ (Node.eqNode n m).checkedBool = true
  | .arithEqElim _ a b, n, m =>
    n = Node.eqNode a b ∧ m = StaticProc.arithEqElimOf a b ∧ a.checkedType.isSome = true ∧
      b.checkedType.isSome = true ∧ (Node.eqNode n m).checkedBool = true
  | .arraysRow contra a i e j, n, m =>
    n = Node.mkTrue ∧ m = ArraysLemma.row contra a i e j ∧ ArraysLemma.rowOk contra a i e j = true
  | .arraysExt a b, n, m => n = Node.mkTrue ∧ m = ArraysLemma.ext a b ∧ ArraysLemma.extOk a b = true
  | .arraysRow1 a i e, n, m => n = Node.mkTrue ∧ m = ArraysLemma.row1 a i e ∧ ArraysLemma.row1Ok a i e = true
  | .setsEmpty r x E, n, m => r.Ok x E n m
  | .setsEval, n, m => SetEval.check n m = true
  | .setsChooseMember a E, n, m =>
    n = Node.mkTrue ∧ m = SetsLemma.chooseMember a E ∧ SetsLemma.chooseMemberOk a E = true
  | .setsExt a b, n, m => n = Node.mkTrue ∧ m = SetsLemma.ext a b ∧ SetsLemma.extOk a b = true
  | .quantAlpha vs ts, n, m => QuantLemma.alpha? n vs ts = some m ∧ (Node.eqNode n m).checkedBool = true
  | .quantInstantiate q ts body, n, m =>
    n = Node.mkTrue ∧ m = Node.mkNode .IMPLIES #[q, body] ∧ QuantLemma.instantiateOk q ts body = true
  | .quantSkolemize q conc, n, m =>
    n = Node.mkTrue ∧ m = Node.mkNode .IMPLIES #[Node.notNode q, conc] ∧ QuantLemma.skolemizeOk q conc = true
  | .stringExt str s t, n, m => n = Node.mkTrue ∧ m = StringsExt.lemma str s t ∧ StringsExt.ok str s t = true
  | .stringLengthPos s e, n, m =>
    n = Node.mkTrue ∧ m = StringsLemma.lengthPos s e ∧ StringsLemma.emptyOk s e = true ∧ m.checkedBool = true
  | .stringCodeInj s t, n, m =>
    n = Node.mkTrue ∧ m = StringsLemma.codeInj s t ∧ s.checkedType.isSome = true ∧ t.checkedType.isSome = true ∧ m.checkedBool = true
  | .stringEagerReduction t, n, m =>
    n = Node.mkTrue ∧ StringsLemma.eager t = some m ∧ t.checkedType.isSome = true ∧ m.checkedBool = true
  | .stringReduction t, n, m =>
    n = Node.mkTrue ∧ StringsReduce.reduceExtfCpc t = some m ∧ StringsReduce.ok t = true ∧ m.checkedBool = true
  | .reUnfoldPos s r c, n, m =>
    n = Node.mkTrue ∧ m = ReUnfold.lemma true s r c ∧ ReUnfold.pos? s r = some c ∧ ReUnfold.ok true s r c = true
  | .reUnfoldNeg s r c fixed, n, m =>
    n = Node.mkTrue ∧ m = ReUnfold.lemma false s r c ∧ ReUnfold.neg? s r = some (c, fixed) ∧
      ReUnfold.ok false s r c = true
  | .stringLengthNonEmpty s t, n, m =>
    n = Node.mkTrue ∧ m = Node.mkNode .IMPLIES #[StringsLemma.nonEmptyHyp s t, StringsLemma.nonEmpty s] ∧
      StringsLemma.nonEmptyOk s t = true
  | .stringContains x y, n, m =>
    n = Node.mkTrue ∧ m = StringsReduce.eagerContainsCpc x y ∧ StringsReduce.sameSeq x y = true ∧
      (StringsReduce.Reduce.contains x y).checkedBool = true ∧ m.checkedBool = true
  | .seqUnitInj x y, n, m =>
    n = Node.mkTrue ∧ m = Node.mkNode .IMPLIES #[unitEq x y, Node.eqNode x y] ∧
      (unitEq x y).checkedBool = true ∧ QuantFreeVars.closed (unitEq x y) = true ∧ (Node.eqNode x y).checkedBool = true
  | .reInter x r s, n, m =>
    n = Node.mkTrue ∧ m = lemma (mem x r) (mem x s) (inter x r s) ∧ x.checkedType = some .string ∧
      ok (mem x r) (mem x s) (inter x r s)
  | .reConcat x r y s, n, m =>
    n = Node.mkTrue ∧ m = lemma (mem x r) (mem y s) (concat x r y s) ∧ x.checkedType = some .string ∧
      ok (mem x r) (mem y s) (concat x r y s)
  | .stringDecompose x k, n, m =>
    n = Node.mkTrue ∧ m = lemma (nonneg k) (bound x k) (decompose x k) ∧
      StringsReduce.seqArg x = true ∧ k.checkedType = some .integer ∧ ok (nonneg k) (bound x k) (decompose x k)
  | .concatLprop rev t s a b N, n, m =>
    n = Node.mkTrue ∧ m = lemma (ConcatEq.hyp t s) (longer a b) (lprop rev N a b) ∧
      ConcatEq.head? rev t = some a ∧ ConcatEq.head? rev s = some b ∧
      ConcatEq.nilFor t = some N ∧
      (ConcatEq.splitRest rev a b).checkedType = t.checkedType ∧ ok (ConcatEq.hyp t s) (longer a b) (lprop rev N a b)
  | .concatCprop rev t s u w v, n, m =>
    n = Node.mkTrue ∧ m = ConcatEq.csplitLemma t s u (cprop rev u w v) ∧
      ConcatEq.head? rev t = some u ∧ second? rev t = some (.const (.string v)) ∧
      ConcatEq.head? rev s = some (.const (.string w)) ∧ t.checkedType = some .string ∧
      2 ≤ w.length ∧ w.length < 4294967296 ∧ v.length < 4294967296 ∧
      ok (ConcatEq.hyp t s) (ConcatEq.lenNonZero u) (cprop rev u w v)
  | .concatSplit rev t s a b C, n, m =>
    n = Node.mkTrue ∧ m = ConcatEq.splitLemma t s a b C ∧ ConcatEq.splitOk rev t s a b C = true
  | .concatCsplit rev t s u C, n, m =>
    n = Node.mkTrue ∧ m = ConcatEq.csplitLemma t s u C ∧ ConcatEq.csplitOk rev t s u C = true
  | .concatUnify rev s t s₁ t₁, n, m =>
    n = Node.mkTrue ∧ m = ConcatEq.unifyLemma s t s₁ t₁ ∧ ConcatEq.unifyOk rev s t s₁ t₁ = true
  | .concatEq rev s t C, n, m =>
    n = Node.mkTrue ∧ m = ConcatEq.lemma s t C ∧ ConcatEq.conc? rev s t = some C ∧ ConcatEq.ok s t C = true
  | .split x, n, m =>
    n = Node.mkTrue ∧ m = Node.orNode x (Node.notNode x) ∧ x.checkedBool = true
  | .dtSplit s d t, n, m =>
    n = Node.mkTrue ∧ m = DtTester.split s d t ∧ DtTester.splitOk s d t m = true

end Telos
