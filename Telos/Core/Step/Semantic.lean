import Std.Data.HashSet
import Telos.Core.Node.Key
import Telos.Core.Step.Learn
import Telos.Core.Step.StaticLearn
import Telos.Core.Theory.Strings.StrSplit
import Telos.Core.Theory.Strings.Entail
import Telos.Core.Theory.Arith.Mult
import Telos.Core.Theory.Builtin.DistinctElim
import Telos.Core.Theory.Bv.BvAddSolve
import Telos.Core.Theory.Bv.BvScaleSolve
import Telos.Core.Theory.Bv.Poly
import Telos.Core.Theory.Bv.ConcatMerge
import Telos.Core.Theory.Bv.XorNorm
import Telos.Core.Theory.Bv.WordRule

/-!
# Semantically justified steps

A `Certified.semantic p` step rewrites `n` to `m` without CPC and without
Logos's checker. `p : SemProc` names the procedure, and:

* `p.Ok n m` is its side condition, which telos decides on its own nodes by
  `p.check n m` (`SemProc.check_ok`). The procedures use sharing or limit
  expansion to avoid traversing a large DAG as a tree;
* `verification/TelosProofs/Core/Step/Semantic.lean` proves
  `p.Ok n m → n.WellTyped → n.Equiv m` (`SemProc.equiv`) once, from Logos's
  semantics, so `Certified.equiv` covers the step.

The proof exporter emits CPC steps for `entail`, `distinctElim`, `bvAddSolve`,
`bvPermute`, `bvPoly`, `bvPolyEq` and `bvScaleSolve`.

Procedures:

* `reorg`: two conjunctions with the same conjuncts, up to nesting, `true` and
  repetition (splitting the pipeline's conjuncts, adding `true` for lemmas);
* `learn`: a conjunction with literals added, learned by Boolean propagation
  (`Telos/Core/Step/Learn.lean`), or `false` if propagation finds a conflict;
* `strSplit`: an equality of concatenations of strings split into those of
  prefixes of equal lengths and of the suffixes (`Telos/Core/Theory/Strings/StrSplit.lean`);
* `entail`: `(>= t 0)` to `true`, for a sum or product of non-negative integer
  constants and string lengths (`Telos/Core/Theory/Strings/Entail.lean`). It is printed as
  CPC's `arith_string_pred_entail`;
* `distinctElim`: `(distinct x₁ … xₙ)` to its disequalities
  (`Telos/Core/Theory/Builtin/DistinctElim.lean`), printed as CPC's `distinct_elim`;
* `distinctDup i j`: `(distinct x₁ … xₙ)` to `false`, its `i`-th and `j`-th
  children being the same node (`Telos/Core/Theory/Builtin/DistinctElim.lean`),
  printed as CPC's `distinct-false`;
* `bvAddSolve`: isolate one summand of a modular equality, printed as
  `bv_poly_norm` followed by `bv_poly_norm_eq`;
* `bvPolyEq` preserves the modular difference up to sign and uses the same two rules.
* `bvScaleSolve`: isolate a negated or scaled term with an inverse modulo its
  bit width, printed by the same polynomial rules;
* `bvExtractConcat`: an extract of a concatenation to the extracts of its
  children (`Telos/Core/Theory/Bv/ExtractConcat.lean`), printed as the steps by
  `bv-extract-concat-1` to `-3`, one child each;
* `bvConcatMerge`: the adjacent extracts of a concatenation to one
  (`Telos/Core/Theory/Bv/ConcatMerge.lean`), printed as steps by
  `bv-concat-extract-merge`, one pair each;
* `bvExtractWhole`: an extract of all the bits of a term to the term, printed as
  `bv-extract-whole`;
* `bvXorNorm`: two exclusive ors of the same terms and constants
  (`Telos/Core/Theory/Bv/XorNorm.lean`), printed as `aci_norm`, `evaluate` and
  the rules `bv-xor-*`;
* `bvBitNorm`: two `bvand`s or `bvor`s of the same terms and constants
  (`Telos/Core/Theory/Bv/BitNorm.lean`), printed as `aci_norm`, `evaluate`,
  `absorb` and the rules `bv-and-simplify-*` and `bv-or-simplify-*`;
* `bvWord`: a rule of a bit-vector operator (`Telos/Core/Theory/Bv/WordRule.lean`),
  printed as the CPC rule of the same name.

`distinctElim` and `distinctDup` stand for CPC steps whose side conditions
Logos's checker decides slowly on large nodes (a `distinct` of hundreds of
symbols); here they are decided in linear and constant time.
-/

namespace Telos

namespace Node

/-- The conjuncts of `n`: the conjuncts of a conjunction, flattened, without
`true`; any other node is its own conjunct. -/
def conjuncts : Node → List Node
  | .app (.kind .AND) cs => cs.attach.toList.flatMap fun ⟨c, _⟩ => conjuncts c
  | .const (.boolean true) => []
  | n => [n]
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- The conjuncts of `n`, then `acc`. -/
private def conjunctsInto : Node → List Node → List Node
  | .app (.kind .AND) cs, acc => cs.attach.foldr (fun ⟨c, _⟩ acc => conjunctsInto c acc) acc
  | .const (.boolean true), acc => acc
  | n, acc => n :: acc
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

private theorem conjunctsInto_eq (n : Node) (acc : List Node) :
    conjunctsInto n acc = conjuncts n ++ acc := by
  fun_induction conjuncts n generalizing acc with
  | case1 cs ih =>
    rw [conjunctsInto, ← Array.foldr_toList]
    have key : ∀ (l : List {c // c ∈ cs}) (acc : List Node),
        l.foldr (fun ⟨c, _⟩ acc => conjunctsInto c acc) acc =
          (l.flatMap fun ⟨c, _⟩ => conjuncts c) ++ acc := by
      intro l acc
      induction l with
      | nil => rfl
      | cons c l hl => simp [hl, ih c.1 c.2]
    exact key _ _
  | case2 => simp [conjunctsInto]
  | case3 n h₁ h₂ => simp [conjunctsInto]

private def conjunctsFast (n : Node) : List Node := conjunctsInto n []

/-- Compiled code collects the conjuncts in one list: `flatMap` copies them once
for each conjunction they are below, which is quadratic in deep ones. -/
@[csimp] private theorem conjuncts_eq_fast : @conjuncts = @conjunctsFast := by
  funext n; simp [conjunctsFast, conjunctsInto_eq]

/-- Every conjunction of `n`, at the conjunction levels, has at least two
conjuncts (as a conjunction must, to translate). -/
def andShapeOk : Node → Bool
  | .app (.kind .AND) cs => 2 ≤ cs.size && cs.attach.all fun ⟨c, _⟩ => andShapeOk c
  | _ => true
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- Whether `n` is a conjunction `(and …)`. -/
def isAndApp : Node → Bool
  | .app (.kind .AND) _ => true
  | _ => false

end Node

/-- The semantically justified procedures. -/
inductive SemProc where
  /-- Same conjuncts, up to nesting, `true` and repetition. -/
  | reorg
  /-- Literals learned by Boolean propagation, added (`Telos/Core/Step/Learn.lean`). -/
  | learn (L : LearnPlan)
  /-- A diamond or a bound on both branches of an arithmetic conditional. -/
  | staticLearn
  /-- An equality of concatenations split after `i` and `j` components
  (`Telos/Core/Theory/Strings/StrSplit.lean`). -/
  | strSplit (i j : Nat)
  /-- `(>= t 0)` to `true` for a sum or product of non-negative integer
  constants and string lengths (`Telos/Core/Theory/Strings/Entail.lean`). -/
  | entail
  /-- The signs of the factors in `h` determine the sign of `m`. -/
  | arithMultSign (h m : Node)
  /-- `(distinct x₁ … xₙ)` to its disequalities (CPC's `distinct_elim`,
  `Telos/Core/Theory/Builtin/DistinctElim.lean`). -/
  | distinctElim
  /-- `(distinct x₁ … xₙ)` to `false`, for `xᵢ` and `xⱼ` the same node (CPC's
  `distinct-false`). -/
  | distinctDup (i j : Nat)
  /-- Isolate `x` in an equality between a modular sum and `r`. -/
  | bvAddSolve (w : Nat) (before : List Node) (x : Node) (after : List Node) (r : Node)
  /-- Reorder a modular sum or product, printed as `bv_poly_norm`. -/
  | bvPermute
  /-- Equal polynomials modulo the word modulus, printed as `bv_poly_norm`. -/
  | bvPoly
  /-- Cancel terms in a modular equality, allowing the sides to exchange. -/
  | bvPolyEq (w : Nat) (flip : Bool) (l r a b : Node)
  | bvScaleSolve (s : BvScaleSolve.Scale) (w : Nat) (x r : Node)
  /-- `((_ extract hi lo) (concat cs…))` to the extracts of the children. -/
  | bvExtractConcat (hi lo : Int) (cs : Array Node)
  /-- `(concat cs…)` with its adjacent extracts merged. -/
  | bvConcatMerge (cs : Array Node)
  /-- `((_ extract w-1 0) m)` to `m`, of width `w`. -/
  | bvExtractWhole
  /-- Equal `bvxor`s, as sums of terms that cancel in pairs. -/
  | bvXorNorm
  /-- Equal `bvand`s or `bvor`s, as sets of literals. -/
  | bvBitNorm (op : BitOp)
  /-- A rule of a bit-vector operator. -/
  | bvWord (r : WordRule)

/-- The side condition of a step from `n` to `m`. -/
def SemProc.Ok : SemProc → Node → Node → Prop
  | .reorg, n, m =>
    n.isAndApp = true ∧ m.isAndApp = true ∧ n.andShapeOk = true ∧ m.andShapeOk = true ∧
      (∀ c ∈ m.conjuncts, c ∈ n.conjuncts) ∧ (∀ c ∈ n.conjuncts, c ∈ m.conjuncts)
  | .learn L, n, m => L.Ok n m = true
  | .staticLearn, n, m => n = Node.mkTrue ∧ StaticLearn.check m = true
  | .strSplit i j, n, m => StrSplit.ok i j n m = true
  | .entail, n, m => Entail.ok n m = true
  | .arithMultSign h u, n, m => ArithMult.signOk h u n = true ∧ m = Node.mkTrue
  | .distinctElim, n, m => DistinctElimOk n m
  | .distinctDup i j, n, m => DistinctDupOk i j n m
  | .bvAddSolve w before x after r, n, m => BvAddSolve.Ok w before x after r n m
  | .bvPermute, n, m => BvAddSolve.permutationOk n m = true
  | .bvPoly, n, m => BvPoly.check n m = true
  | .bvPolyEq w flip l r a b, n, m => BvPoly.EqOk w flip l r a b n m
  | .bvScaleSolve s w x r, n, m => BvScaleSolve.Ok s w x r n m
  | .bvExtractConcat hi lo cs, n, m => ExtractConcat.Ok hi lo cs n m
  | .bvConcatMerge cs, n, m => ConcatMerge.Ok cs n m
  | .bvExtractWhole, n, m => ConcatMerge.WholeOk n m
  | .bvXorNorm, n, m => XorNorm.Ok n m
  | .bvBitNorm op, n, m => BitNorm.Ok op n m
  | .bvWord r, n, m => r.Ok n m

instance (p : SemProc) (n m : Node) : Decidable (p.Ok n m) := by
  cases p <;> unfold SemProc.Ok <;> infer_instance

/-- Whether every node of `as` is one of `bs`, by a hash set of `bs`. -/
def subsetBy (as bs : List Node) : Bool :=
  let s : Std.HashSet Key := Std.HashSet.ofList (bs.map Key.mk)
  as.all fun c => s.contains ⟨c⟩

theorem subsetBy_mem {as bs : List Node} (h : subsetBy as bs = true) : ∀ c ∈ as, c ∈ bs := by
  intro c hc
  simp only [subsetBy, List.all_eq_true, Std.HashSet.contains_ofList] at h
  have := h c hc
  simp only [List.contains_iff_mem, List.mem_map] at this
  obtain ⟨d, hd, e⟩ := this
  cases e
  exact hd

/-- The side condition of `p`, decided in linear time. -/
def SemProc.check : SemProc → Node → Node → Bool
  | .reorg, n, m =>
    n.isAndApp && m.isAndApp && n.andShapeOk && m.andShapeOk &&
      (let cn := n.conjuncts; let cm := m.conjuncts; subsetBy cm cn && subsetBy cn cm)
  | .learn L, n, m => L.Ok n m
  | .staticLearn, n, m => n == Node.mkTrue && StaticLearn.check m
  | .strSplit i j, n, m => StrSplit.ok i j n m
  | .entail, n, m => Entail.ok n m
  | .arithMultSign h u, n, m => ArithMult.signOk h u n && m == Node.mkTrue
  | .distinctElim, n, m => decide (DistinctElimOk n m)
  | .distinctDup i j, n, m => decide (DistinctDupOk i j n m)
  | .bvAddSolve w before x after r, n, m => decide (BvAddSolve.Ok w before x after r n m)
  | .bvPermute, n, m => BvAddSolve.permutationOk n m
  | .bvPoly, n, m => BvPoly.check n m
  | .bvPolyEq w flip l r a b, n, m => decide (BvPoly.EqOk w flip l r a b n m)
  | .bvScaleSolve s w x r, n, m => decide (BvScaleSolve.Ok s w x r n m)
  | .bvExtractConcat hi lo cs, n, m => decide (ExtractConcat.Ok hi lo cs n m)
  | .bvConcatMerge cs, n, m => decide (ConcatMerge.Ok cs n m)
  | .bvExtractWhole, n, m => decide (ConcatMerge.WholeOk n m)
  | .bvXorNorm, n, m => XorNorm.check n m
  | .bvBitNorm op, n, m => BitNorm.check op n m
  | .bvWord r, n, m => decide (r.Ok n m)

theorem SemProc.check_ok {p : SemProc} {n m : Node} (h : p.check n m = true) : p.Ok n m := by
  cases p
  case learn L => exact h
  case staticLearn => simpa only [SemProc.Ok, SemProc.check, Bool.and_eq_true, beq_iff_eq] using h
  case strSplit i j => exact h
  case entail => exact h
  case arithMultSign => simpa only [SemProc.Ok, SemProc.check, Bool.and_eq_true, beq_iff_eq] using h
  case distinctElim => exact of_decide_eq_true h
  case distinctDup => exact of_decide_eq_true h
  case bvAddSolve => exact of_decide_eq_true h
  case bvPermute => exact h
  case bvPoly => exact h
  case bvPolyEq => exact of_decide_eq_true h
  case bvScaleSolve => exact of_decide_eq_true h
  case bvExtractConcat => exact of_decide_eq_true h
  case bvConcatMerge => exact of_decide_eq_true h
  case bvExtractWhole => exact of_decide_eq_true h
  case bvXorNorm => exact h
  case bvBitNorm => exact h
  case bvWord => exact of_decide_eq_true h
  simp only [SemProc.check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅, h₆⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, subsetBy_mem h₅, subsetBy_mem h₆⟩

end Telos
