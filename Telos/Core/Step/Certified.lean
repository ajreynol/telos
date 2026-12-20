import Telos.Core.Node.CheckedTypeSound
import Telos.Core.Node.OfEo
import Telos.Core.Node.DecEq
import Cpc.TranslationChecks
import Telos.Core.RuleNames
import Telos.Core.Profile
import Telos.Core.Step.Static
import Telos.Core.Step.Semantic
import Telos.Core.Step.Tri
import Telos.Core.Theory.Arith.NumericList
import Telos.Core.Theory.Arith.SumUb
import Telos.Core.Theory.Strings.ContainsConcat
import Telos.Core.Theory.Strings.ContainsSplitChar
import Telos.Core.Theory.Strings.IndexofStrip
import Telos.Core.Theory.Strings.LenUnify
import Telos.Core.Theory.Strings.SeqEmpty
import Telos.Core.Theory.Strings.SeqNe
import Telos.Core.Theory.Strings.StrConcat
import Telos.Core.Theory.Strings.SubstrConcatTail
import Telos.Core.Theory.Strings.SubstrInclude

/-!
# Certified rewrite steps

`Certified n m` chains rewrites justified by node checks, certified premises
and congruence. A certificate carries no CPC commands. `ProvesEq` specifies
what the verification theorems establish for static steps.

`Certified.equiv` (`verification/TelosProofs/Core/Step/Certified.lean`) proves
that every such chain preserves the value of a well-typed input. The theory
rewriters only need to construct the certificates.
-/

open Eo

namespace Telos

/-- The specification of a run from the empty checker state. -/
noncomputable def runFromEmpty (cs : CCmdList) : CState :=
  __eo_invoke_cmd_list CState.nil cs

/-- `cs` proves `(= n m)`: it meets Logos's translation side conditions, its run
from the empty state is closed (not stuck, no open `assume_push`), and the last
fact proven is `(= n m)`. These are the hypotheses of Logos's
`proven_from_empty_valid`. -/
def ProvesEq (cs : CCmdList) (n m : Node) : Prop :=
  CmdListTranslationOk cs ∧ __eo_state_is_closed (runFromEmpty cs) = true ∧
    __eo_state_proven_nth (runFromEmpty cs) 0 = eqFormula n m

/-- A chain of certified steps from `n` to `m`, at the top or below an operator.
It keeps the data needed for CPC proof output (`Telos/Core/Proof/`). Its proof
fields are erased at run time. -/
inductive Certified : Node → Node → Type
  | refl (n : Node) : Certified n n
  /-- Use a certified rewrite backwards. Its original input must be well typed
  to invoke the equivalence theorem in the forward direction. -/
  | symm {n k m : Node} : k.WellTyped → Certified k n → Certified k m → Certified n m
  /-- A rewrite of the child `i` of an application whose operator is congruent
  in its children (`Node.Equiv.congr`), all of which are well typed. -/
  | congrArg {op : Op} {cs : Array Node} {m : Node} (i : Nat) (c' : Node) (hi : i < cs.size) :
      op.isChildCongruent = true →
      (op.childrenTypedOfParent = true ∨ ∀ c ∈ cs.toList, c.WellTyped) →
      Certified cs[i] c' → Certified (.app op (cs.set i c')) m → Certified (.app op cs) m
  /-- A rewrite of every child of such an application. -/
  | congr {op : Op} {cs ds : Array Node} {m : Node} (hsize : cs.size = ds.size) :
      op.isChildCongruent = true →
      (op.childrenTypedOfParent = true ∨ ∀ c ∈ cs.toList, c.WellTyped) →
      ((i : Nat) → (hi : i < cs.size) → Certified cs[i] (ds[i]'(hsize ▸ hi))) →
      Certified (.app op ds) m → Certified (.app op cs) m
  /-- A statically justified step: `p.Ok n k` holds, and the CPC commands
  `p.cmds n k` are accepted by Logos's checker by a theorem
  (`StaticProc.provesEq`), so they are not run (`Telos/Core/Step/Static.lean`). -/
  | static {n k m : Node} (p : StaticProc) : p.Ok n k → Certified k m → Certified n m
  /-- A semantically justified step: `p.Ok n k` holds, which implies that `n`
  and `k` are equivalent by a theorem (`SemProc.equiv`,
  `Telos/Core/Step/Semantic.lean`). CPC steps are built only on export. -/
  | semantic {n k m : Node} (p : SemProc) : p.Ok n k → Certified k m → Certified n m
  /-- A triangular substitution step on a conjunction (`Telos/Core/Step/Tri.lean`):
  `P.Ok n k` holds, with the certified rewrites its chains use. -/
  | tri {n k m : Node} (P : TriPlan) : P.Ok n k = true →
      ((r : Nat) → (hr : r < P.rws.size) → Certified P.rws[r].1 P.rws[r].2) →
      Certified k m → Certified n m
  /-- A containment rewrite from the certified result for one component of a concatenation. -/
  | containsConcat {m : Node} (c : ContainsConcat) :
      c.check = true → Certified c.premise c.rhs → Certified c.rhs m → Certified c.lhs m
  /-- Split containment using the certified length of the needle. -/
  | containsSplitChar {m : Node} (c : ContainsSplitChar) :
      c.check = true → Certified c.premise ContainsSplitChar.one →
      Certified c.rhs m → Certified c.lhs m
  /-- Skip the first component when the substring starts at or beyond its end. -/
  | substrConcatTail {m : Node} (c : SubstrConcatTail) :
      c.check = true → Certified c.premise Node.mkTrue → Certified c.rhs m → Certified c.lhs m
  /-- A rewrite at a selected operand of a numeric sum or product. -/
  | numericList {m : Node} (c : NumericList) : c.Ok →
      ((i : Nat) → (hi : i < c.premises.length) → Certified c.premises[i].1 c.premises[i].2) →
      Certified c.rhs m → Certified c.lhs m
  /-- Convert or compare concatenations from certified facts about their pieces. -/
  | strConcat {m : Node} (c : StrConcat) : c.Ok →
      ((i : Nat) → (hi : i < c.premises.length) → Certified c.premises[i].1 c.premises[i].2) →
      Certified c.rhs m → Certified c.lhs m
  /-- A sequence rule with an explicit type argument and at most one premise. -/
  | seqEmpty {m : Node} (c : SeqEmpty) : c.Ok →
      ((p : Node × Node) → p ∈ c.premise → Certified p.1 p.2) →
      Certified c.rhs m → Certified c.lhs m
  /-- Keep part or all of a concatenation's first component using a length bound. -/
  | substrInclude {m : Node} (c : SubstrInclude) :
      c.check = true → Certified c.premise Node.mkTrue → Certified c.rhs m → Certified c.lhs m
  /-- Simplify a regex union or intersection using a certified membership test. -/
  | reConstElim {m : Node} (c : ReConstElim) :
      c.check = true → Certified c.premise c.value → Certified c.rhs m → Certified c.lhs m
  /-- Two provably different singleton languages cannot intersect. -/
  | reInterConflict {m : Node} (c : ReInterConflict) :
      c.check = true → Certified c.premise Node.mkFalse → Certified ReInterConflict.rhs m → Certified c.lhs m
  /-- Drop a nullable operand adjacent to the universal regex. -/
  | reConcatNullable {m : Node} (c : ReConcat.Nullable) :
      c.check = true → Certified c.premise Node.mkTrue → Certified c.rhs m → Certified c.lhs m
  /-- Shift a successful search past a prefix by the certified offset. -/
  | indexofStrip {m : Node} (c : IndexofStrip) :
      c.check = true → Certified c.offset c.difference → Certified c.nonneg Node.mkTrue →
      Certified c.bound Node.mkTrue → Certified c.contains Node.mkTrue →
      Certified c.rhs m → Certified c.lhs m
  /-- The marked components are empty under the input equality. Replacing
  them by empty strings and rewriting gives the shorter concatenation. -/
  | lenUnify {m : Node} (c : LenUnify) : c.check = true →
      ((i : Nat) → (hi : i < c.zeros.size) →
        Certified (LenUnify.bound c.zeros[i].2 c.x) Node.mkTrue) →
      ((i : Nat) → (hi : i < c.zeros.size) →
        Certified (LenUnify.bound c.zeros[i].2 c.y) (Node.notNode (LenUnify.positive c.zeros[i].1))) →
      Certified c.masked c.kept → Certified c.rhs m → Certified c.lhs m
  /-- A step by a rule from premises (`TRule.PremOk`): for each `(a, b, c)` of
  `ps`, the premise `(= a b)`, proven by certified rewrites of `a` and of `b` to
  `c`. Logos's soundness of the rule's step from valid premises makes it an
  equivalence (`TRule.premOk_equiv`); its program is not run. -/
  | prem {n k m : Node} (r : TRule) (args : List Node) (ps : List (Node × Node × Node)) :
      r.PremOk args (ps.map fun p => (p.1, p.2.1)) n k →
      ((i : Nat) → (hi : i < ps.length) → Certified ps[i].1 ps[i].2.2) →
      ((i : Nat) → (hi : i < ps.length) → Certified ps[i].2.1 ps[i].2.2) →
      Certified k m → Certified n m
  /-- A conjunct of a lemma: from a rewrite of `true` to the conjunction
`(and cs)`, the rewrite of `true` to its conjunct `cs[j]` (CPC's `true_elim`
and `and_elim`, `true_conjunct_equiv`), with no run of Logos's checker. -/
  | andElim {cs : Array Node} {m : Node} (j : Nat) (hj : j < cs.size) :
      Certified Node.mkTrue (.app (.kind .AND) cs) → Certified cs[j] m → Certified Node.mkTrue m
  /-- A rewrite by a lemma: from a rewrite of `true` to the equation `(= a b)`,
  the rewrite of `a` to `b` (CPC's `symm` and `true_elim`, `true_eq_equiv`),
  with no run of Logos's checker. -/
  | ofEq {a b m : Node} :
      Certified Node.mkTrue (Node.eqNode a b) → Certified b m → Certified a m
  /-- Two constant sets are unequal if they disagree on membership of `x`.
  The witness is for certification. CPC exports this as `distinct_values`. -/
  | setNe {a b m : Node} (x : Node) :
      (Node.eqNode a b).smtTypeF = .Bool →
      (Node.eqNode (SetsLemma.member x a) (SetsLemma.member x b)).WellTyped →
      Certified (Node.eqNode (SetsLemma.member x a) (SetsLemma.member x b)) Node.mkFalse →
      Certified Node.mkFalse m → Certified (Node.eqNode a b) m
  /-- Sequence values of different lengths or with a certified unequal pair
  of elements. The exported proof uses `distinct_values` for the sequences. -/
  | seqNe {a b p m : Node} :
      (Node.eqNode a b).smtTypeF = .Bool → SeqNe.premise? a b = some p → p.WellTyped →
      Certified p Node.mkFalse → Certified Node.mkFalse m → Certified (Node.eqNode a b) m
  /-- Add two certified bounds by `arith_sum_ub`. -/
  | arithSum {m : Node} (s : ArithSum) :
      s.check = true → Certified s.left Node.mkTrue → Certified s.right Node.mkTrue →
      Certified Node.mkTrue m → Certified s.result m
  /-- A rewrite of the well-typed body of a quantifier
  (`Node.Equiv.congr_binder`). -/
  | congrBody {k : Kind} {vs body body' m : Node} {pats : List Node} :
      k.isQuantifier = true → body.WellTyped → Certified body body' →
      Certified (.app (.kind k) ⟨vs :: body' :: pats⟩) m →
      Certified (.app (.kind k) ⟨vs :: body :: pats⟩) m

def Certified.trans {a b c : Node} : Certified a b → Certified b c → Certified a c
  | .refl _, h₂ => h₂
  | .symm ht c r, h₂ => .symm ht c (r.trans h₂)
  | .congrArg i c' hi hop hwt hc r, h₂ => .congrArg i c' hi hop hwt hc (r.trans h₂)
  | .congr hsize hop hwt hc r, h₂ => .congr hsize hop hwt hc (r.trans h₂)
  | .congrBody hk hb hc r, h₂ => .congrBody hk hb hc (r.trans h₂)
  | .static p h r, h₂ => .static p h (r.trans h₂)
  | .semantic p h r, h₂ => .semantic p h (r.trans h₂)
  | .tri P h rws r, h₂ => .tri P h rws (r.trans h₂)
  | .prem r args ps h ca cb rest, h₂ => .prem r args ps h ca cb (rest.trans h₂)
  | .containsConcat c h p rest, h₂ => .containsConcat c h p (rest.trans h₂)
  | .containsSplitChar c h p rest, h₂ => .containsSplitChar c h p (rest.trans h₂)
  | .substrConcatTail c h p rest, h₂ => .substrConcatTail c h p (rest.trans h₂)
  | .substrInclude c h p rest, h₂ => .substrInclude c h p (rest.trans h₂)
  | .numericList c h ps rest, h₂ => .numericList c h ps (rest.trans h₂)
  | .strConcat c h ps rest, h₂ => .strConcat c h ps (rest.trans h₂)
  | .seqEmpty c h ps rest, h₂ => .seqEmpty c h ps (rest.trans h₂)
  | .reConstElim c h p rest, h₂ => .reConstElim c h p (rest.trans h₂)
  | .reInterConflict c h p rest, h₂ => .reInterConflict c h p (rest.trans h₂)
  | .reConcatNullable c h p rest, h₂ => .reConcatNullable c h p (rest.trans h₂)
  | .indexofStrip c h e a b p rest, h₂ => .indexofStrip c h e a b p (rest.trans h₂)
  | .lenUnify c h g z k rest, h₂ => .lenUnify c h g z k (rest.trans h₂)
  | .andElim j hj c rest, h₂ => .andElim j hj c (rest.trans h₂)
  | .ofEq c rest, h₂ => .ofEq c (rest.trans h₂)
  | .setNe x ht hp c rest, h₂ => .setNe x ht hp c (rest.trans h₂)
  | .seqNe ht he hp c rest, h₂ => .seqNe ht he hp c (rest.trans h₂)
  | .arithSum s h l r rest, h₂ => .arithSum s h l r (rest.trans h₂)

private theorem Certified.trans_refl {a b : Node} (h : Certified a b) :
    h.trans (.refl b) = h := by
  induction h <;> simp_all only [Certified.trans]

/-- Appending reflexivity can reuse the whole certificate, including its nodes. -/
private def Certified.transFast {a b c : Node} (h₁ : Certified a b) :
    Certified b c → Certified a c
  | .refl _ => h₁
  | h₂ => h₁.trans h₂

@[csimp] theorem Certified.trans_csimp : @Certified.trans = @Certified.transFast := by
  funext a b c h₁ h₂
  cases h₂ <;> simp only [Certified.transFast, Certified.trans_refl]

/-- A certified rewrite of `n`: the result, and how it was obtained. -/
abbrev Rw (n : Node) := (m : Node) × Certified n m

namespace Rw

/-- No rewrite. -/
def id (n : Node) : Rw n := ⟨n, .refl n⟩

/-- Capture-avoiding renaming shared by prenex rewriting and the solver. -/
def alpha (r : Node) (vs ts : List Node) : Option (Rw r) :=
  match hr : QuantLemma.alpha? r vs ts with
  | some m =>
    if ht : (Node.eqNode r m).checkedBool then
      some ⟨m, .static (.quantAlpha vs ts) ⟨hr, ht⟩ (.refl m)⟩
    else none
  | none => none

/-- Reverse a rewrite whose result is the requested starting node. -/
def reverse (a : Node) {b : Node} (r : Rw b) : Option (Rw a) :=
  if h : r.1 = a then
    if ht : b.checkedType.isSome then some ⟨b, .symm (Node.checkedType_wellTyped ht) (h ▸ r.2) (.refl b)⟩ else none
  else none

instance (n : Node) : Inhabited (Rw n) := ⟨id n⟩

/-- `r` followed by `s`. -/
def trans {n : Node} (r : Rw n) (s : Rw r.1) : Rw n := ⟨s.1, r.2.trans s.2⟩

/-- Rewrite every child of `.app op cs` by `f`, when the operator is congruent in
its children and they are all well typed. Each child is rewritten once. -/
def congr (op : Op) (cs : Array Node) (f : (c : Node) → Rw c)
    (hop : op.isChildCongruent = true)
    (hwt : op.childrenTypedOfParent = true ∨ ∀ c ∈ cs.toList, c.WellTyped) :
    Rw (.app op cs) :=
  let rs : Array ((c : Node) × Rw c) := cs.map fun c => ⟨c, f c⟩
  let ds := rs.map (·.2.1)
  have hsize : cs.size = ds.size := by simp [ds, rs]
  ⟨.app op ds, .congr hsize hop hwt (fun i hi =>
    have hr : i < rs.size := by simpa [rs] using hi
    match h : rs[i] with
    | ⟨c, m, cert⟩ =>
      have e₁ : c = cs[i] := by
        have := congrArg Sigma.fst h
        simp [rs] at this
        exact this.symm
      have e₂ : m = ds[i]'(hsize ▸ hi) := by
        simp only [ds, Array.getElem_map]; exact (congrArg (fun x => x.2.1) h).symm
      cast (by rw [e₁, e₂]) cert) (.refl _)⟩

private def sameChildResults (rs : List ((c : Node) × Rw c)) :
    Decidable (rs.map (·.1) = rs.map (·.2.1)) :=
  match rs with
  | [] => isTrue rfl
  | ⟨c, r⟩ :: rs =>
    letI := sameChildResults rs
    decidable_of_iff (c = r.1 ∧ rs.map (·.1) = rs.map (·.2.1)) (by simp)

/-- `congr` with the rewrites of the children given in order, as a list.
Reuse a supplied application if the child results match its children. -/
def congrList (op : Op) (cs : Array Node) (rs : List ((c : Node) × Rw c))
    (hrs : rs.map (·.1) = cs.toList) (hop : op.isChildCongruent = true)
    (hwt : op.childrenTypedOfParent = true ∨ ∀ c ∈ cs.toList, c.WellTyped)
    (original : Option {n : Node // n = .app op cs} := none) : Rw (.app op cs) :=
  -- (in an array: the certificate's readers look up each child by its index)
  let arr := rs.toArray
  let build (ds : Array Node) (hds : ds = (rs.map (·.2.1)).toArray)
      (target : Node) (ht : target = .app op ds) : Rw (.app op cs) :=
    have hlen : rs.length = cs.size := by
      have := congrArg List.length hrs; simpa using this
    have hsize : cs.size = ds.size := by simp [hds, hlen]
    let tail := cast (congrArg (fun src => Certified src target) ht) (.refl target)
    ⟨target, .congr hsize hop hwt (fun i hi =>
      have hr : i < rs.length := by omega
      have ha : i < arr.size := by simpa [arr] using hr
      have e₀ : arr[i].1 = cs[i] := by
        have := congrArg (·[i]?) hrs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some,
          Array.getElem?_toList] at this
        rw [Array.getElem?_eq_getElem hi] at this
        simpa [arr] using Option.some.inj this
      have e₃ : arr[i].2.1 = ds[i]'(hsize ▸ hi) := by simp [hds, arr]
      match h : arr[i] with
      | ⟨c, m, cert⟩ =>
        have e₁ : c = cs[i] := by rw [h] at e₀; exact e₀
        have e₂ : m = ds[i]'(hsize ▸ hi) := by rw [h] at e₃; exact e₃
        cast (by rw [e₁, e₂]) cert) tail⟩
  let rebuild (_ : Unit) :=
    let ds := (rs.map (·.2.1)).toArray
    build ds rfl (.app op ds) rfl
  match original with
  | none => rebuild ()
  | some ⟨original, ho⟩ =>
    letI := sameChildResults rs
    if same : rs.map (·.1) = rs.map (·.2.1) then
      build cs (by rw [← same, hrs]) original ho
    else rebuild ()

end Rw

end Telos
