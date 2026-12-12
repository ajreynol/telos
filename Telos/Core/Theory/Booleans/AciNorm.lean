import Std.Data.HashSet
import Cpc.Logos
import Telos.Core.Node.Key
import Telos.Core.Node.SmtTypeFast

/-!
# `aci_norm`

CPC's `aci_norm` accepts `(= n m)` when `n` and `m` have the same normal form
(`__get_aci_normal_form`): the operands of an application of an associative
operator, flattened, without its nil, kept in order for `str.++`, `re.++` and
`concat` (`__get_a_norm`), in any order for `bvxor`, and also without
repetitions for the idempotent operators `and`, `or`, `re.union`, `re.inter`,
`bvand` and `bvor` (`__get_ai_norm`).

Telos decides it on its own nodes, without translating them, in time linear in
the operands (`check`): one side is an application of such an operator `k`, and
the operands of both sides for `k` (`leaves`: the other side may be a single
operand, or the nil) are the same, compared as sets, multisets or lists (`Mode`).
The step is then `StaticProc.aci` (`Telos/Core/Step/Static.lean`), and
`verification/TelosProofs/Core/Theory/Booleans/AciNorm.lean` proves that Logos
accepts the command.
-/

open Eo
open Smtm

namespace Telos.Aci

/-- How `aci_norm` compares the operands of an operator. -/
inductive Mode where
  /-- As sets: the operator is idempotent and commutative. -/
  | set
  /-- As multisets: `bvxor`, which is commutative. -/
  | bag
  /-- As lists: the concatenations. -/
  | list
  deriving DecidableEq

/-- The operators that `aci_norm` normalizes. -/
def mode? : Kind → Option Mode
  | .AND | .OR | .REGEXP_UNION | .REGEXP_INTER | .BITVECTOR_AND | .BITVECTOR_OR => some .set
  | .BITVECTOR_XOR => some .bag
  | .STRING_CONCAT | .REGEXP_CONCAT | .BITVECTOR_CONCAT => some .list
  | _ => none

/-- Whether a node is the nil of the operator `k` for operands of type `T`:
its translation is then Logos's `__eo_nil`. `none` where telos does not decide
the step: on other types, and on bit-vectors of `2^32` bits or more (Logos's
nil of `bvand`, `bvor` and `bvxor` is stuck). -/
def nil? (k : Kind) (T : SmtType) : Option (Node → Bool) :=
  match k, T with
  | .AND, .Bool => some (· = .const (.boolean true))
  | .OR, .Bool => some (· = .const (.boolean false))
  | .REGEXP_UNION, .RegLan => some (· = .app (.kind .REGEXP_NONE) #[])
  | .REGEXP_INTER, .RegLan => some (· = .app (.kind .REGEXP_ALL) #[])
  | .REGEXP_CONCAT, .RegLan => some (· = .app (.kind .STRING_TO_REGEXP) #[.const (.string [])])
  | .BITVECTOR_CONCAT, .BitVec w => if w < 4294967296 then some (· = .const (.bitVector 0 0)) else none
  | .BITVECTOR_AND, .BitVec w =>
    if w < 4294967296 then some (· = .const (.bitVector w (2 ^ w - 1))) else none
  | .BITVECTOR_OR, .BitVec w | .BITVECTOR_XOR, .BitVec w =>
    if w < 4294967296 then some (· = .const (.bitVector w 0)) else none
  | .STRING_CONCAT, .Seq .Char => some (· = .const (.string []))
  -- (an empty sequence that translates to Logos's nil: the element type has
  -- one translation, `eoOfSmt`, but a type node may have others)
  | .STRING_CONCAT, .Seq _ =>
    let e := typedNilOfType .str_concat T
    some fun c => match c with
      | .const (.emptySeq _) => c.toEo == e
      | _ => false
  | _, _ => none

/-- The operands of `n` for the operator `k` whose nil is a node for which
`isNil` holds: those of an application of `k` with two children or more,
flattened, without the nil; any other node is its own operand. -/
def leaves (k : Kind) (isNil : Node → Bool) : Node → List Node
  | .app (.kind k') cs =>
    if k' = k ∧ 2 ≤ cs.size then cs.attach.toList.flatMap fun ⟨c, _⟩ => leaves k isNil c
    else if isNil (.app (.kind k') cs) then [] else [.app (.kind k') cs]
  | n => if isNil n then [] else [n]
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- Whether every node of `as` is one of `bs`, by a hash set of `bs`. -/
def subset (as bs : List Node) : Bool :=
  let s : Std.HashSet Key := Std.HashSet.ofList (bs.map Key.mk)
  as.all fun c => s.contains ⟨c⟩

theorem subset_mem {as bs : List Node} (h : subset as bs = true) : ∀ c ∈ as, c ∈ bs := by
  intro c hc
  simp only [subset, List.all_eq_true, Std.HashSet.contains_ofList] at h
  have := h c hc
  simp only [List.contains_iff_mem, List.mem_map] at this
  obtain ⟨d, hd, e⟩ := this
  cases e
  exact hd

/-- `as` sorted by hash, to compare multisets. -/
def sortByHash (as : List Node) : List Node := as.mergeSort fun a b => a.hash ≤ b.hash

/-- The operands of `n` and `m` for `k` are the same, compared as `md` says. -/
def same (md : Mode) (ln lm : List Node) : Bool :=
  match md with
  | .set => subset ln lm && subset lm ln
  | .bag => decide (sortByHash ln = sortByHash lm)
  | .list => decide (ln = lm)

/-- `n` is an application of an operator that `aci_norm` normalizes, with the
operands of `m`. -/
def okDir (n m : Node) : Bool :=
  match n with
  | .app (.kind k) cs =>
    match mode? k, nil? k n.smtTypeF with
    | some md, some isNil => 2 ≤ cs.size && same md (leaves k isNil n) (leaves k isNil m)
    | _, _ => false
  | _ => false

/-- The side condition of a step from `n` to `m`, decided in time linear in the
operands: either side is an application with the operands of the other, and
`(= n m)` is well typed. -/
def check (n m : Node) : Bool :=
  (okDir n m || okDir m n) && (Node.eqNode n m).smtTypeF = .Bool

/-- The side condition of a step from `n` to `m`. -/
def Ok (n m : Node) : Prop := check n m = true

instance (n m : Node) : Decidable (Ok n m) := inferInstanceAs (Decidable (_ = _))

end Telos.Aci

namespace Telos.AciConcat

/-- `(str.++ cs…)` is a concatenation of strings, whose nil is `""`. -/
def isConcat (cs : Array Node) : Bool :=
  2 ≤ cs.size && cs[0]?.any fun c => c.smtTypeF = .Seq .Char

end Telos.AciConcat
