import Telos.Core.Node.TermEq
import Telos.Core.Node.SortTyCache
import Cpc.Logos

/-!
CPC's checker tests the Eunoia type of each fact it pushes. Cache types and
datatype declaration comparisons across one proof run.
-/

open Eo SmtEval

namespace Telos.CheckType

private def unary : UserOp → Option (Term → Term)
  | .not => some __eo_typeof_not
  | ._at_purify => some __eo_typeof__at_purify
  | .__eoo_neg_2 | .abs => some __eo_typeof_abs
  | .str_len => some __eo_typeof_str_len
  | .str_to_code | .str_to_int => some __eo_typeof_str_to_code
  | .str_from_code | .str_from_int => some __eo_typeof_str_from_code
  | .str_to_re => some __eo_typeof_str_to_re
  | .bvnot | .bvneg => some __eo_typeof_bvnot
  | .bvnego => some __eo_typeof_bvnego
  | .bvredand | .bvredor => some __eo_typeof_bvredand
  | ._at_bvsize | .ubv_to_int | .sbv_to_int => some __eo_typeof__at_bvsize
  | .re_mult | .re_plus | .re_opt | .re_comp => some __eo_typeof_re_mult
  | .BitVec => some __eo_typeof_BitVec
  | .Seq | ._at__at_TypedList | .Set => some __eo_typeof_Seq
  | .distinct => some __eo_typeof_distinct
  | .to_real => some __eo_typeof_to_real
  | .to_int => some __eo_typeof_to_int
  | .is_int => some __eo_typeof_is_int
  | .int_pow2 | .int_log2 | ._at_int_div_by_zero | ._at_mod_by_zero => some __eo_typeof_int_pow2
  | .int_ispow2 => some __eo_typeof_int_ispow2
  | .str_rev => some __eo_typeof_str_rev
  | .str_to_lower | .str_to_upper => some __eo_typeof_str_to_lower
  | .str_is_digit => some __eo_typeof_str_is_digit
  | .seq_unit => some __eo_typeof_seq_unit
  | ._at_strings_stoi_non_digit => some __eo_typeof_str_to_code
  | .set_singleton => some __eo_typeof_set_singleton
  | .set_choose => some __eo_typeof_set_choose
  | .set_is_empty | .set_is_singleton => some __eo_typeof_set_is_empty
  | ._at_div_by_zero => some __eo_typeof__at_div_by_zero
  | _ => none

private def binary : UserOp → Option (Term → Term → Term)
  | .and | .or | .imp | .xor => some __eo_typeof_or
  | .forall | .exists => some __eo_typeof_forall
  | .eq => some __eo_typeof_eq
  | .plus | .neg | .mult => some __eo_typeof_plus
  | .lt | .leq | .gt | .geq => some __eo_typeof_lt
  | .str_concat => some __eo_typeof_str_concat
  | .str_contains | .str_prefixof | .str_suffixof => some __eo_typeof_str_contains
  | .str_at => some __eo_typeof_str_at
  | .str_in_re => some __eo_typeof_str_in_re
  | .re_range => some __eo_typeof_re_range
  | .re_concat | .re_inter | .re_union | .re_diff => some __eo_typeof_re_concat
  | .concat => some __eo_typeof_concat
  | .bvand | .bvor | .bvnand | .bvnor | .bvxor | .bvxnor | .bvadd | .bvmul | .bvudiv | .bvurem
  | .bvsub | .bvsdiv | .bvsrem | .bvsmod | .bvshl | .bvlshr | .bvashr => some __eo_typeof_bvand
  | .bvcomp | .bvultbv | .bvsltbv => some __eo_typeof_bvcomp
  | .bvult | .bvule | .bvugt | .bvuge | .bvslt | .bvsle | .bvsgt | .bvsge
  | .bvuaddo | .bvsaddo | .bvumulo | .bvsmulo | .bvusubo | .bvssubo | .bvsdivo => some __eo_typeof_bvult
  | ._at__at_Pair | .Array | .Tuple => some __eo_typeof__at__at_Pair
  | ._at__at_pair => some __eo_typeof__at__at_pair
  | ._at__at_TypedList_cons => some __eo_typeof__at__at_TypedList_cons
  | .div | .mod | .div_total | .mod_total | ._at_strings_itos_result => some __eo_typeof_div
  | .divisible => some __eo_typeof_divisible
  | .select => some __eo_typeof_select
  | ._at_array_deq_diff => some __eo_typeof__at_array_deq_diff
  | ._at_from_bools => some __eo_typeof__at_from_bools
  | .str_lt | .str_leq => some __eo_typeof_str_lt
  | .seq_nth => some __eo_typeof_seq_nth
  | ._at_strings_deq_diff | ._at_strings_num_occur => some __eo_typeof__at_strings_deq_diff
  | ._at_strings_stoi_result => some __eo_typeof__at_strings_stoi_result
  | ._at_strings_num_occur_re => some __eo_typeof__at_strings_num_occur_re
  | .tuple => some __eo_typeof_tuple
  | .set_union | .set_inter | .set_minus => some __eo_typeof_set_union
  | .set_member => some __eo_typeof_set_member
  | .set_subset => some __eo_typeof_set_subset
  | .set_insert => some __eo_typeof_set_insert
  | ._at_sets_deq_diff => some __eo_typeof__at_sets_deq_diff
  | .qdiv | .qdiv_total => some __eo_typeof_qdiv
  | ._at__at_mon => some __eo_typeof__at__at_mon
  | ._at__at_poly => some __eo_typeof__at__at_poly
  | ._at__at_aci_sorted => some __eo_typeof__at__at_aci_sorted
  | _ => none

private def ternary : UserOp → Option (Term → Term → Term → Term)
  | .ite => some __eo_typeof_ite
  | .str_substr => some __eo_typeof_str_substr
  | .str_replace | .str_replace_all => some __eo_typeof_str_replace
  | .str_indexof | ._at_strings_occur_index => some __eo_typeof_str_indexof
  | .bvite => some __eo_typeof_bvite
  | .store => some __eo_typeof_store
  | .str_update => some __eo_typeof_str_update
  | .str_replace_re | .str_replace_re_all => some __eo_typeof_str_replace_re
  | .str_indexof_re | ._at_strings_occur_index_re => some __eo_typeof_str_indexof_re
  | _ => none

/-- The typing of an operator with one index `i` applied to `a`, from the types
of `i` and `a`. -/
private def indexed1 : UserOp1 → Option (Term → Term → Term → Term)
  | .repeat => some __eo_typeof_repeat
  | .zero_extend | .sign_extend => some __eo_typeof_zero_extend
  | .rotate_left | .rotate_right => some __eo_typeof_rotate_left
  | .int_to_bv => some __eo_typeof_int_to_bv
  | .re_exp => some __eo_typeof_re_exp
  | _ => none

/-- The typing of an operator with two indices. -/
private def indexed2 : UserOp2 → Option (Term → Term → Term → Term → Term → Term)
  | .extract => some __eo_typeof_extract
  | .re_loop => some __eo_typeof_re_loop
  | _ => none

private theorem unary_eq {op : UserOp} {f : Term → Term} (h : unary op = some f) (a : Term) :
    __eo_typeof (.Apply (.UOp op) a) = f (__eo_typeof a) := by
  cases op <;> simp_all only [unary, reduceCtorEq, Option.some.injEq] <;> subst f <;> rfl

private theorem binary_eq {op : UserOp} {f : Term → Term → Term} (h : binary op = some f) (a b : Term) :
    __eo_typeof (.Apply (.Apply (.UOp op) a) b) = f (__eo_typeof a) (__eo_typeof b) := by
  cases op <;> simp_all only [binary, reduceCtorEq, Option.some.injEq] <;> subst f <;> rfl

private theorem ternary_eq {op : UserOp} {f : Term → Term → Term → Term}
    (h : ternary op = some f) (a b c : Term) :
    __eo_typeof (.Apply (.Apply (.Apply (.UOp op) a) b) c) =
      f (__eo_typeof a) (__eo_typeof b) (__eo_typeof c) := by
  cases op <;> simp_all only [ternary, reduceCtorEq, Option.some.injEq] <;> subst f <;> rfl

private theorem indexed1_eq {op : UserOp1} {f : Term → Term → Term → Term}
    (h : indexed1 op = some f) (i a : Term) :
    __eo_typeof (.Apply (.UOp1 op i) a) = f (__eo_typeof i) i (__eo_typeof a) := by
  cases op <;> simp_all only [indexed1, reduceCtorEq, Option.some.injEq] <;> subst f <;> rfl

private theorem indexed2_eq {op : UserOp2} {f : Term → Term → Term → Term → Term → Term}
    (h : indexed2 op = some f) (i j a : Term) :
    __eo_typeof (.Apply (.UOp2 op i j) a) =
      f (__eo_typeof i) i (__eo_typeof j) j (__eo_typeof a) := by
  cases op <;> simp_all only [indexed2, reduceCtorEq, Option.some.injEq] <;> subst f <;> rfl

private def applicationHead : Term → Bool
  | .Apply f _ => applicationHead f
  | .UConst .. | .Var .. | .DtCons .. | .DtSel .. => true
  | _ => false

private theorem typeof_application (f a : Term) (hf : applicationHead f = true) :
    __eo_typeof (.Apply f a) = __eo_typeof_apply (__eo_typeof f) (__eo_typeof a) := by
  -- The specialized application cases in CPC inspect at most four arguments.
  cases f <;> simp only [applicationHead, Bool.false_eq_true] at hf <;> try rfl
  iterate 3
    rename_i f _
    cases f <;> simp only [applicationHead, Bool.false_eq_true] at hf <;> try rfl

private abbrev DeclComparison := (d : DatatypeDecl) × (e : DatatypeDecl) × Decidable (d = e)

structure Cache where
  private types : Node.TermMemo __eo_typeof := {}
  private declComparisons : Std.HashMap (USize × USize) DeclComparison := {}

private def declEqPtr (d e : DatatypeDecl) : Decidable (d = e) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) d e fun _ => inferInstance

private def declEq (d e : DatatypeDecl) : StateM Cache (Decidable (d = e)) := do
  let key := (Node.SortTyCache.declAddr d, Node.SortTyCache.declAddr e)
  if key.1 == key.2 then return declEqPtr d e
  -- Retain both declarations and check them before reusing the decision.
  let hit := (← get).declComparisons[key]?.bind fun ⟨d', e', result⟩ =>
    letI := declEqPtr d' d
    letI := declEqPtr e' e
    if h : d' = d ∧ e' = e then some (h.1 ▸ h.2 ▸ result) else none
  if let some result := hit then return result
  let result := declEqPtr d e
  modify fun c => { c with declComparisons := c.declComparisons.insert key ⟨d, e, result⟩ }
  return result

private def typeEq (A B : Term) : StateM Cache (Decidable (A = B)) := do
  if Node.termAddr A == Node.termAddr B then return Node.decTermEq A B
  match hA : A, hB : B with
  | .DatatypeType s d, .DatatypeType t e =>
    if hn : s = t then
      match ← declEq d e with
      | isTrue h => return isTrue (by rw [hA, hB, hn, h])
      | isFalse h => return isFalse (fun he => h (Term.DatatypeType.inj (hA.symm.trans (he.trans hB))).2)
    else return isFalse fun he => hn (Term.DatatypeType.inj (hA.symm.trans (he.trans hB))).1
  | _, _ => return Node.decTermEq A B

private def domainRange : Term → Option (Term × Term)
  | .Apply (.Apply .FunType A) B | .DtcAppType A B => some (A, B)
  | _ => none

private theorem typeof_apply_eq (F A : Term) :
    __eo_typeof_apply F A = match domainRange F with
      | some (D, R) => __eo_requires D A R
      | none => .Stuck := by
  rw [__eo_typeof_apply.eq_def]
  split <;> simp_all [domainRange]
  all_goals split <;> simp_all [__eo_requires, native_teq, native_ite, native_not]

private def applyType (F A : Term) : StateM Cache { T : Term // T = __eo_typeof_apply F A } := do
  match h : domainRange F with
  | none => return ⟨.Stuck, by rw [typeof_apply_eq, h]⟩
  | some (D, R) =>
    let decision ← typeEq D A
    letI := decision
    if he : D = A then
      if hs : A = .Stuck then
        return ⟨.Stuck, by simp [typeof_apply_eq, h, __eo_requires, native_teq, native_ite, native_not, he, hs]⟩
      else
        return ⟨R, by simp [typeof_apply_eq, h, __eo_requires, native_teq, native_ite, native_not, he, hs]⟩
    else return ⟨.Stuck, by simp [typeof_apply_eq, h, __eo_requires, native_teq, native_ite, he]⟩

private abbrev TypeOf (t : Term) := { ty : Term // ty = __eo_typeof t }
private instance (t : Term) : Inhabited (TypeOf t) := ⟨⟨__eo_typeof t, rfl⟩⟩

private def leafType (t : Term) : TypeOf t :=
  match t with
  | .Boolean _ => ⟨.Bool, rfl⟩
  | .Numeral _ => ⟨.UOp .Int, rfl⟩
  | .Rational _ => ⟨.UOp .Real, rfl⟩
  | .String _ => ⟨.Apply (.UOp .Seq) (.UOp .Char), rfl⟩
  | .Binary w _ => ⟨.Apply (.UOp .BitVec) (.Numeral w), rfl⟩
  | .Var (.String _) T | .UConst _ T => ⟨T, rfl⟩
  | .UOp .re_allchar | .UOp .re_none | .UOp .re_all => ⟨.UOp .RegLan, rfl⟩
  | t => ⟨__eo_typeof t, rfl⟩

private partial def typeOf (t : Term) : StateM Cache (TypeOf t) := do
  unless t matches .Apply .. | .DtCons .. | .DtSel .. do return leafType t
  let key := Node.termAddr t
  if let some ty := Node.TermMemo.find? (← get).types key t then return ty
  let ty ← match h : t with
    | .Apply (.UOp op) a => do
      match hf : unary op with
      | none => pure ⟨__eo_typeof t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← typeOf a
        pure ⟨f A, by rw [h, unary_eq hf, hA]⟩
    | .Apply (.Apply (.UOp op) a) b => do
      match hf : binary op with
      | none => pure ⟨__eo_typeof t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← typeOf a
        let ⟨B, hB⟩ ← typeOf b
        pure ⟨f A B, by rw [h, binary_eq hf, hA, hB]⟩
    | .Apply (.Apply (.Apply (.UOp op) a) b) c => do
      match hf : ternary op with
      | none => pure ⟨__eo_typeof t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← typeOf a
        let ⟨B, hB⟩ ← typeOf b
        let ⟨C, hC⟩ ← typeOf c
        pure ⟨f A B C, by rw [h, ternary_eq hf, hA, hB, hC]⟩
    | .Apply (.UOp1 op i) a => do
      match hf : indexed1 op with
      | none =>
        if hop : op = .is then
          let ⟨C, hC⟩ ← typeOf i
          let ⟨A, hA⟩ ← typeOf a
          pure ⟨__eo_typeof_is C A, by rw [h, hop, hC, hA]; rfl⟩
        else pure ⟨__eo_typeof t, rfl⟩
      | some f => do
        let ⟨I, hI⟩ ← typeOf i
        let ⟨A, hA⟩ ← typeOf a
        pure ⟨f I i A, by rw [h, indexed1_eq hf, hI, hA]⟩
    | .Apply (.UOp2 op i j) a => do
      match hf : indexed2 op with
      | none => pure ⟨__eo_typeof t, rfl⟩
      | some f => do
        let ⟨I, hI⟩ ← typeOf i
        let ⟨J, hJ⟩ ← typeOf j
        let ⟨A, hA⟩ ← typeOf a
        pure ⟨f I i J j A, by rw [h, indexed2_eq hf, hI, hJ, hA]⟩
    | .Apply f a => do
      if hf : applicationHead f = true then
        let ⟨F, hF⟩ ← typeOf f
        let ⟨A, hA⟩ ← typeOf a
        let ⟨T, hT⟩ ← applyType F A
        pure ⟨T, by rw [hT, hF, hA, h, typeof_application f a hf]⟩
      else pure ⟨__eo_typeof t, rfl⟩
    | _ => pure (leafType t)
  modify fun c => { c with types := c.types.insert key ⟨t, ty⟩ }
  return ty

private def isBoolType : Term → Term
  | .Stuck => .Stuck
  | .Bool => .Boolean true
  | _ => .Boolean false

private theorem isBoolType_eq (t : Term) : isBoolType t = __eo_eq t .Bool := by
  cases t <;> rfl

/-- A CPC term's type, reusing the cache's types of shared applications. -/
def typeOfCached (t : Term) : StateM Cache { ty : Term // ty = __eo_typeof t } := typeOf t

/-- Check a CPC term's type, visiting each shared application at most once. -/
def inferType (t : Term) : TypeOf t :=
  (typeOf t).run' {}

/-- The type check used when adding a fact to the checker state. -/
def isBool (t : Term) : StateM Cache { b : Term // b = __eo_is_bool_type t } := do
  if h : (t matches .Stuck) then
    return ⟨.Stuck, by cases t <;> simp_all [__eo_is_bool_type]⟩
  else
    let ⟨ty, hTy⟩ ← typeOf t
    return ⟨isBoolType ty, by rw [isBoolType_eq]; cases t <;> simp_all [__eo_is_bool_type]⟩

end Telos.CheckType
