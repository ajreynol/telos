import Telos.Core.Node.TermMemo
import Cpc.Logos

/-!
CPC's checker tests the Eunoia type of each fact it pushes. Cache these types
across one proof run, reusing Logos's typing rules for common applications.
-/

open Eo

namespace Telos.CheckType

private def unary : UserOp → Option (Term → Term)
  | .not => some __eo_typeof_not
  | ._at_purify => some __eo_typeof__at_purify
  | .__eoo_neg_2 | .abs => some __eo_typeof_abs
  | .str_len => some __eo_typeof_str_len
  | .str_to_code | .str_to_int => some __eo_typeof_str_to_code
  | .str_from_code | .str_from_int => some __eo_typeof_str_from_code
  | .str_to_re => some __eo_typeof_str_to_re
  | _ => none

private def binary : UserOp → Option (Term → Term → Term)
  | .and | .or | .imp | .xor => some __eo_typeof_or
  | .eq => some __eo_typeof_eq
  | .plus | .neg | .mult => some __eo_typeof_plus
  | .lt | .leq | .gt | .geq => some __eo_typeof_lt
  | .str_concat => some __eo_typeof_str_concat
  | .str_contains | .str_prefixof | .str_suffixof => some __eo_typeof_str_contains
  | .str_at => some __eo_typeof_str_at
  | .str_in_re => some __eo_typeof_str_in_re
  | _ => none

private def ternary : UserOp → Option (Term → Term → Term → Term)
  | .ite => some __eo_typeof_ite
  | .str_substr => some __eo_typeof_str_substr
  | .str_replace | .str_replace_all => some __eo_typeof_str_replace
  | .str_indexof | ._at_strings_occur_index => some __eo_typeof_str_indexof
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

abbrev Cache := Node.TermMemo __eo_typeof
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
  | t => ⟨__eo_typeof t, rfl⟩

private partial def typeOf (t : Term) : StateM Cache (TypeOf t) := do
  let .Apply .. := t | return leafType t
  let key := Node.termAddr t
  if let some ty := Node.TermMemo.find? (← get) key t then return ty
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
    | _ => pure ⟨__eo_typeof t, rfl⟩
  modify (·.insert key ⟨t, ty⟩)
  return ty

private def isBoolType : Term → Term
  | .Stuck => .Stuck
  | .Bool => .Boolean true
  | _ => .Boolean false

private theorem isBoolType_eq (t : Term) : isBoolType t = __eo_eq t .Bool := by
  cases t <;> rfl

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
