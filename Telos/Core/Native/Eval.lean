import Telos.Core.Native.ArithmeticGen
import Telos.Core.Node.TermMemo

/-! Evaluate common CPC operations with one cache for their shared arguments. -/

open Eo

namespace Telos.NativeEval

private def add := NativeArithmetic.__eo_add
private def neg := NativeArithmetic.__eo_neg
private def isNeg := NativeArithmetic.__eo_is_neg

private def nonpositive (t : Term) : Term :=
  NativeArithmetic.__eo_or (isNeg t)
    (NativeArithmetic.__eo_eq (NativeArithmetic.__eo_to_q t)
      (.Rational (NativeArithmetic.native_mk_rational 0 1)))

private def unary : UserOp → Option (Term → Term)
  | .__eoo_neg_2 => some neg
  | .not => some NativeArithmetic.__eo_not
  | .to_real => some NativeArithmetic.__eo_to_q
  | .str_len => some NativeArithmetic.__eo_len
  | _ => none

private def binary : UserOp → Option (Term → Term → Term)
  | .plus => some add
  | .neg => some fun a b => add a (neg b)
  | .mult => some NativeArithmetic.__eo_mul
  | .lt => some fun a b => isNeg (add a (neg b))
  | .gt => some fun a b => isNeg (add b (neg a))
  | .leq => some fun a b => nonpositive (add a (neg b))
  | .geq => some fun a b => nonpositive (add b (neg a))
  | .and => some NativeArithmetic.__eo_and
  | .or => some NativeArithmetic.__eo_or
  | .str_concat => some NativeArithmetic.__eo_concat
  | _ => none

private theorem unary_eq {op : UserOp} {f : Term → Term} (h : unary op = some f) (a : Term) :
    __run_evaluate (.Apply (.UOp op) a) = f (__run_evaluate a) := by
  cases op <;> simp_all only [unary, reduceCtorEq, Option.some.injEq] <;>
    subst f <;> rw [__run_evaluate] <;> rfl

private theorem binary_eq {op : UserOp} {f : Term → Term → Term}
    (h : binary op = some f) (a b : Term) :
    __run_evaluate (.Apply (.Apply (.UOp op) a) b) = f (__run_evaluate a) (__run_evaluate b) := by
  cases op <;> simp_all only [binary, reduceCtorEq, Option.some.injEq] <;>
    subst f <;> rw [__run_evaluate] <;> rfl

private abbrev Value (t : Term) := { v : Term // v = __run_evaluate t }
private abbrev Cache := Node.TermMemo __run_evaluate
private instance (t : Term) : Inhabited (Value t) := ⟨⟨__run_evaluate t, rfl⟩⟩

private def isApp : Term → Bool
  | .Apply .. => true
  | _ => false

private theorem leaf_eq (t : Term) (h : ¬ isApp t) : t = __run_evaluate t := by
  cases t <;> first | rfl | simp [isApp] at h

private partial def eval (t : Term) : StateM Cache (Value t) := do
  if h : ¬ isApp t then return ⟨t, leaf_eq t h⟩
  let key := Node.termAddr t
  if let some v := Node.TermMemo.find? (← get) key t then return v
  let v : Value t ← match ht : t with
    | .Apply (.UOp op) a => do
      match hf : unary op with
      | none => pure ⟨__run_evaluate t, rfl⟩
      | some f => do
        let ⟨x, hx⟩ ← eval a
        pure ⟨f x, by rw [ht, unary_eq hf, hx]⟩
    | .Apply (.Apply (.UOp op) a) b => do
      match hf : binary op with
      | none => pure ⟨__run_evaluate t, rfl⟩
      | some f => do
        let ⟨x, hx⟩ ← eval a
        let ⟨y, hy⟩ ← eval b
        pure ⟨f x y, by rw [ht, binary_eq hf, hx, hy]⟩
    | .Apply (.Apply (.Apply (.UOp .str_substr) a) b) c => do
      let ⟨s, hs⟩ ← eval a
      let ⟨i, hi⟩ ← eval b
      let ⟨n, hn⟩ ← eval c
      let last := add (add i n) (.Numeral (-1))
      pure ⟨NativeArithmetic.__eo_extract s i last, by
        rw [ht, __run_evaluate, ← hs, ← hi, ← hn]
        rfl⟩
    | _ => pure ⟨__run_evaluate t, rfl⟩
  modify (·.insert key ⟨t, v⟩)
  return v

/-- Evaluate a CPC term, reusing results of the native cases on the same subterm. -/
def run (t : Term) : Value t := (eval t).run' {}

/-- Evaluate the argument of a CPC `evaluate` step and build its conclusion. -/
def step (t : Term) : { result : Term // result = __eo_prog_evaluate t } :=
  let ⟨v, hv⟩ := run t
  ⟨NativeArithmetic.__eo_mk_apply (.Apply (.UOp .eq) t) v, by
    rw [hv]; cases t <;> rfl⟩

end Telos.NativeEval
