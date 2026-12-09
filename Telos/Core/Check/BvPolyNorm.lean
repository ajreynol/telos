import Telos.Core.Check.CheckType
import Telos.Core.Native.Arithmetic

/-!
# `bv_poly_norm` on shared terms

Logos's `__eo_prog_bv_poly_norm` normalizes both sides of the equality to
polynomials by recursion on terms as trees, and types the left side by
`__eo_typeof`, also a tree recursion. A rewrite of a bit-vector sum whose
summands share subterms then takes time exponential in its depth. Its polynomial
operations, too, evaluate both branches of each `eo::ite`, so adding two
polynomials takes time exponential in their lengths. `prog` computes the same
term (its result type says so), normalizing each shared subterm once (by address,
as `Node.TermMemo`), with the polynomial operations of `NativeArithmetic`, which
evaluate one branch, and typing with the checker's type cache.
-/

open Eo

namespace Telos.BvPolyNorm

private abbrev PolyOf (t : Term) := { p : Term // p = __get_bv_poly_norm_rec t }
private instance (t : Term) : Inhabited (PolyOf t) := ⟨⟨_, rfl⟩⟩

private abbrev SumsOf (t : Term) := { p : Term // p = __get_bv_poly_norm_summands t }
private instance (t : Term) : Inhabited (SumsOf t) := ⟨⟨_, rfl⟩⟩

private structure Memo where
  polys : Node.TermMemo __get_bv_poly_norm_rec := {}
  sums : Node.TermMemo __get_bv_poly_norm_summands := {}

/-- A term that `__get_bv_poly_norm_summands` takes as the last summand. -/
private def isSummand : Term → Bool
  | .Stuck => false
  | .Apply (.Apply (.UOp .bvadd) _) _ => false
  | _ => true

private theorem summands_summand {t : Term} (h : isSummand t = true) :
    __get_bv_poly_norm_summands t =
      __eo_mk_apply (__eo_mk_apply .__eo_List_cons (__get_bv_poly_norm_rec t)) .__eo_List_nil := by
  rw [__get_bv_poly_norm_summands.eq_def]
  split <;> simp_all [isSummand]

mutual

private partial def norm (t : Term) : StateM Memo (PolyOf t) := do
  unless t matches .Apply .. do return ⟨_, rfl⟩
  let key := Node.termAddr t
  if let some p := Node.TermMemo.find? (← get).polys key t then return p
  let p : PolyOf t ← match h : t with
    | .Apply (.UOp .bvneg) b1 => do
      let ⟨p1, h1⟩ ← norm b1
      pure ⟨NativeArithmetic.__poly_neg p1, by
        rw [NativeArithmetic.polyNeg_eq, h, h1, __get_bv_poly_norm_rec]⟩
    | .Apply (.Apply (.UOp .bvadd) b1) b2 => do
      let ⟨p1, h1⟩ ← norm b1
      let ⟨p2, h2⟩ ← sums b2
      pure ⟨NativeArithmetic.__poly_sum (__eo_mk_apply (__eo_mk_apply .__eo_List_cons p1) p2), by
        rw [NativeArithmetic.polySum_eq, h, h1, h2, __get_bv_poly_norm_rec]⟩
    | .Apply (.Apply (.UOp .bvsub) b1) b2 => do
      let ⟨p1, h1⟩ ← norm b1
      let ⟨p2, h2⟩ ← norm b2
      pure ⟨NativeArithmetic.__poly_add p1 (NativeArithmetic.__poly_neg p2), by
        rw [NativeArithmetic.polyAdd_eq, NativeArithmetic.polyNeg_eq, h, h1, h2,
          __get_bv_poly_norm_rec]⟩
    | .Apply (.Apply (.UOp .bvmul) b1) b2 => do
      let ⟨p1, h1⟩ ← norm b1
      let ⟨p2, h2⟩ ← norm b2
      pure ⟨NativeArithmetic.__poly_mul p1 p2, by
        rw [NativeArithmetic.polyMul_eq, h, h1, h2, __get_bv_poly_norm_rec]⟩
    | _ => pure ⟨_, rfl⟩
  modify fun m => { m with polys := m.polys.insert key ⟨t, p⟩ }
  return p

private partial def sums (t : Term) : StateM Memo (SumsOf t) := do
  match h : t with
  | .Apply (.Apply (.UOp .bvadd) b1) b2 =>
    let key := Node.termAddr t
    if let some p := Node.TermMemo.find? (← get).sums key t then return p
    let ⟨p1, h1⟩ ← norm b1
    let ⟨p2, h2⟩ ← sums b2
    let p : SumsOf t := ⟨__eo_mk_apply (__eo_mk_apply .__eo_List_cons p1) p2, by
      rw [h, h1, h2, __get_bv_poly_norm_summands]⟩
    modify fun m => { m with sums := m.sums.insert key ⟨t, p⟩ }
    return p
  | _ =>
    if hs : isSummand t then
      let ⟨p, hp⟩ ← norm t
      return ⟨__eo_mk_apply (__eo_mk_apply .__eo_List_cons p) .__eo_List_nil, by
        rw [hp, summands_summand hs]⟩
    else return ⟨_, rfl⟩

end

/-- `__eo_eq`, comparing shared subterms once (`Node.decTermEq`). -/
private def eqShared (a b : Term) : { r : Term // r = __eo_eq a b } :=
  if ha : a = .Stuck then ⟨.Stuck, by rw [ha]; rfl⟩
  else if hb : b = .Stuck then ⟨.Stuck, by rw [hb]; cases a <;> rfl⟩
  else
    letI := Node.decTermEq b a
    ⟨.Boolean (decide (b = a)), by
      rw [__eo_eq.eq_def]
      split <;> simp_all [native_teq]⟩

/-- `__eo_prog_bv_poly_norm t`, normalizing shared subterms once. -/
def prog (t : Term) : StateM CheckType.Cache { r : Term // r = __eo_prog_bv_poly_norm t } := do
  match h : t with
  | .Apply (.Apply (.UOp .eq) a) b =>
    let ⟨A, hA⟩ ← CheckType.typeOfCached a
    let v0 := __bv_bitwidth A
    let v1 := __eo_ite (__eo_is_z v0) (__eo_ite (__eo_is_neg v0) (.Numeral 0)
      (__eo_pow (.Numeral 2) v0)) (__eo_mk_apply (.UOp .int_pow2) v0)
    let (⟨pa, ha⟩, memo) := (norm a).run {}
    let ⟨pb, hb⟩ := (norm b).run' memo
    let ⟨e, he⟩ := eqShared (__poly_mod_coeffs pa v1) (__poly_mod_coeffs pb v1)
    return ⟨__eo_requires e (.Boolean true) t, by subst hA; rw [he, h, ha, hb]; rfl⟩
  | _ => return ⟨__eo_prog_bv_poly_norm t, rfl⟩

end Telos.BvPolyNorm
