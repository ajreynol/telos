import Telos.Core.Node.TermTyDefs

/-!
# The typing rule of each SMT operator, on terms

`termTyG_op`: Logos's type of the translation of an application of the CPC
operator `op` is its SMT operator's typing rule on the types of the arguments
(`__smtx_typeof`, unfolded once). `SmtTypeFast` builds on these.
-/

open Eo
open Smtm
open SmtEval

namespace Telos

namespace Node

theorem termTyG_ite (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) x1) x2) x3) = (__smtx_typeof_ite (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) x1) x2) x3) = (SmtTerm.ite (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.ite (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_ite ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_not (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.not) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) SmtType.Bool SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.not) x1) = (SmtTerm.not (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.not (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) SmtType.Bool SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_or (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.or) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) x1) x2) = (SmtTerm.or (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.or (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_and (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.and) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.and) x1) x2) = (SmtTerm.and (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.and (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_imp (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.imp) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.imp) x1) x2) = (SmtTerm.imp (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.imp (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_xor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.xor) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.xor) x1) x2) = (SmtTerm.xor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.xor (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_eq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x1) x2) = (__smtx_typeof_eq (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x1) x2) = (SmtTerm.eq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG__at_purify (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_purify) x1) = (((termTy x1))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_purify) x1) = (SmtTerm._at_purify (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_purify (__eo_to_smt x1)) = ((__smtx_typeof (__eo_to_smt x1))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_plus (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.plus) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.plus) x1) x2) = (SmtTerm.plus (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.plus (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_neg (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.neg) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.neg) x1) x2) = (SmtTerm.neg (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.neg (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_mult (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mult) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mult) x1) x2) = (SmtTerm.mult (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.mult (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_lt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.lt) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.lt) x1) x2) = (SmtTerm.lt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.lt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_leq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.leq) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.leq) x1) x2) = (SmtTerm.leq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.leq (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_gt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.gt) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.gt) x1) x2) = (SmtTerm.gt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.gt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_geq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.geq) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.geq) x1) x2) = (SmtTerm.geq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.geq (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_to_real (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.to_real) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Real SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.to_real) x1) = (SmtTerm.to_real (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.to_real (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Real SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.to_int) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Real) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.to_int) x1) = (SmtTerm.to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.to_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Real) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_is_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.is_int) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Real) SmtType.Bool SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.is_int) x1) = (SmtTerm.is_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.is_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Real) SmtType.Bool SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_abs (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.abs) x1) = (__smtx_typeof_arith_overload_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.abs) x1) = (SmtTerm.abs (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.abs (__eo_to_smt x1)) = (__smtx_typeof_arith_overload_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG___eoo_neg_2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.__eoo_neg_2) x1) = (__smtx_typeof_arith_overload_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.__eoo_neg_2) x1) = (SmtTerm.uneg (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.uneg (__eo_to_smt x1)) = (__smtx_typeof_arith_overload_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_div (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div) x1) x2) = (SmtTerm.div (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.div (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_mod (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod) x1) x2) = (SmtTerm.mod (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.mod (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_divisible (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) x1) x2) = (SmtTerm.divisible (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.divisible (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_int_pow2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.int_pow2) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.int_pow2) x1) = (SmtTerm.int_pow2 (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.int_pow2 (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_int_log2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.int_log2) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.int_log2) x1) = (SmtTerm.int_log2 (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.int_log2 (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_int_ispow2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.int_ispow2) x1) = (native_ite (native_Teq (((__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) ((SmtType.Int)) SmtType.Bool))) SmtType.Bool) (native_ite (native_Teq (((__smtx_typeof_eq (((termTy x1))) (((native_ite (native_Teq (((native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Int SmtType.None))) SmtType.Int) SmtType.Int SmtType.None)))))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.int_ispow2) x1) = (SmtTerm.and (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)) (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1))))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.int_log2 (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.int_log2 (__eo_to_smt x1)))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1)))) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1)))))) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.and (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)) (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1))))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1)))))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5]

theorem termTyG_div_total (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) x1) x2) = (SmtTerm.div_total (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.div_total (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_mod_total (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) x1) x2) = (SmtTerm.mod_total (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.mod_total (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_int_div_by_zero (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_int_div_by_zero) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_int_div_by_zero) x1) = (SmtTerm.div (__eo_to_smt x1) (SmtTerm.Numeral 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.div (__eo_to_smt x1) (SmtTerm.Numeral 0)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_mod_by_zero (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_mod_by_zero) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_mod_by_zero) x1) = (SmtTerm.mod (__eo_to_smt x1) (SmtTerm.Numeral 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.mod (__eo_to_smt x1) (SmtTerm.Numeral 0)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

theorem termTyG_select (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.select) x1) x2) = (__smtx_typeof_select (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.select) x1) x2) = (SmtTerm.select (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.select (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_select ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_store (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) x1) x2) x3) = (__smtx_typeof_store (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) x1) x2) x3) = (SmtTerm.store (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.store (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_store ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_concat (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x1) x2) = (__smtx_typeof_concat (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x1) x2) = (SmtTerm.concat (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.concat (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_concat ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnot (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.bvnot) x1) = (__smtx_typeof_bv_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.bvnot) x1) = (SmtTerm.bvnot (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnot (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvand (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x1) x2) = (SmtTerm.bvand (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvand (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x1) x2) = (SmtTerm.bvor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnand (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvnand) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvnand) x1) x2) = (SmtTerm.bvnand (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnand (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvnor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvnor) x1) x2) = (SmtTerm.bvnor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvxor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x1) x2) = (SmtTerm.bvxor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvxor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvxnor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvxnor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvxnor) x1) x2) = (SmtTerm.bvxnor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvxnor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvcomp (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) (SmtType.BitVec (native_nat_succ native_nat_zero))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) x1) x2) = (SmtTerm.bvcomp (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvcomp (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) (SmtType.BitVec (native_nat_succ native_nat_zero))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvneg (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.bvneg) x1) = (__smtx_typeof_bv_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.bvneg) x1) = (SmtTerm.bvneg (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvneg (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

/-- The zero vector used by the translations of `bvredand` and `bvredor`
has the operand's width. The equality also covers a non-bit-vector operand. -/
private theorem typeof_bvRedZero (T : SmtType) :
    __smtx_typeof (.Binary (__eo_to_smt_bv_size T) 0) = __smtx_typeof_bv_op_1 T := by
  rw [__smtx_typeof.eq_def]
  cases T <;> rfl

private theorem typeof_bvRedNot (x : SmtTerm) :
    __smtx_typeof (.bvnot x) = __smtx_typeof_bv_op_1 (__smtx_typeof x) := by
  rw [__smtx_typeof.eq_def]

private theorem typeof_bvRedComp (x y : SmtTerm) :
    __smtx_typeof (.bvcomp x y) =
      __smtx_typeof_bv_op_2_ret (__smtx_typeof x) (__smtx_typeof y) (.BitVec 1) := by
  rw [__smtx_typeof.eq_def]

theorem termTyG_bvredand (x : Term) :
    termTy (.Apply (.UOp .bvredand) x) = __smtx_typeof_bv_op_1_ret (termTy x) (.BitVec 1) := by
  unfold termTy
  rw [show __eo_to_smt (.Apply (.UOp .bvredand) x) =
    .bvcomp (__eo_to_smt x) (.bvnot (.Binary (__eo_to_smt_bv_size (termTy x)) 0)) from rfl]
  rw [typeof_bvRedComp, typeof_bvRedNot, typeof_bvRedZero, termTy]
  cases __smtx_typeof (__eo_to_smt x) <;> try rfl
  simp [__smtx_typeof_bv_op_1, __smtx_typeof_bv_op_1_ret, __smtx_typeof_bv_op_2_ret,
    native_ite, native_nateq]

theorem termTyG_bvredor (x : Term) :
    termTy (.Apply (.UOp .bvredor) x) = __smtx_typeof_bv_op_1_ret (termTy x) (.BitVec 1) := by
  unfold termTy
  rw [show __eo_to_smt (.Apply (.UOp .bvredor) x) =
    .bvnot (.bvcomp (__eo_to_smt x) (.Binary (__eo_to_smt_bv_size (termTy x)) 0)) from rfl]
  rw [typeof_bvRedNot, typeof_bvRedComp, typeof_bvRedZero, termTy]
  cases __smtx_typeof (__eo_to_smt x) <;> try rfl
  simp [__smtx_typeof_bv_op_1, __smtx_typeof_bv_op_1_ret, __smtx_typeof_bv_op_2_ret,
    native_ite, native_nateq]

theorem termTyG_bvadd (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) x1) x2) = (SmtTerm.bvadd (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvadd (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvmul (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) x1) x2) = (SmtTerm.bvmul (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvmul (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvudiv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) x1) x2) = (SmtTerm.bvudiv (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvudiv (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvurem (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) x1) x2) = (SmtTerm.bvurem (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvurem (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsub (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsub) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsub) x1) x2) = (SmtTerm.bvsub (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsub (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsdiv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdiv) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdiv) x1) x2) = (SmtTerm.bvsdiv (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsdiv (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsrem (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsrem) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsrem) x1) x2) = (SmtTerm.bvsrem (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsrem (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsmod (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmod) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmod) x1) x2) = (SmtTerm.bvsmod (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsmod (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvult (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvult) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvult) x1) x2) = (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvule (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvule) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvule) x1) x2) = (SmtTerm.bvule (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvule (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvugt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvugt) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvugt) x1) x2) = (SmtTerm.bvugt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvugt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvuge (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvuge) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvuge) x1) x2) = (SmtTerm.bvuge (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvuge (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvslt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) x1) x2) = (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsle (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsle) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsle) x1) x2) = (SmtTerm.bvsle (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsle (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsgt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsgt) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsgt) x1) x2) = (SmtTerm.bvsgt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsgt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsge (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsge) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsge) x1) x2) = (SmtTerm.bvsge (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsge (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvshl (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) x1) x2) = (SmtTerm.bvshl (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvshl (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvlshr (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) x1) x2) = (SmtTerm.bvlshr (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvlshr (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvashr (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) x1) x2) = (SmtTerm.bvashr (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvashr (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_bvite (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) x1) x2) x3) = (__smtx_typeof_ite (((__smtx_typeof_eq (((termTy x1))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) x1) x2) x3) = (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Binary 1 1)))) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2]

theorem termTyG_bvuaddo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) x1) x2) = (SmtTerm.bvuaddo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvuaddo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnego (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.bvnego) x1) = (__smtx_typeof_bv_op_1_ret (((termTy x1))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.bvnego) x1) = (SmtTerm.bvnego (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnego (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsaddo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) x1) x2) = (SmtTerm.bvsaddo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsaddo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvumulo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) x1) x2) = (SmtTerm.bvumulo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvumulo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsmulo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) x1) x2) = (SmtTerm.bvsmulo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsmulo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvusubo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) x1) x2) = (SmtTerm.bvusubo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvusubo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvssubo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) x1) x2) = (SmtTerm.bvssubo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvssubo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsdivo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdivo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdivo) x1) x2) = (SmtTerm.bvsdivo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsdivo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_bvultbv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvultbv) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvultbv) x1) x2) = (SmtTerm.ite (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.Binary 1 0) = (native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.ite (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)))) ((__smtx_typeof (SmtTerm.Binary 1 1))) ((__smtx_typeof (SmtTerm.Binary 1 0)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

set_option linter.unusedSimpArgs false in
theorem termTyG_bvsltbv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsltbv) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsltbv) x1) x2) = (SmtTerm.ite (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.Binary 1 0) = (native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.ite (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)))) ((__smtx_typeof (SmtTerm.Binary 1 1))) ((__smtx_typeof (SmtTerm.Binary 1 0)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_from_bools (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_from_bools) x1) x2) = (__smtx_typeof_concat (((termTy x2))) (((__smtx_typeof_ite (((termTy x1))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))))))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_from_bools) x1) x2) = (SmtTerm.concat (__eo_to_smt x2) (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Binary 1 0) = (native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) = (__smtx_typeof_ite ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Binary 1 1))) ((__smtx_typeof (SmtTerm.Binary 1 0)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.concat (__eo_to_smt x2) (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0))) = (__smtx_typeof_concat ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

theorem termTyG_str_len (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_len) x1) = (__smtx_typeof_seq_op_1_ret (((termTy x1))) SmtType.Int) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_len) x1) = (SmtTerm.str_len (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_len (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_concat (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x1) x2) = (__smtx_typeof_seq_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x1) x2) = (SmtTerm.str_concat (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_concat (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_substr (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) x1) x2) x3) = (__smtx_typeof_str_substr (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) x1) x2) x3) = (SmtTerm.str_substr (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_contains (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) x1) x2) = (__smtx_typeof_seq_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) x1) x2) = (SmtTerm.str_contains (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_contains (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) x1) x2) x3) = (__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) x1) x2) x3) = (SmtTerm.str_replace (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_indexof (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) x1) x2) x3) = (__smtx_typeof_str_indexof (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) x1) x2) x3) = (SmtTerm.str_indexof (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_indexof (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_indexof ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_at (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) x1) x2) = (__smtx_typeof_str_at (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) x1) x2) = (SmtTerm.str_at (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_at (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_str_at ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_prefixof (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) x1) x2) = (__smtx_typeof_seq_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) x1) x2) = (SmtTerm.str_prefixof (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_prefixof (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_suffixof (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) x1) x2) = (__smtx_typeof_seq_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) x1) x2) = (SmtTerm.str_suffixof (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_suffixof (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_rev (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_rev) x1) = (__smtx_typeof_seq_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_rev) x1) = (SmtTerm.str_rev (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_rev (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_update (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) x1) x2) x3) = (__smtx_typeof_str_update (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) x1) x2) x3) = (SmtTerm.str_update (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_update (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_update ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_lower (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_lower) x1) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) _v0 SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_lower) x1) = (SmtTerm.str_to_lower (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_lower (__eo_to_smt x1)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) _v0 SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_upper (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_upper) x1) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) _v0 SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_upper) x1) = (SmtTerm.str_to_upper (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_upper (__eo_to_smt x1)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) _v0 SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_code (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_code) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_code) x1) = (SmtTerm.str_to_code (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_code (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_from_code (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_from_code) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_code) x1) = (SmtTerm.str_from_code (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_from_code (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_is_digit (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_is_digit) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.Bool SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_is_digit) x1) = (SmtTerm.str_is_digit (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_is_digit (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.Bool SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_int) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_int) x1) = (SmtTerm.str_to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_from_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_from_int) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_int) x1) = (SmtTerm.str_from_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_from_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_lt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) x1) x2) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) x1) x2) = (SmtTerm.str_lt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_lt (__eo_to_smt x1) (__eo_to_smt x2)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_leq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) x1) x2) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) x1) x2) = (SmtTerm.str_leq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_leq (__eo_to_smt x1) (__eo_to_smt x2)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace_all (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) x1) x2) x3) = (__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) x1) x2) x3) = (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace_re (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) x1) x2) x3) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) x1) x2) x3) = (SmtTerm.str_replace_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace_re_all (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) x1) x2) x3) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) x1) x2) x3) = (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_indexof_re (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) x1) x2) x3) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) x1) x2) x3) = (SmtTerm.str_indexof_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_indexof_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_allchar : termTy (Term.UOp UserOp.re_allchar) = SmtType.RegLan := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.re_allchar) = SmtTerm.re_allchar from rfl]
  have h0 : __smtx_typeof SmtTerm.re_allchar = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_none : termTy (Term.UOp UserOp.re_none) = SmtType.RegLan := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.re_none) = SmtTerm.re_none from rfl]
  have h0 : __smtx_typeof SmtTerm.re_none = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_all : termTy (Term.UOp UserOp.re_all) = SmtType.RegLan := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.re_all) = SmtTerm.re_all from rfl]
  have h0 : __smtx_typeof SmtTerm.re_all = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_re (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_re) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_re) x1) = (SmtTerm.str_to_re (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_re (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_mult (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_mult) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_mult) x1) = (SmtTerm.re_mult (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_mult (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_plus (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_plus) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_plus) x1) = (SmtTerm.re_plus (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_plus (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_opt (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_opt) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_opt) x1) = (SmtTerm.re_opt (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_opt (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_comp (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_comp) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_comp) x1) = (SmtTerm.re_comp (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_comp (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_range (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) x1) x2) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) _v0) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) x1) x2) = (SmtTerm.re_range (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_range (__eo_to_smt x1) (__eo_to_smt x2)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) _v0) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_concat (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) x1) x2) = (SmtTerm.re_concat (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_concat (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_inter (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) x1) x2) = (SmtTerm.re_inter (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_inter (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_union (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) x1) x2) = (SmtTerm.re_union (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_union (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_diff (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) x1) x2) = (SmtTerm.re_diff (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_diff (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_in_re (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) x1) x2) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) x1) x2) = (SmtTerm.str_in_re (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_in_re (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_seq_unit (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.seq_unit) x1) = let _v0 := (SmtType.Seq (((termTy x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.seq_unit) x1) = (SmtTerm.seq_unit (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.seq_unit (__eo_to_smt x1)) = let _v0 := (SmtType.Seq ((__smtx_typeof (__eo_to_smt x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_seq_nth (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.seq_nth) x1) x2) = (__smtx_typeof_seq_nth (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.seq_nth) x1) x2) = (SmtTerm.seq_nth (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.seq_nth (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_nth ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG__at_strings_deq_diff (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_deq_diff) x1) x2) = (__smtx_typeof_seq_diff (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_deq_diff) x1) x2) = (SmtTerm.seq_diff (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.seq_diff (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_diff ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_stoi_result (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_stoi_result) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_eq (((termTy x2))) ((SmtType.Int))))) ((SmtType.Int)) (((native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) (((termTy x2)))))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_stoi_result) x1) x2) = (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_stoi_non_digit (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_strings_stoi_non_digit) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((native_ite (native_Teq ((SmtType.RegLan)) SmtType.RegLan) (native_ite (native_Teq (((native_ite (native_Teq ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((native_ite (native_string_valid (native_string_lit "0")) (SmtType.Seq SmtType.Char) SmtType.None))) _v0) (native_ite (native_Teq (((native_ite (native_string_valid (native_string_lit "9")) (SmtType.Seq SmtType.Char) SmtType.None))) _v0) SmtType.RegLan SmtType.None) SmtType.None))) SmtType.RegLan) SmtType.RegLan SmtType.None))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None))) SmtType.RegLan) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_strings_stoi_non_digit) x1) = (SmtTerm.str_indexof_re (__eo_to_smt x1) (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) (SmtTerm.Numeral 0)) from rfl]
  have h0 : __smtx_typeof SmtTerm.re_allchar = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.String (native_string_lit "0")) = (native_ite (native_string_valid (native_string_lit "0")) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.String (native_string_lit "9")) = (native_ite (native_string_valid (native_string_lit "9")) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (SmtTerm.String (native_string_lit "0")))) _v0) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.String (native_string_lit "9")))) _v0) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9")))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) = (native_ite (native_Teq ((__smtx_typeof SmtTerm.re_allchar)) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9")))))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h6 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h7 : __smtx_typeof (SmtTerm.str_indexof_re (__eo_to_smt x1) (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) (SmtTerm.Numeral 0)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_itos_result (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_itos_result) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_eq (((termTy x2))) ((SmtType.Int))))) ((SmtType.Int)) (((native_ite (native_Teq (((__smtx_typeof_str_substr (((native_ite (native_Teq (((termTy x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None))) ((SmtType.Int)) (((termTy x2)))))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_itos_result) x1) x2) = (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_from_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)) = (__smtx_typeof_str_substr ((__smtx_typeof (SmtTerm.str_from_int (__eo_to_smt x1)))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_num_occur (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((__smtx_typeof_seq_op_1_ret (((__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int)))))))) SmtType.Int))) (((__smtx_typeof_seq_op_1_ret (((__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int)))))))) SmtType.Int)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur) x1) x2) = (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Numeral 1) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 1)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))))) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h6 : __smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) := by rw [__smtx_typeof.eq_def]
  have h7 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h8 : __smtx_typeof (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))))) ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_num_occur_re (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur_re) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((__smtx_typeof_seq_op_1_ret ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int))))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None))) SmtType.Int))) (((__smtx_typeof_seq_op_1_ret ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int))))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None))) SmtType.Int)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur_re) x1) x2) = (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Numeral 1) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 1)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h6 : __smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h7 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h8 : __smtx_typeof (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))))) ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem termTyG__at_strings_occur_index (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) x1) x2) x3) = (__smtx_typeof_str_indexof (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) x1) x2) x3) = (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_indexof ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG__at_strings_occur_index_re (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) x1) x2) x3) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) x1) x2) x3) = (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_replace_all_result (x1 x2 x3 x4 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_all_result) x1) x2) x3) x4) = (__smtx_typeof_seq_op_3 (((__smtx_typeof_str_substr (((termTy x1))) (((__smtx_typeof_str_indexof (((termTy x1))) (((termTy x2))) (((termTy x4)))))) (((__smtx_typeof_seq_op_1_ret (((termTy x1))) SmtType.Int)))))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_all_result) x1) x2) x3) x4) = (SmtTerm.str_replace_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) = (__smtx_typeof_str_indexof ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x4)))) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.str_len (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)))) ((__smtx_typeof (SmtTerm.str_len (__eo_to_smt x1))))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_replace_re_all_result (x1 x2 x3 x4 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_re_all_result) x1) x2) x3) x4) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) (((native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x4))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None))) (((__smtx_typeof_seq_op_1_ret (((termTy x1))) SmtType.Int)))))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_re_all_result) x1) x2) x3) x4) = (SmtTerm.str_replace_re_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x4))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.str_len (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)))) ((__smtx_typeof (SmtTerm.str_len (__eo_to_smt x1))))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_re_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

theorem termTyG_tuple_unit : termTy (Term.UOp UserOp.tuple_unit) = let _v0 := (SmtType.Datatype (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)); (__smtx_typeof_guard_wf _v0 (__smtx_typeof_dt_cons_rec _v0 (__smtx_dt_resolve (__smtx_dd_lookup (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) native_nat_zero)) := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.tuple_unit) = (SmtTerm.DtCons (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil) native_nat_zero) from rfl]
  have h0 : __smtx_typeof (SmtTerm.DtCons (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil) native_nat_zero) = let _v0 := (SmtType.Datatype (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)); (__smtx_typeof_guard_wf _v0 (__smtx_typeof_dt_cons_rec _v0 (__smtx_dt_resolve (__smtx_dd_lookup (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) native_nat_zero)) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_singleton (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.set_singleton) x1) = let _v0 := (SmtType.Set (((termTy x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.set_singleton) x1) = (SmtTerm.set_singleton (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_singleton (__eo_to_smt x1)) = let _v0 := (SmtType.Set ((__smtx_typeof (__eo_to_smt x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_union (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_union) x1) x2) = (__smtx_typeof_sets_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_union) x1) x2) = (SmtTerm.set_union (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_union (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_inter (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_inter) x1) x2) = (__smtx_typeof_sets_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_inter) x1) x2) = (SmtTerm.set_inter (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_inter (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_minus (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_minus) x1) x2) = (__smtx_typeof_sets_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_minus) x1) x2) = (SmtTerm.set_minus (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_minus (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_member (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_member) x1) x2) = (__smtx_typeof_set_member (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_member) x1) x2) = (SmtTerm.set_member (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_member (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_set_member ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_subset (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_subset) x1) x2) = (__smtx_typeof_sets_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_subset) x1) x2) = (SmtTerm.set_subset (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_subset (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_set_insert (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_insert) x1) x2) = (__smtx_typeof_sets_op_2 ((let _v0 := (SmtType.Set (((termTy x1)))); (__smtx_typeof_guard_wf _v0 _v0))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_insert) x1) x2) = (SmtTerm.set_union (SmtTerm.set_singleton (__eo_to_smt x1)) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_singleton (__eo_to_smt x1)) = let _v0 := (SmtType.Set ((__smtx_typeof (__eo_to_smt x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.set_union (SmtTerm.set_singleton (__eo_to_smt x1)) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (SmtTerm.set_singleton (__eo_to_smt x1)))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

theorem termTyG_qdiv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Real) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) x1) x2) = (SmtTerm.qdiv (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.qdiv (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Real) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_qdiv_total (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Real) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) x1) x2) = (SmtTerm.qdiv_total (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.qdiv_total (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Real) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_div_by_zero (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_div_by_zero) x1) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) ((SmtType.Real)) SmtType.Real) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_div_by_zero) x1) = (SmtTerm.qdiv (__eo_to_smt x1) (SmtTerm.Rational (native_mk_rational 0 1))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Rational (native_mk_rational 0 1)) = SmtType.Real := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.qdiv (__eo_to_smt x1) (SmtTerm.Rational (native_mk_rational 0 1))) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Rational (native_mk_rational 0 1)))) SmtType.Real) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

theorem termTyG_ubv_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.ubv_to_int) x1) = (__smtx_typeof_bv_op_1_ret (((termTy x1))) SmtType.Int) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.ubv_to_int) x1) = (SmtTerm.ubv_to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.ubv_to_int (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_sbv_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.sbv_to_int) x1) = (__smtx_typeof_bv_op_1_ret (((termTy x1))) SmtType.Int) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.sbv_to_int) x1) = (SmtTerm.sbv_to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.sbv_to_int (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

end Node

end Telos
