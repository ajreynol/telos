import TelosProofs.Core.LogosFacts

/-! Width-dependent bit-vector terminators shared by templates and ACI normalization. -/

open Eo Smtm SmtEval

namespace Telos.AciProof

theorem pow2_pos (w : Nat) : (0 : Int) < 2 ^ w := by positivity

theorem pow2_eq (w : Nat) : native_int_pow2 (w : Int) = 2 ^ w := by
  simp [native_int_pow2, native_zexp_total]

theorem bv_not0 (w : Nat) : __eo_not (.Binary w 0) = .Binary w (2 ^ w - 1) := by
  have hp := pow2_pos w
  simp only [__eo_not, native_mod_total, native_binary_not, pow2_eq, native_zplus, native_zneg]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1

theorem bv_notMax (w : Nat) : __eo_not (.Binary w (2 ^ w - 1)) = .Binary w 0 := by
  simp only [__eo_not, native_mod_total, native_binary_not, pow2_eq, native_zplus, native_zneg]
  rw [show (2 : Int) ^ w + -(2 ^ w - 1 + 1) = 0 by omega]; simp

theorem bv_zero' {v : Int} (h0 : 0 ≤ v) (hw : v < 4294967296) :
    __eo_to_bin (.Numeral v) (.Numeral 0) = .Binary v 0 := by
  simp [__eo_to_bin, __eo_mk_binary, native_ite, native_and, native_zleq, native_zlt, native_mod_total, h0, hw]

theorem bv_zero {w : Nat} (hw : w < 4294967296) :
    __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = .Binary w 0 :=
  bv_zero' (by omega) (by omega)

theorem bvand_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvand) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w (2 ^ w - 1) := by
  show __eo_not (__eo_to_bin (.Numeral (w : Int)) (.Numeral 0)) = _
  rw [bv_zero hw, bv_not0]

theorem bvadd_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvadd) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w 0 := by
  show __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = _
  rw [bv_zero hw]

theorem bvor_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvor) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w 0 := by
  show __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = _
  rw [bv_zero hw]

theorem bvxor_nil {w : Nat} (hw : w < 4294967296) :
    __eo_nil (.UOp .bvxor) (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Binary w 0 := by
  show __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = _
  rw [bv_zero hw]

end Telos.AciProof
