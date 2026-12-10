import TelosProofs.Core.Equiv

/-! The values of bit-vector concatenations and extracts, as operations of Lean's
`BitVec`, and the CPC chain of a concatenation. -/

open Eo Smtm SmtEval

namespace Telos.BvEval

theorem smt_bin (w p : Int) :
    (Node.const (.bitVector w p)).toSmt = .Binary w p := by
  unfold Node.toSmt Node.toEo Const.toEo
  rw [__eo_to_smt.eq_def]

theorem evalBin (M : SmtModel) (w p : Int) :
    __smtx_model_eval M (.Binary w p) = .Binary w p := by rw [__smtx_model_eval.eq_def]

theorem evalBvConcat (x : BitVec w) (y : BitVec v) :
    __smtx_model_eval_concat (.Binary w x.toNat) (.Binary v y.toNat) =
      .Binary (w + v) (x ++ y).toNat := by
  have h : ((x ++ y).toNat : Int) < 2 ^ (w + v) := by exact_mod_cast (x ++ y).isLt
  have hm := Int.emod_eq_of_lt (by positivity : (0 : Int) ≤ (x ++ y).toNat) h
  simp only [__smtx_model_eval_concat, native_zplus, native_mod_total, native_binary_concat,
    native_zmult, native_int_pow2, native_zexp_total,
    show ¬ (v : Int) < 0 by omega, ↓reduceIte, Int.toNat_natCast, ← Int.natCast_add]
  congr 1
  rw [← hm, BitVec.toNat_append_eq_mul_add]
  push_cast
  simp [show ¬ ((w : Int) + v) < 0 by omega]

theorem evalBvExtract (x : BitVec v) (hi lo : Int) (w : Nat)
    (hlo : 0 ≤ lo) (hwidth : hi + 1 - lo = w) :
    __smtx_model_eval_extract (.Numeral hi) (.Numeral lo) (.Binary v x.toNat) =
      .Binary w (x.extractLsb' lo.toNat w).toNat := by
  simp [__smtx_model_eval_extract, native_mod_total, native_binary_extract, native_div_total,
    native_zplus, native_zneg, show hi + 1 + -lo = (w : Int) by omega, native_int_pow2, native_zexp_total,
    show ¬ (w : Int) < 0 by omega, show ¬ lo < 0 by omega,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem toInt_ofInt_mod (w : Nat) (x : Int) :
    ((BitVec.ofInt w x).toNat : Int) = x % (2 : Int) ^ w := by
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg x (by positivity))]
  simp

theorem ofInt_toNat (x : BitVec w) : BitVec.ofInt w x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  have h : (x.toNat : Int) < 2 ^ w := by exact_mod_cast x.isLt
  exact_mod_cast (toInt_ofInt_mod w x.toNat).trans (Int.emod_eq_of_lt (Int.natCast_nonneg _) h)

theorem evalBvXor (x y : BitVec w) :
    __smtx_model_eval_bvxor (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x ^^^ y).toNat := by
  by_cases hw : w = 0
  · subst w
    simp [BitVec.of_length_zero (x := x), BitVec.of_length_zero (x := y),
      __smtx_model_eval_bvxor, native_binary_xor, native_ite, native_zeq,
      native_mod_total, native_int_pow2, native_zexp_total]
  · have h : ¬ (w : Int) = 0 := by omega
    simp only [__smtx_model_eval_bvxor, native_mod_total, native_binary_xor, native_ite, native_zeq, h,
      decide_false, Bool.false_eq_true, ↓reduceIte, impl_native_pixor, Int.toNat_natCast, ofInt_toNat,
      native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]
    rw [BitVec.toInt_emod_two_pow]

theorem evalBvNot (x : BitVec w) :
    __smtx_model_eval_bvnot (.Binary w x.toNat) = .Binary w (~~~x).toNat := by
  have hx : (x.toNat : Int) < 2 ^ w := by exact_mod_cast x.isLt
  simp only [__smtx_model_eval_bvnot, native_mod_total, native_binary_not, native_zplus,
    native_zneg, native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega, ↓reduceIte,
    Int.toNat_natCast, BitVec.toNat_not]
  rw [Int.ofNat_sub (show x.toNat ≤ 2 ^ w - 1 by omega),
    Int.ofNat_sub (Nat.one_le_pow w 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1
  change (2 : Int) ^ w + -(x.toNat + 1 : Int) = (2 : Int) ^ w - 1 - x.toNat
  omega

theorem toEo_chain (cs : Array Node) (hs : 2 ≤ cs.size) {k : Kind} {op : UserOp}
    (h : k.eoShape = .rightAssocNil op .typed) :
    (Node.app (.kind k) cs).toEo =
      eoRightAssocNil op (typedNil op cs[0].toEo) (cs.toList.map Node.toEo) := by
  rw [Node.toEo_app]
  have hh : (cs.toList.map Node.toEo).headD Term.Stuck = cs[0].toEo := by
    rcases cs with ⟨l⟩
    cases l with
    | nil => simp at hs
    | cons => rfl
  simp only [Op.eoShape, h, AppShape.toEo, List.length_map, Array.length_toList, hs, ↓reduceIte,
    Nil.eval, hh]

end Telos.BvEval
