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

theorem evalBvAdd (x y : BitVec w) :
    __smtx_model_eval_bvadd (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x + y).toNat := by
  simp [__smtx_model_eval_bvadd, native_zplus, native_mod_total, native_int_pow2,
    native_zexp_total, BitVec.toNat_add, show ¬ (w : Int) < 0 by omega]

theorem evalBvAnd (x y : BitVec w) :
    __smtx_model_eval_bvand (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x &&& y).toNat := by
  by_cases hw : w = 0
  · subst w
    simp [BitVec.of_length_zero (x := x), BitVec.of_length_zero (x := y),
      __smtx_model_eval_bvand, native_binary_and, native_ite, native_zeq,
      native_mod_total, native_int_pow2, native_zexp_total]
  · have h : ¬ (w : Int) = 0 := by omega
    simp only [__smtx_model_eval_bvand, native_mod_total, native_binary_and, native_ite, native_zeq, h,
      decide_false, Bool.false_eq_true, ↓reduceIte, native_piand, Int.toNat_natCast, ofInt_toNat,
      native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]
    rw [BitVec.toInt_emod_two_pow]

theorem evalBvOr (x y : BitVec w) :
    __smtx_model_eval_bvor (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x ||| y).toNat := by
  by_cases hw : w = 0
  · subst w
    simp [BitVec.of_length_zero (x := x), BitVec.of_length_zero (x := y),
      __smtx_model_eval_bvor, native_binary_or, native_ite, native_zeq,
      native_mod_total, native_int_pow2, native_zexp_total]
  · have h : ¬ (w : Int) = 0 := by omega
    simp only [__smtx_model_eval_bvor, native_mod_total, native_binary_or, native_ite, native_zeq, h,
      decide_false, Bool.false_eq_true, ↓reduceIte, impl_native_pior, Int.toNat_natCast, ofInt_toNat,
      native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]
    rw [BitVec.toInt_emod_two_pow]

theorem evalBvNeg (x : BitVec w) :
    __smtx_model_eval_bvneg (.Binary w x.toNat) = .Binary w (-x).toNat := by
  simp only [__smtx_model_eval_bvneg, native_mod_total, native_zneg, native_int_pow2,
    native_zexp_total, show ¬ (w : Int) < 0 by omega, ↓reduceIte, Int.toNat_natCast,
    BitVec.toNat_neg, Int.natCast_emod, Int.ofNat_sub (Nat.le_of_lt x.isLt), Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [sub_eq_add_neg, Int.add_emod]
  simp

theorem extract_one (x : BitVec w) (i : Nat) :
    x.extractLsb' i 1 = BitVec.ofBool (x.getLsbD i) := by
  apply BitVec.eq_of_getElem_eq
  intro bit hb
  have : bit = 0 := by omega
  subst bit
  simp [BitVec.getElem_extractLsb', BitVec.getElem_ofBool]

theorem native_pow2 (w : Nat) : native_int_pow2 (w : Int) = (2 : Int) ^ w := by
  simp [native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]

theorem modWord {w n : Nat} (h : n < 2 ^ w) : ((n : Int) % (2 : Int) ^ w) = n :=
  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h)

theorem evalBvShl (x y : BitVec w) :
    __smtx_model_eval_bvshl (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x <<< y.toNat).toNat := by
  simp only [__smtx_model_eval_bvshl, native_mod_total, native_zmult, native_pow2,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  norm_cast

theorem evalBvLshr (x y : BitVec w) :
    __smtx_model_eval_bvlshr (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x >>> y.toNat).toNat := by
  simp only [__smtx_model_eval_bvlshr, native_mod_total, native_div_total, native_pow2,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Int) ^ y.toNat = (↑(2 ^ y.toNat : Nat) : Int) from (Int.natCast_pow 2 y.toNat).symm,
    ← Int.natCast_ediv, modWord (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)]

theorem evalBvAshr (x y : BitVec w) :
    __smtx_model_eval_bvashr (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x.sshiftRight y.toNat).toNat := by
  by_cases hw : w = 0
  · subst w
    rw [BitVec.eq_nil x, BitVec.eq_nil y]
    rfl
  · simp only [__smtx_model_eval_bvashr, __smtx_bv_sizeof_value, __smtx_model_eval__, native_zplus,
      native_zneg]
    have hExtract := evalBvExtract x ((w : Int) + -1) ((w : Int) + -1) 1
      (by omega) (by omega)
    rw [hExtract, extract_one,
      show ((w : Int) + -1).toNat = w - 1 by omega, ← BitVec.msb_eq_getLsbD_last]
    cases h : x.msb
    · rw [BitVec.sshiftRight_eq_of_msb_false h]
      simpa [__smtx_model_eval_eq, native_veq, __smtx_model_eval_ite] using evalBvLshr x y
    · rw [BitVec.sshiftRight_eq_of_msb_true h]
      have hd : __smtx_model_eval_eq (.Binary (↑(1 : Nat)) (BitVec.ofBool true).toNat) (.Binary 1 0) =
          .Boolean false := rfl
      rw [hd]
      change __smtx_model_eval_bvnot
        (__smtx_model_eval_bvlshr (__smtx_model_eval_bvnot (.Binary w x.toNat)) (.Binary w y.toNat)) = _
      rw [evalBvNot, evalBvLshr, evalBvNot]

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
