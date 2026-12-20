import TelosProofs.Core.Theory.Bv.BvAddSolve
import Telos.Core.Theory.Bv.BvScaleSolve

/-! Soundness of negation and constant multiplication inversion modulo `2^w`. -/

namespace Telos.BvScaleSolve

open Eo Smtm SmtEval Node Template BvAddSolve

private theorem evalBinary (M : SmtModel) (w : Nat) (c : Int) :
    __smtx_model_eval M (Node.const (.bitVector w c)).toSmt = .Binary w c := by
  simp only [Node.toSmt, Node.toEo, Const.toEo, __eo_to_smt]
  rw [__smtx_model_eval.eq_def]

private theorem evalMulTerm (M : SmtModel) (x y : SmtTerm) (w : Nat) (a b : Int)
    (hx : __smtx_model_eval M x = .Binary w a) (hy : __smtx_model_eval M y = .Binary w b) :
    __smtx_model_eval M (.bvmul x y) = .Binary w ((a * b) % (2 : Int) ^ w) := by
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hx, hy]
  simp [__smtx_model_eval_bvmul, native_mod_total, native_zmult, native_int_pow2, native_zexp_total,
    show ¬ (w : Int) < 0 by omega]

private theorem evalMul (M : SmtModel) (w : Nat) (x y : Node) (a b : Int) (hp : 1 < (2 : Int) ^ w)
    (ht : x.smtType = .BitVec w) (hx : __smtx_model_eval M x.toSmt = .Binary w a)
    (hy : __smtx_model_eval M y.toSmt = .Binary w b) :
    __smtx_model_eval M (mkNode .BITVECTOR_MULT #[x, y]).toSmt =
      .Binary w ((a * b) % (2 : Int) ^ w) := by
  have hty : __smtx_typeof (__eo_to_smt x.toEo) = .BitVec w := ht
  have he : (mkNode .BITVECTOR_MULT #[x, y]).toEo =
      eoApp2 .bvmul x.toEo (eoApp2 .bvmul y.toEo (.Binary w (1 % (2 : Int) ^ w))) := by
    rw [mkNode, Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, typedNilOfType,
      eoRightAssocNil, hty]
  unfold Node.toSmt
  rw [he, Int.emod_eq_of_lt (by decide) hp]
  change __smtx_model_eval M (.bvmul x.toSmt (.bvmul y.toSmt (.Binary w 1))) = _
  have h1 : __smtx_model_eval M (.Binary w 1) = .Binary w 1 := by rw [__smtx_model_eval.eq_def]
  rw [evalMulTerm M _ _ w _ _ hx (evalMulTerm M _ _ w _ _ hy h1), Int.mul_one]
  congr 1
  rw [Int.mul_emod a (b % (2 : Int) ^ w), Int.emod_emod, ← Int.mul_emod]

private theorem eqSideType {x y : Node} (h : (eqNode x y).smtType = .Bool) :
    x.smtType = y.smtType := by
  have he : (eqNode x y).smtType = __smtx_typeof_eq x.smtType y.smtType := by
    rw [eqNode, mkNode, Node.smtType, Node.toSmt, Node.toEo_app]
    exact kindTy_sound (k := .EQUAL) (l := [x, y]) rfl
  exact ((typeof_eq_eq_bool_iff _ _).mp (he.symm.trans h)).2

private theorem mulLeftType {k x : Node} {w : Nat} (ht : x.smtType = .BitVec w)
    (h : (mkNode .BITVECTOR_MULT #[k, x]).smtType = .BitVec w) :
    k.smtType = .BitVec w := by
  have he := kindTy_sound (k := .BITVECTOR_MULT) (l := [k, x]) rfl
  rw [mkNode, Node.smtType, Node.toSmt, Node.toEo_app] at h
  have hmul := he.symm.trans h
  change __smtx_typeof_bv_op_2 k.smtType (__smtx_typeof_bv_op_2 x.smtType (bvNilTy k.smtType)) =
    .BitVec w at hmul
  rw [ht] at hmul
  cases hk : k.smtType <;> simp_all [bvNilTy, __smtx_typeof_bv_op_2, native_ite]
  rename_i u
  by_cases heq : w = u
  · exact heq.symm
  · simp [native_nateq, heq] at hmul

private theorem evalScale (M : SmtModel) (s : Scale) (w : Nat) (x : Node) (a : Int)
    (hp : 1 < (2 : Int) ^ w) (ht : x.smtType = .BitVec w)
    (hs : (s.lhsTerm w x).smtType = .BitVec w)
    (hx : __smtx_model_eval M x.toSmt = .Binary w a) :
    __smtx_model_eval M (s.lhsTerm w x).toSmt = .Binary w ((s.factor * a) % (2 : Int) ^ w) := by
  cases s with
  | neg =>
    unfold Scale.lhsTerm Scale.factor Node.toSmt
    rw [mkNode, toEo_spine1 (op := .bvneg) rfl]
    change __smtx_model_eval M (.bvneg x.toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [hx]
    simp [__smtx_model_eval_bvneg, native_mod_total, native_zneg, native_int_pow2, native_zexp_total,
      show ¬ (w : Int) < 0 by omega]
  | mul c d first =>
    let k : Node := .const (.bitVector w c)
    cases first
    · change __smtx_model_eval M (mkNode .BITVECTOR_MULT #[x, k]).toSmt = _
      rw [evalMul M w x k a c hp ht hx (evalBinary M w c), Int.mul_comm a c]
      rfl
    · exact evalMul M w k x c a hp (mulLeftType ht hs) (evalBinary M w c) hx

private theorem isolate {a b c d p : Int} (ha : a = a % p) (hb : b = b % p)
    (hinv : (c * d) % p = 1) (hp : 1 < p) :
    ((c * a) % p = b) ↔ (a = (d * b) % p) := by
  have hcd : c * d ≡ 1 [ZMOD p] := hinv.trans (Int.emod_eq_of_lt (by decide) hp).symm
  calc
    _ ↔ c * a ≡ b [ZMOD p] := by unfold Int.ModEq; rw [← hb]
    _ ↔ a ≡ d * b [ZMOD p] := by
      constructor
      · intro h
        have hdc : (d * c) * a ≡ a [ZMOD p] := by
          simpa only [Int.mul_comm d c, Int.one_mul] using hcd.mul_right a
        exact hdc.symm.trans (by simpa only [Int.mul_assoc] using h.mul_left d)
      · intro h
        have hdc : (c * d) * b ≡ b [ZMOD p] := by
          simpa only [Int.one_mul] using hcd.mul_right b
        exact (by simpa only [Int.mul_assoc] using h.mul_left c : c * a ≡ (c * d) * b [ZMOD p]).trans hdc
    _ ↔ _ := by unfold Int.ModEq; rw [← ha]

theorem equiv [LogosFacts] {s : Scale} {w : Nat} {x r n m : Node} (h : Ok s w x r n m) :
    n.Equiv m := by
  obtain ⟨rfl, rfl, _, _, _, hInv, hx, hr, hn, hm⟩ := h
  have hx := checkedWidth_sound hx
  have hr := checkedWidth_sound hr
  rw [smtTypeF_eq] at hx hr
  have hn := checkedBool_sound hn
  have hm := checkedBool_sound hm
  have hinv : (s.factor * s.inverse.factor) % (2 : Int) ^ w = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hInv
  have hp : 1 < (2 : Int) ^ w :=
    hinv.symm.trans_lt (Int.emod_lt_of_pos _ (by positivity))
  refine (Node.equiv_iff _ _).2 ⟨by unfold Node.WellTyped; rw [hn]; simp, hn.trans hm.symm, ?_⟩
  intro M hM
  obtain ⟨ex, hxm⟩ := evalPayload M hM hx
  obtain ⟨er, hrm⟩ := evalPayload M hM hr
  have hl := (eqSideType hn).trans hr
  have hs := (eqSideType hm).symm.trans hx
  rw [evalEq, evalEq, evalScale M s w x _ hp hx hl ex, er, ex, evalScale M s.inverse w r _ hp hr hs er]
  simp only [__smtx_model_eval_eq, native_veq, SmtValue.Binary.injEq, true_and]
  rw [decide_eq_decide.2 (isolate hxm hrm hinv hp)]
  exact LogosFacts.value_rel_refl _

end Telos.BvScaleSolve
