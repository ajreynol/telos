import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Native.EvalConst
import Telos.Core.Step.Static

/-! The conversion rules compute the translations of the native expansions. -/

namespace Telos.BvConvertProof

open Eo Smtm SmtEval Node Template ArithRedProof

theorem bitwidth [LogosFacts] {b : Node} {w : Nat} (hb : b.smtType = .BitVec w) :
    __bv_bitwidth (__eo_typeof b.toEo) = .Numeral (w : Int) := by
  have hbT : termTy b.toEo = .BitVec w := hb
  let width : Term := .Apply (.UOp .BitVec) (.Numeral (w : Int))
  have hwidth : __eo_to_smt_type width = .BitVec w := by
    simp [width, __eo_to_smt_type, native_zleq, SmtEval.native_zleq, native_ite, native_int_to_nat]
  have hEoTy : __eo_typeof b.toEo = width :=
    LogosFacts.eo_typeof_of_smt _ _ (by rw [← termTy, hbT]; simp)
      (by rw [hwidth]; simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        SmtEval.native_and]) (by rw [hwidth]; exact hbT)
  rw [hEoTy]; rfl

theorem powTwo {w : Int} (h0 : 0 ≤ w) (hw : w < 4294967296) :
    __eo_pow (.Numeral 2) (.Numeral w) = .Numeral ((2 : Int) ^ w.toNat) := by
  simp [__eo_pow, native_and, native_zlt, native_zleq, h0, hw, native_ite, native_zexp_total, not_lt.mpr h0]

private def typedCons := Term.UOp UserOp._at__at_TypedList_cons
private def typedNilInt := Term.Apply (.UOp ._at__at_TypedList_nil) (.UOp .Int)

private def zeroList : Nat → Term
  | 0 => typedNilInt
  | k + 1 => eoApp2 ._at__at_TypedList_cons (.Numeral 0) (zeroList k)

private def indexList (i : Nat) : Nat → Term
  | 0 => typedNilInt
  | k + 1 => eoApp2 ._at__at_TypedList_cons (.Numeral (i : Int)) (indexList (i + 1) k)

private theorem zeroList_ne_stuck (k : Nat) : zeroList k ≠ .Stuck := by
  cases k <;> simp [zeroList, typedNilInt, eoApp2]

private theorem indexList_ne_stuck (i k : Nat) : indexList i k ≠ .Stuck := by
  cases k <;> simp [indexList, typedNilInt, eoApp2]

private theorem repeatRec_zero (k : Nat) : __eo_list_repeat_rec typedCons (.Numeral 0) k = zeroList k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [__eo_list_repeat_rec.eq_3 _ _ _ (by simp [typedCons]) (by simp), ih,
      __eo_mk_apply.eq_3 _ _ (by simp) (zeroList_ne_stuck k)]
    rfl

private theorem repeat_zero {i : Int} (h0 : 0 ≤ i) (hw : i < 4294967296) :
    __eo_list_repeat (.UOp ._at__at_TypedList_cons) (.Numeral 0) (.Numeral i) = zeroList i.toNat := by
  rw [__eo_list_repeat.eq_3 _ _ _ (by simp) (by simp)]
  simp [native_and, native_zleq, native_zlt, native_ite, native_int_to_nat, h0, hw, ← show
    typedCons = .UOp ._at__at_TypedList_cons from rfl, repeatRec_zero]

private theorem iota_zero (i k : Nat) :
    __iota_rec (zeroList k) (.Numeral (i : Int)) = indexList i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [zeroList, eoApp2, __iota_rec.eq_3 _ _ (by simp)]
    have hAdd : __eo_add (.Numeral (i : Int)) (.Numeral 1) = .Numeral ((i + 1 : Nat) : Int) := by
      simp [__eo_add, native_zplus]
    rw [hAdd, ih, __eo_mk_apply.eq_3 _ _ (by simp) (indexList_ne_stuck (i + 1) k)]
    rfl

private theorem uintBit_toEo (b : Node) (i : Nat) :
    (BvConvert.uintBit b i).toEo = .Apply (.Apply (.Apply (.UOp .ite)
      (eoApp2 .eq (.Apply (.UOp2 .extract (.Numeral (i : Int)) (.Numeral (i : Int))) b.toEo)
        (.Binary 1 1))) (.Numeral (2 ^ i))) (.Numeral 0) := by
  unfold BvConvert.uintBit
  rw [toEo_iteN, toEo_eqN, eoApp2, mkIndexedNode, Node.toEo_app]
  simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]

private theorem intBit_toEo (n : Node) (i : Nat) :
    (BvConvert.intBit n i).toEo = .Apply (.Apply (.Apply (.UOp .ite)
      (eoApp2 .geq (eoApp2 .mod_total n.toEo (.Numeral (2 ^ (i + 1)))) (.Numeral (2 ^ i))))
      (.Binary 1 1)) (.Binary 1 0) := by
  unfold BvConvert.intBit
  rw [toEo_iteN, toEo_geq, toEo_k2 (op := .mod_total) rfl, eoApp2, eoApp2]
  simp [Node.toEo, Const.toEo]

private theorem chain_ne_stuck (op : UserOp) {nil : Term} (hn : nil ≠ .Stuck) (xs : List Term) :
    eoRightAssocNil op nil xs ≠ .Stuck := by
  cases xs <;> simp [eoRightAssocNil, eoApp2, hn]

private theorem mkApply_apply (f a x : Term) (hx : x ≠ .Stuck) :
    __eo_mk_apply (.Apply f a) x = .Apply (.Apply f a) x :=
  __eo_mk_apply.eq_3 _ _ (by simp) hx

private theorem mkApply_op (op : UserOp) (x : Term) (hx : x ≠ .Stuck) :
    __eo_mk_apply (.UOp op) x = .Apply (.UOp op) x :=
  __eo_mk_apply.eq_3 _ _ (by simp) hx

private theorem uintExpansion (b : Node) (hb : b.toEo ≠ .Stuck) (i k : Nat) :
    __abconv_ubv_to_int_elim b.toEo (indexList i k) (.Numeral (2 ^ i)) =
      eoRightAssocNil .plus (.Numeral 0) ((BvConvert.uintBits b i k).map Node.toEo) := by
  induction k generalizing i with
  | zero => exact __abconv_ubv_to_int_elim.eq_3 _ _ hb (by simp)
  | succ k ih =>
    rw [indexList, eoApp2, __abconv_ubv_to_int_elim.eq_4 _ _ _ _ hb (by simp)]
    have hm : __eo_mul (.Numeral ((2 : Int) ^ i)) (.Numeral 2) = .Numeral (2 ^ (i + 1)) := by
      simp [__eo_mul, native_zmult, pow_succ]
    rw [hm, ih, __eo_mk_apply.eq_3 _ _ (by simp) (chain_ne_stuck .plus (by simp) _)]
    rw [BvConvert.uintBits, List.map_cons, eoRightAssocNil, eoApp2, uintBit_toEo, eoApp2]

private theorem intExpansion (n : Node) (hn : n.toEo ≠ .Stuck) (k : Nat) :
    __abconv_int_to_bv_elim n.toEo (zeroList k) (.Numeral (2 ^ k)) =
      eoRightAssocNil .concat (.Binary 0 0) ((BvConvert.intBits n k).map Node.toEo) := by
  induction k with
  | zero => exact __abconv_int_to_bv_elim.eq_3 _ _ hn (by simp)
  | succ k ih =>
    rw [zeroList, eoApp2, __abconv_int_to_bv_elim.eq_4 _ _ _ hn (by simp)]
    have hd : __eo_zdiv (.Numeral ((2 : Int) ^ (k + 1))) (.Numeral 2) = .Numeral (2 ^ k) := by
      simp [__eo_zdiv, native_ite, native_zeq, native_div_total, pow_succ]
    rw [hd, ih, BvConvert.intBits, List.map_cons, eoRightAssocNil, eoApp2, intBit_toEo, eoApp2, eoApp2]
    simp [mkApply_apply, mkApply_op, chain_ne_stuck]

private theorem getChainNil (op : UserOp) (nil : Term)
    (hBase : __eo_get_nil_rec (.UOp op) nil = nil) (xs : List Term) :
    __eo_get_nil_rec (.UOp op) (eoRightAssocNil op nil xs) = nil := by
  induction xs with
  | nil => exact hBase
  | cons x xs ih =>
    rw [eoRightAssocNil, eoApp2, __eo_get_nil_rec.eq_3 _ _ _ _ (by simp), ih]
    simp [__eo_requires, native_ite, native_teq, native_not]

private theorem chainElim (op : UserOp) (nil : Term)
    (hn : nil ≠ .Stuck) (hBase : __eo_get_nil_rec (.UOp op) nil = nil)
    (xs : List Term) :
    __eo_list_singleton_elim (.UOp op) (eoRightAssocNil op nil xs) =
      __eo_list_singleton_elim_2 (eoRightAssocNil op nil xs) := by
  unfold __eo_list_singleton_elim
  rw [__eo_is_list.eq_3 _ _ (by simp) (chain_ne_stuck op hn _), getChainNil op nil hBase]
  simp [__eo_requires, __eo_is_ok, native_ite, native_teq, native_not, hn]

private theorem toEo_typedNary {k : Kind} {op : UserOp} (hk : k.eoShape = .rightAssocNil op .typed)
    (a b : Node) (cs : List Node) :
    (mkNode k (a :: b :: cs).toArray).toEo =
      eoRightAssocNil op (typedNil op a.toEo) ((a :: b :: cs).map Node.toEo) := by
  rw [mkNode, Node.toEo_app]
  simp [Op.eoShape, hk, AppShape.toEo, Nil.eval]

private theorem uintBit_zero_type {b : Node} {w : Nat} (hb : b.smtType = .BitVec w) (hw : 0 < w) :
    termTy (BvConvert.uintBit b 0).toEo = .Int := by
  rw [uintBit_toEo, termTyG_ite, eoApp2, termTyG_eq, termTyI_extract, termTy_binary,
    termTy_toEo, hb, termTy_numeral, termTy_numeral]
  change __smtx_typeof_ite (__smtx_typeof_eq
    (__smtx_typeof_extract (.Numeral 0) (.Numeral 0) (.BitVec w)) (.BitVec 1)) .Int .Int = _
  simp [__smtx_typeof_extract, native_ite, native_nat_to_int, native_zlt, native_zleq, hw]
  rfl

private theorem intBit_type {n : Node} (hn : n.smtType = .Int) (i : Nat) :
    termTy (BvConvert.intBit n i).toEo = .BitVec 1 := by
  rw [intBit_toEo, termTyG_ite, eoApp2, termTyG_geq, eoApp2, termTyG_mod_total,
    termTy_toEo, hn, termTy_numeral, termTy_numeral, termTy_binary, termTy_binary]
  rfl

private theorem requiresSelf {x : Term} (hx : x ≠ .Stuck) (r : Term) : __eo_requires x x r = r := by
  simp [__eo_requires, native_ite, native_teq, native_not, hx]

private theorem plusNil0 : __eo_is_list_nil (.UOp .plus) (.Numeral 0) = .Boolean true := by
  simp [__eo_is_list_nil, __eo_is_list_nil_plus, __eo_to_q, __eo_is_eq,
    native_to_real, native_mk_rational, native_teq, native_not, native_and]

private theorem plusNil_apply (f a : Term) :
    __eo_is_list_nil (.UOp .plus) (.Apply f a) = .Boolean false := by
  simp [__eo_is_list_nil, __eo_is_list_nil_plus, __eo_to_q, __eo_is_eq,
    native_teq, native_not, native_and]

private theorem uintRhs {b : Node} {w : Nat} (hb : b.smtType = .BitVec w) :
    __eo_list_singleton_elim (.UOp .plus)
      (eoRightAssocNil .plus (.Numeral 0) ((BvConvert.uintBits b 0 w).map Node.toEo)) =
        (BvConvert.rhs .toInt b w).toEo := by
  rw [chainElim .plus (.Numeral 0) (by simp) (by
    rw [__eo_get_nil_rec.eq_4 _ _ (by simp) (by simp) (by simp), plusNil0, requiresSelf (by simp)])]
  match w with
  | 0 => simp [BvConvert.uintBits, BvConvert.rhs, eoRightAssocNil, __eo_list_singleton_elim_2, toEo_cint]
  | 1 =>
    simp only [BvConvert.uintBits, BvConvert.rhs, List.map_cons, List.map_nil, eoRightAssocNil, eoApp2,
      __eo_list_singleton_elim_2.eq_2, plusNil0, __eo_ite, native_ite, native_teq]
    rfl
  | k + 2 =>
    rw [BvConvert.rhs]
    have h := toEo_typedNary (k := .ADD) (op := .plus) rfl
      (BvConvert.uintBit b 0) (BvConvert.uintBit b 1) (BvConvert.uintBits b 2 k)
    have hn := uintBit_zero_type hb (by omega)
    rw [typedNil_eq, hn] at h
    simp only [BvConvert.uintBits, h, typedNilOfType, List.map_cons, eoRightAssocNil, eoApp2,
      __eo_list_singleton_elim_2.eq_2, plusNil_apply, __eo_ite, native_ite, native_teq]
    rfl

private theorem intRhs {n : Node} (hn : n.smtType = .Int) (w : Nat) :
    __eo_list_singleton_elim (.UOp .concat)
      (eoRightAssocNil .concat (.Binary 0 0) ((BvConvert.intBits n w).map Node.toEo)) =
        (BvConvert.rhs .toBv n w).toEo := by
  rw [chainElim .concat (.Binary 0 0) (by simp) (by rfl)]
  match w with
  | 0 => simp [BvConvert.intBits, BvConvert.rhs, eoRightAssocNil, __eo_list_singleton_elim_2, Node.toEo, Const.toEo]
  | 1 =>
    rw [BvConvert.intBits, List.map_cons, eoRightAssocNil, eoApp2, __eo_list_singleton_elim_2.eq_2]
    rfl
  | k + 2 =>
    rw [BvConvert.rhs]
    have h := toEo_typedNary (k := .BITVECTOR_CONCAT) (op := .concat) rfl
      (BvConvert.intBit n (k + 1)) (BvConvert.intBit n k) (BvConvert.intBits n k)
    rw [typedNil_eq, intBit_type hn] at h
    simp only [BvConvert.intBits, h, typedNilOfType, List.map_cons, eoRightAssocNil, eoApp2,
      __eo_list_singleton_elim_2.eq_2]
    rfl

private theorem uintProgram [LogosFacts] {b : Node} {w : Nat} (hb : b.smtType = .BitVec w)
    (hw : w < 4294967296) (hbN : b.toEo ≠ .Stuck)
    (hr : (BvConvert.rhs .toInt b w).toEo ≠ .Stuck) :
    __eo_prog_ubv_to_int_elim (eqFormula (BvConvert.lhs .toInt b w) (BvConvert.rhs .toInt b w)) =
      eqFormula (BvConvert.lhs .toInt b w) (BvConvert.rhs .toInt b w) := by
  rw [eqFormula, eoApp2, BvConvert.lhs, toEo_k1 (op := .ubv_to_int) rfl,
    __eo_prog_ubv_to_int_elim.eq_1, bitwidth hb]
  have h0 : 0 ≤ (w : Int) := Int.natCast_nonneg w
  rw [repeat_zero h0 (Int.ofNat_lt.mpr hw), Int.toNat_natCast, show Term.Numeral 0 = .Numeral ((0 : Nat) : Int) from rfl,
    iota_zero]
  have hneg : __eo_is_neg (.Numeral (w : Int)) = .Boolean false := by
    simp [__eo_is_neg, native_zlt, not_lt.mpr h0]
  rw [hneg, requiresSelf (by simp)]
  rw [show Term.Numeral 1 = .Numeral ((2 : Int) ^ (0 : Nat)) from rfl, uintExpansion b hbN, uintRhs hb,
    requiresSelf hr]

private theorem intProgram {n : Node} {w : Nat} (hn : n.smtType = .Int) (hw : w < 4294967296)
    (hnN : n.toEo ≠ .Stuck) (hr : (BvConvert.rhs .toBv n w).toEo ≠ .Stuck) :
    __eo_prog_int_to_bv_elim (eqFormula (BvConvert.lhs .toBv n w) (BvConvert.rhs .toBv n w)) =
      eqFormula (BvConvert.lhs .toBv n w) (BvConvert.rhs .toBv n w) := by
  have hL : (BvConvert.lhs .toBv n w).toEo =
      .Apply (.UOp1 .int_to_bv (.Numeral (w : Int))) n.toEo := by
    rw [BvConvert.lhs, mkIndexedNode, Node.toEo_app]
    simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
  rw [eqFormula, eoApp2, hL, __eo_prog_int_to_bv_elim.eq_1]
  have h0 : 0 ≤ (w : Int) := Int.natCast_nonneg w
  have hbound : (w : Int) < 4294967296 := Int.ofNat_lt.mpr hw
  have hp : __eo_pow (.Numeral 2) (.Numeral (w : Int)) = .Numeral ((2 : Int) ^ w) := by
    rw [powTwo h0 hbound, Int.toNat_natCast]
  have hneg : __eo_is_neg (.Numeral (w : Int)) = .Boolean false := by
    simp [__eo_is_neg, native_zlt, not_lt.mpr h0]
  rw [repeat_zero h0 hbound, Int.toNat_natCast]
  simp [show __eo_is_z (.Numeral (w : Int)) = .Boolean true from rfl, hneg,
    __eo_ite, native_ite, native_teq, hp]
  rw [intExpansion n hnN, intRhs hn, requiresSelf hr]

theorem provesEq [LogosFacts] {dir : BvConvert.Direction} {a n m : Node} {w : Nat}
    (h : (StaticProc.bvConvert dir a w).Ok n m) :
    ProvesEq (StaticProc.cmds (.bvConvert dir a w) n m) n m := by
  obtain ⟨rfl, rfl, ha, hw, he⟩ := h
  have hEq : termTy (eqFormula (BvConvert.lhs dir a w) (BvConvert.rhs dir a w)) = .Bool := by
    rw [← Template.toEo_eq, termTy_toEo, ← smtTypeF_eq]
    exact he
  have haN : a.toEo ≠ .Stuck := toEo_ne_stuck (by rw [ha]; cases dir <;> simp [BvConvert.Direction.argType])
  have hmN : (BvConvert.rhs dir a w).toEo ≠ .Stuck := by
    apply toEo_ne_stuck
    have hEq' := hEq
    rw [show termTy (eqFormula (BvConvert.lhs dir a w) (BvConvert.rhs dir a w)) =
      __smtx_typeof_eq (BvConvert.lhs dir a w).smtType (BvConvert.rhs dir a w).smtType from typeof_eqFormula _ _] at hEq'
    rw [smtTypeF_eq]
    exact (EvalConstProof.typeof_eq_sides hEq').2
  refine provesEq_one ?_ ?_ hEq
  · refine Telos.cmdTranslationOk_of_args (hr := by cases dir <;> rfl) ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [hEq]; simp
  · cases dir
    · exact uintProgram ((smtTypeF_eq _).symm.trans ha) hw haN hmN
    · exact intProgram ((smtTypeF_eq _).symm.trans ha) hw haN hmN

end Telos.BvConvertProof
