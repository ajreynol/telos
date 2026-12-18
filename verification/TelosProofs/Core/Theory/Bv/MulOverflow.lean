import TelosProofs.Core.Theory.Bv.BvConvert

/-! The signed and unsigned CPC overflow programs compute the native expansions. -/

open Eo Smtm SmtEval

namespace Telos.MulOverflow

open Node Template BvConvertProof
open AciProof (mk_apply eo_eq eo_ite_true eo_ite_false)

private def Word (x : Node) (w : Nat) := x.smtType = .BitVec w

variable {x y : Node} {w : Nat}

private theorem Word.alive (h : Word x w) : x.toEo ≠ .Stuck :=
  toEo_ne_stuck (by rw [smtTypeF_eq, show x.smtType = .BitVec w from h]; simp)

private theorem Word.typeOf [LogosFacts] (h : Word x w) :
    __eo_typeof x.toEo = .Apply (.UOp .BitVec) (.Numeral w) :=
  Template.typeof_bv h

private theorem Word.bit (h : Word x w) {i : Int} (hi : 0 ≤ i) (hlt : i < w) :
    Word (bit x i) 1 := by
  unfold Word at *
  rw [← termTy_toEo, MulOverflow.bit, mkIndexedNode, toEo_app]
  apply indexedTy_sound
  simp [indexedTy, h, __smtx_typeof_extract, native_ite, native_zleq, native_zlt,
    native_zplus, native_zneg, native_nat_to_int, native_int_to_nat, hi, hlt,
    show i + 1 + -i = 1 by omega]
  <;> rfl

private theorem Word.extend (h : Word x w) (i : Nat) :
    Word (extend x i) (i + w) := by
  unfold Word at *
  rw [← termTy_toEo, MulOverflow.extend, mkIndexedNode, toEo_app]
  apply indexedTy_sound
  simp [indexedTy, h, __smtx_typeof_sign_extend, native_ite, native_zleq, native_zplus,
    native_nat_to_int, native_int_to_nat]
  change Int.toNat ((i : Int) + w) = i + w
  omega

private theorem Word.pad (h : Word x w) : Word (pad x) (1 + w) := by
  unfold Word at *
  rw [← termTy_toEo, MulOverflow.pad, mkNode, toEo_app]
  apply kindTy_sound (k := .BITVECTOR_CONCAT)
  have hz : (Node.const (.bitVector 1 0)).smtType = .BitVec 1 := by
    rw [← termTy_toEo, Node.toEo, Const.toEo, termTy_binary]
    rfl
  simp [kindTy, hz, h, __smtx_typeof_concat, native_int_to_nat, native_nat_to_int, native_zplus]
  change Int.toNat (1 + (w : Int)) = 1 + w
  omega

private theorem Word.bin (hx : Word x w) (hy : Word y w) {k : Kind}
    (hk : k = .BITVECTOR_AND ∨ k = .BITVECTOR_OR ∨ k = .BITVECTOR_XOR ∨ k = .BITVECTOR_MULT) :
    Word (mkNode k #[x, y]) w := by
  unfold Word at *
  rw [← termTy_toEo, mkNode, toEo_app]
  apply kindTy_sound
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [kindTy, hx, hy, bvNilTy, __smtx_typeof_bv_op_2, native_ite, native_nateq]

private theorem Word.band (hx : Word x w) (hy : Word y w) : Word (band x y) w :=
  hx.bin hy (.inl rfl)

private theorem Word.bor (hx : Word x w) (hy : Word y w) : Word (bor x y) w :=
  hx.bin hy (.inr (.inl rfl))

private theorem Word.bxor (hx : Word x w) (hy : Word y w) : Word (bxor x y) w :=
  hx.bin hy (.inr (.inr (.inl rfl)))

private theorem Word.product (hx : Word x w) (hy : Word y w) : Word (product x y) w :=
  hx.bin hy (.inr (.inr (.inr rfl)))

private theorem bitEo (x : Node) (i : Int) :
    (bit x i).toEo = .Apply (.UOp2 .extract (.Numeral i) (.Numeral i)) x.toEo := by
  rw [bit, mkIndexedNode, Node.toEo_app]
  simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]

private theorem extendEo (x : Node) (i : Int) :
    (extend x i).toEo = .Apply (.UOp1 .sign_extend (.Numeral i)) x.toEo := by
  rw [extend, mkIndexedNode, Node.toEo_app]
  simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]

private theorem padEo (x : Node) :
    (pad x).toEo = eoApp2 .concat (.Binary 1 0) (eoApp2 .concat x.toEo (.Binary 0 0)) := by
  rw [pad, mkNode, Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, eoRightAssocNil,
    Node.toEo, Const.toEo]
  rfl

private theorem Word.chain (hx : Word x w) {k : Kind} {op : UserOp}
    (hk : k.eoShape = .rightAssocNil op .typed) (y : Node) (zs : List Node) :
    (mkNode k (x :: y :: zs).toArray).toEo =
      eoRightAssocNil op (typedNilOfType op (.BitVec w)) ((x :: y :: zs).map Node.toEo) := by
  rw [mkNode, Node.toEo_app]
  simp [Op.eoShape, hk, AppShape.toEo, Nil.eval, typedNil_eq, termTy_toEo, show x.smtType = _ from hx]

private theorem Word.bandEo (h : Word x 1) (y : Node) :
    (MulOverflow.band x y).toEo = eoApp2 .bvand x.toEo (eoApp2 .bvand y.toEo (.Binary 1 1)) :=
  h.chain (k := .BITVECTOR_AND) (op := .bvand) rfl y []

private theorem Word.borEo (h : Word x 1) (y : Node) :
    (MulOverflow.bor x y).toEo = eoApp2 .bvor x.toEo (eoApp2 .bvor y.toEo (.Binary 1 0)) :=
  h.chain (k := .BITVECTOR_OR) (op := .bvor) rfl y []

private theorem Word.bxorEo (h : Word x w) (y : Node) :
    (MulOverflow.bxor x y).toEo = eoApp2 .bvxor x.toEo (eoApp2 .bvxor y.toEo (.Binary w 0)) :=
  h.chain (k := .BITVECTOR_XOR) (op := .bvxor) rfl y []

private theorem Word.productEo (h : Word x w) (y : Node) :
    (MulOverflow.product x y).toEo = eoApp2 .bvmul x.toEo (eoApp2 .bvmul y.toEo (.Binary w (1 % 2 ^ w))) :=
  h.chain (k := .BITVECTOR_MULT) (op := .bvmul) rfl y []

private theorem Word.andNil [LogosFacts] (h : Word x 1) :
    __eo_nil (.UOp .bvand) (__eo_typeof x.toEo) = .Binary 1 1 := by
  rw [h.typeOf, AciProof.bvand_nil (by decide : 1 < 4294967296)]
  rfl

private theorem Word.orNil [LogosFacts] (h : Word x 1) :
    __eo_nil (.UOp .bvor) (__eo_typeof x.toEo) = .Binary 1 0 := by
  rw [h.typeOf, AciProof.bvor_nil (by decide : 1 < 4294967296)]
  rfl

private theorem Word.xorNil [LogosFacts] (h : Word x w) (hw : w < 4294967296) :
    __eo_nil (.UOp .bvxor) (__eo_typeof x.toEo) = .Binary w 0 := by
  rw [h.typeOf, AciProof.bvxor_nil hw]

private theorem Word.mulNil [LogosFacts] (h : Word x w) (hw : w < 4294967296) :
    __eo_nil (.UOp .bvmul) (__eo_typeof x.toEo) = .Binary w (1 % 2 ^ w) := by
  rw [h.typeOf, mulNil_bv _ hw]

private theorem Word.getBit (h : Word x w) (i : Int) :
    __eo_mk_apply (.UOp2 .extract (.Numeral i) (.Numeral i)) x.toEo = (MulOverflow.bit x i).toEo := by
  rw [mk_apply (by simp) h.alive, bitEo]

private theorem addNeg (i j : Int) :
    __eo_add (.Numeral i) (__eo_neg (.Numeral j)) = .Numeral (i - j) := by
  simp [__eo_add, __eo_neg, native_zplus, native_zneg, sub_eq_add_neg]

private theorem nextIndex (i : Nat) :
    __eo_add (.Numeral (i : Int)) (.Numeral 1) = .Numeral ((i + 1 : Nat) : Int) := by
  simp [__eo_add, native_zplus]

private theorem signedRec [LogosFacts] {a b p r : Node} (ha : Word a w) (hb : Word b w)
    (hp : Word p 1) (hr : Word r 1) (j : Int) (i k : Nat)
    (hi : i + k < w) (hj : (i : Int) + k ≤ j + 1) (hw : j < w) :
    let out := signedBits a b j p r i k
    Word out 1 ∧
    __bv_smulo_elim_rec a.toEo b.toEo p.toEo r.toEo (indexList i k) (.Numeral j) = out.toEo := by
  induction k generalizing p r i with
  | zero =>
    refine ⟨hr, ?_⟩
    exact __bv_smulo_elim_rec.eq_6 _ _ _ _ _ ha.alive hb.alive hp.alive hr.alive (by simp)
  | succ k ih =>
    have hx := ha.bit (i := j - i) (by omega) (by omega)
    have hy := hb.bit (i := (i : Int) + 1) (by omega) (by omega)
    have hn := hp.bor hx
    have ht := hy.band hn
    obtain ⟨hout, he⟩ := ih hn (hr.bor ht) (i + 1) (by omega) (by omega)
    refine ⟨hout, ?_⟩
    rw [indexList, eoApp2, __bv_smulo_elim_rec.eq_7 _ _ _ _ _ _ _ ha.alive hb.alive
      hp.alive hr.alive (by simp), nextIndex, addNeg, __eo_mk_uop2, __eo_mk_uop2,
      ha.getBit, hb.getBit, Nat.cast_add, Nat.cast_one, hy.andNil] <;> try simp
    have h1 := hp.borEo (bit a (j - i))
    have h2 := hy.bandEo (bor p (bit a (j - i)))
    have h3 := hr.borEo (band (bit b (i + 1)) (bor p (bit a (j - i))))
    simp only [eoApp2] at h1 h2 h3
    simp (disch := first | exact hx.alive | exact hy.alive | simp) only [mk_apply]
    rw [← h1, ← h2, ← h3]
    exact he

private def orChain (xs : List Node) := eoRightAssocNil .bvor (.Binary 1 0) (xs.map Node.toEo)

private theorem orChainAlive (xs : List Node) : orChain xs ≠ .Stuck := by
  cases xs <;> simp [orChain, eoRightAssocNil, eoApp2]

private theorem minusOne (w : Nat) :
    __eo_add (.Numeral w) (.Numeral (-1)) = .Numeral (w - 1) := by
  simp [__eo_add, native_zplus, sub_eq_add_neg]

private theorem unsignedRec [LogosFacts] {a b p c : Node} (ha : Word a w) (hb : Word b w)
    (hp : Word p 1) (i k : Nat) (hw : i + k ≤ w) :
    __bv_umulo_elim_rec a.toEo b.toEo p.toEo (orChain [c]) (indexList i k) (.Numeral w) =
      orChain (unsignedBits a b c (w - 1) p i k) := by
  induction k generalizing p i with
  | zero =>
    exact __bv_umulo_elim_rec.eq_6 _ _ _ _ _ ha.alive hb.alive hp.alive (orChainAlive _) (by simp)
  | succ k ih =>
    have hx := ha.bit (i := (w : Int) - 1 - i) (by omega) (by omega)
    have hy := hb.bit (i := i) (by omega) (by omega)
    have hn := hx.bor hp
    have h1 := hx.borEo p
    have h2 := hy.bandEo p
    simp only [eoApp2] at h1 h2
    rw [indexList, eoApp2, __bv_umulo_elim_rec.eq_7 _ _ _ _ _ _ _ ha.alive hb.alive hp.alive
      (orChainAlive _) (by simp), minusOne, addNeg, __eo_mk_uop2, ha.getBit, ← bitEo,
      hy.andNil, hx.orNil] <;> try simp
    simp (disch := first | exact hx.alive | simp) only [mk_apply]
    rw [← h1, ← h2, ih hn (i + 1) (by omega)]
    simp (disch := first | apply orChainAlive | simp) only [mk_apply]
    rfl

private theorem unsignedChain {a b c p : Node} {i k : Nat} {j : Int} (hb : Word b w)
    (hp : Word p 1) (hi : i < w) :
    (mkNode .BITVECTOR_OR (unsignedBits a b c j p i (k + 1)).toArray).toEo =
      orChain (unsignedBits a b c j p i (k + 1)) := by
  have ht := (hb.bit (i := i) (by omega) (by omega)).band hp
  rw [unsignedBits]
  cases k <;> rw [unsignedBits] <;>
    exact ht.chain (k := .BITVECTOR_OR) (op := .bvor) rfl _ _

private theorem mkProduct [LogosFacts] (hx : Word x w) (y : Node) (hw : w < 4294967296) :
    __eo_mk_apply (.Apply (.UOp .bvmul) x.toEo)
      (__eo_mk_apply (.Apply (.UOp .bvmul) y.toEo) (__eo_nil (.UOp .bvmul) (__eo_typeof x.toEo))) =
      (product x y).toEo := by
  rw [hx.mulNil hw, hx.productEo]
  simp (disch := simp) only [mk_apply, eoApp2]

private theorem mkBit (hx : Word x w) (i : Int) :
    __eo_mk_apply (__eo_mk_uop2 .extract (.Numeral i) (.Numeral i)) x.toEo = (bit x i).toEo := by
  rw [__eo_mk_uop2.eq_3 _ _ _ (by simp) (by simp), hx.getBit]

private theorem mkEqOne (x : Node) (hx : x.toEo ≠ .Stuck) :
    __eo_mk_apply (__eo_mk_apply (.UOp .eq) x.toEo) (.Binary 1 1) = (eqNode x one).toEo := by
  rw [mk_apply (by simp) hx, mk_apply (by simp) (by simp), Template.toEo_eq, eqFormula, eoApp2]
  simp [one, toEo, Const.toEo]

private theorem widthNe {v : Nat} (h : w ≠ v) :
    __eo_eq (.Numeral (w : Int)) (.Numeral (v : Int)) = .Boolean false := by
  rw [eo_eq (by simp) (by simp), decide_eq_false (by simpa using Ne.symm h)]

private theorem unsignedProgram [LogosFacts] {a b : Node} (ha : Word a w) (hb : Word b w)
    (hw : 0 < w) (hbound : w + 1 < 4294967296) (hm : (unsigned a b w).toEo ≠ .Stuck) :
    __eo_prog_bv_umulo_elim (eqFormula (lhs false a b) (unsigned a b w)) =
      eqFormula (lhs false a b) (unsigned a b w) := by
  have hl : (lhs false a b).toEo = .Apply (.Apply (.UOp .bvumulo) a.toEo) b.toEo :=
    toEo_spine2 (k := .BITVECTOR_UMULO) rfl a b
  rw [eqFormula, eoApp2, hl, __eo_prog_bv_umulo_elim.eq_1, bitwidth (b := a) ha]
  by_cases h : w = 1
  · subst w
    rw [Nat.cast_one, eo_eq (by simp) (by simp), decide_eq_true rfl, eo_ite_true]
    have hf : (unsigned a b 1).toEo = .Boolean false := by simp [unsigned, mkFalse, toEo, Const.toEo]
    rw [hf, requiresSelf (by simp)]
  have hn : __eo_eq (.Numeral w) (.Numeral 1) = .Boolean false := widthNe h
  have hcount : __eo_add (__eo_add (.Numeral 1) (.Numeral (w - 1))) (.Numeral (-1)) =
      .Numeral ((w - 1 : Nat) : Int) := by
    exact congrArg Term.Numeral (show (1 : Int) + ((w : Int) - 1) + (-1) = ↑(w - 1 : Nat) by omega)
  have pa := padEo a
  have pb := padEo b
  simp only [eoApp2] at pa pb
  have hp := ha.pad.product hb.pad
  have hc := hp.bit (i := w) (by omega) (by omega)
  have htop := ha.bit (i := (w : Int) - 1) (by omega) (by omega)
  have hlist := indices 1 (w - 1) (by omega)
  rw [Nat.cast_one] at hlist
  let c := bit (product (pad a) (pad b)) w
  have hcarry : __eo_mk_apply (__eo_mk_apply (.UOp .bvor) c.toEo) (.Binary 1 0) = orChain [c] := by
    rw [mk_apply (by simp) hc.alive, mk_apply (by simp) (by simp)]
    rfl
  rw [hn, eo_ite_false, minusOne, hcount, hlist, ← pa, ← pb,
    mkProduct ha.pad _ (by omega), mkBit hp, mkBit ha, hc.orNil, hcarry]
  have he := unsignedRec (c := c) ha hb htop 1 (w - 1) (by omega)
  rw [he]
  obtain ⟨k, hk⟩ : ∃ k, w - 1 = k + 1 := ⟨w - 2, by omega⟩
  rw [hk, ← unsignedChain hb htop (by omega)]
  have hor : (mkNode .BITVECTOR_OR (unsignedBits a b c (w - 1) (bit a (w - 1)) 1 (k + 1)).toArray).toEo ≠
      .Stuck := by
    rw [unsignedChain hb htop (by omega)]
    exact orChainAlive _
  rw [mkEqOne _ hor]
  have hr : unsigned a b w = eqNode (mkNode .BITVECTOR_OR
      (unsignedBits a b c (w - 1) (bit a (w - 1)) 1 (k + 1)).toArray) one := by
    simp [unsigned, h, hk, c]
  rw [← hr, requiresSelf hm]

private theorem mkMagnitude [LogosFacts] (hx : Word x w) (hw : w < 4294967296) :
    let i := (w : Int) - 1
    __eo_mk_apply (.Apply (.UOp .bvxor) x.toEo)
      (__eo_mk_apply (__eo_mk_apply (.UOp .bvxor)
        (__eo_mk_apply (__eo_mk_uop1 .sign_extend (.Numeral i))
          (__eo_mk_apply (__eo_mk_uop2 .extract (.Numeral i) (.Numeral i)) x.toEo)))
        (__eo_nil (.UOp .bvxor) (__eo_typeof x.toEo))) = (magnitude x i).toEo := by
  dsimp only
  rw [hx.xorNil hw, mkBit hx, __eo_mk_uop1.eq_2 _ _ (by simp), magnitude, hx.bxorEo, extendEo, bitEo]
  simp (disch := simp) only [mk_apply, eoApp2]

private theorem Word.magnitude (hx : Word x w) (hw : 0 < w) :
    Word (MulOverflow.magnitude x (w - 1)) w := by
  have he := (hx.bit (i := (w : Int) - 1) (by omega) (by omega)).extend (w - 1)
  rw [Nat.cast_sub hw, Nat.cast_one, Nat.sub_add_cancel hw] at he
  exact hx.bxor he

private theorem mkBand [LogosFacts] (hx : Word x 1) (hy : Word y 1) :
    __eo_mk_apply (__eo_mk_apply (.UOp .bvand) x.toEo)
      (__eo_mk_apply (__eo_mk_apply (.UOp .bvand) y.toEo)
        (__eo_nil (.UOp .bvand) (__eo_typeof x.toEo))) = (band x y).toEo := by
  rw [hx.andNil, hx.bandEo]
  simp (disch := first | exact hx.alive | exact hy.alive | simp) only [mk_apply, eoApp2]

private theorem mkXor [LogosFacts] (hx : Word x 1) (hy : Word y 1) :
    __eo_mk_apply (__eo_mk_apply (.UOp .bvxor) x.toEo)
      (__eo_mk_apply (__eo_mk_apply (.UOp .bvxor) y.toEo)
        (__eo_nil (.UOp .bvxor) (__eo_typeof x.toEo))) = (bxor x y).toEo := by
  rw [hx.xorNil (by decide), hx.bxorEo]
  simp (disch := first | exact hx.alive | exact hy.alive | simp) only [mk_apply, eoApp2]

private theorem mkOr [LogosFacts] (hx : Word x 1) (hy : Word y 1) :
    __eo_mk_apply (__eo_mk_apply (.UOp .bvor) x.toEo)
      (__eo_mk_apply (__eo_mk_apply (.UOp .bvor) y.toEo)
        (__eo_nil (.UOp .bvor) (__eo_typeof x.toEo))) = (bor x y).toEo := by
  rw [hx.orNil, hx.borEo]
  simp (disch := first | exact hx.alive | exact hy.alive | simp) only [mk_apply, eoApp2]

private theorem signedProgram [LogosFacts] {a b : Node} (ha : Word a w) (hb : Word b w)
    (hw : 0 < w) (hbound : w + 1 < 4294967296) (hm : (signed a b w).toEo ≠ .Stuck) :
    __eo_prog_bv_smulo_elim (eqFormula (lhs true a b) (signed a b w)) =
      eqFormula (lhs true a b) (signed a b w) := by
  have hl : (lhs true a b).toEo = .Apply (.Apply (.UOp .bvsmulo) a.toEo) b.toEo :=
    toEo_spine2 (k := .BITVECTOR_SMULO) rfl a b
  rw [eqFormula, eoApp2, hl, __eo_prog_bv_smulo_elim.eq_1, bitwidth (b := a) ha]
  by_cases h1 : w = 1
  · subst w
    have he : __eo_mk_apply (.Apply (.UOp .bvand) a.toEo)
        (__eo_mk_apply (.Apply (.UOp .bvand) b.toEo) (__eo_nil (.UOp .bvand) (__eo_typeof a.toEo))) =
        (band a b).toEo := by
      rw [ha.andNil, ha.bandEo]
      simp (disch := simp) only [mk_apply, eoApp2]
    rw [Nat.cast_one, eo_eq (by simp) (by simp), decide_eq_true rfl, eo_ite_true,
      he, mkEqOne _ (ha.band hb).alive, show signed a b 1 = eqNode (band a b) one from rfl,
      requiresSelf (by simp [Template.toEo_eq, eqFormula, eoApp2])]
  have hn : __eo_eq (.Numeral w) (.Numeral 1) = .Boolean false := widthNe h1
  have hea := ha.extend 1
  have heb := hb.extend 1
  rw [Nat.cast_one] at hea heb
  have hp := hea.product heb
  have hhi := hp.bit (i := w) (by omega) (by omega)
  have hlo := hp.bit (i := (w : Int) - 1) (by omega) (by omega)
  have hd := hhi.bxor hlo
  rw [hn, eo_ite_false, minusOne, ← extendEo, ← extendEo,
    mkProduct hea _ (by omega), mkBit hp, mkBit hp, mkXor hhi hlo]
  by_cases h2 : w = 2
  · subst w
    rw [show __eo_eq (.Numeral ((2 : Nat) : Int)) (.Numeral 2) = .Boolean true from rfl,
      eo_ite_true, mkEqOne _ hd.alive]
    exact requiresSelf hm _
  have hn2 : __eo_eq (.Numeral w) (.Numeral 2) = .Boolean false := widthNe h2
  have hsub : __eo_add (.Numeral w) (.Numeral (-2)) = .Numeral (w - 2) := by
    simp [__eo_add, native_zplus, sub_eq_add_neg]
  have hcount : __eo_add (__eo_add (.Numeral 1) (__eo_add (.Numeral (-1)) (.Numeral (w - 2))))
      (.Numeral (-1)) = .Numeral ((w - 3 : Nat) : Int) := by
    exact congrArg Term.Numeral (show (1 : Int) + (-1 + ((w : Int) - 2)) + (-1) = ↑(w - 3 : Nat) by omega)
  have hlist := indices 1 (w - 3) (by omega)
  rw [Nat.cast_one] at hlist
  have hx := ha.magnitude hw
  have hy := hb.magnitude hw
  have hfirst := hx.bit (i := (w : Int) - 2) (by omega) (by omega)
  have hsecond := hy.bit (i := 1) (by omega) (by omega)
  obtain ⟨hr, he⟩ := signedRec hx hy hfirst (hsecond.band hfirst) (w - 2) 1 (w - 3)
    (by omega) (by omega) (by omega)
  rw [hn2, eo_ite_false, hsub, hcount, hlist, mkMagnitude ha (by omega), mkMagnitude hb (by omega),
    mkBit hx, hy.getBit, mkBand hsecond hfirst, he, mkOr hr hd, mkEqOne _ (hr.bor hd).alive]
  simp only [signed, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte] at hm ⊢
  exact requiresSelf hm _

theorem provesEq [LogosFacts] {s : Bool} {a b n m : Node} {w : Nat}
    (h : (StaticProc.bvMulOverflow s a b w).Ok n m) :
    ProvesEq (StaticProc.cmds (.bvMulOverflow s a b w) n m) n m := by
  obtain ⟨rfl, rfl, ha, hb, hw, hbound, he⟩ := h
  have hEq : termTy (eqFormula (lhs s a b) (rhs s a b w)) = .Bool := by
    rw [← Template.toEo_eq, termTy_toEo, ← smtTypeF_eq]
    exact he
  have hm : (rhs s a b w).toEo ≠ .Stuck := by
    apply toEo_ne_stuck
    rw [smtTypeF_eq]
    rw [show termTy (eqFormula (lhs s a b) (rhs s a b w)) =
      __smtx_typeof_eq (lhs s a b).smtType (rhs s a b w).smtType from typeof_eqFormula _ _] at hEq
    exact (EvalConstProof.typeof_eq_sides hEq).2
  rw [smtTypeF_eq] at ha hb
  refine provesEq_one ?_ ?_ hEq
  · refine cmdTranslationOk_of_args (hr := by cases s <;> rfl) ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [hEq]; simp
  · cases s
    · exact unsignedProgram (a := a) (b := b) ha hb hw hbound hm
    · exact signedProgram (a := a) (b := b) ha hb hw hbound hm

end Telos.MulOverflow
