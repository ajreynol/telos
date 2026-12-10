import TelosProofs.Core.Step.Semantic
import TelosProofs.Core.Theory.Bv.Eval
import Telos.Solver.Theory.Bv.BitBlast
import Lean.Data.RArray

/-! The circuit output links used in a SAT refutation preserve SMT semantics. -/

open Eo Smtm SmtEval
open Std.Sat Std.Tactic.BVDecide

namespace Telos.Solver.Bv.BitBlast

open BvEval

set_option linter.unusedSectionVars false

variable [LogosFacts]

private theorem width_type {n : Node} {w : Nat} (h : width? n = some w) :
    __smtx_typeof n.toSmt = .BitVec w := by
  unfold width? at h
  split at h
  · rename_i w' ht
    have hw : w' = w := Option.some.inj h
    subst w'
    rwa [Node.smtTypeF_eq] at ht
  · cases h

private theorem evalWord {M : SmtModel} (hM : model_wf M) {n : Node} {w : Nat}
    (h : width? n = some w) :
    ∃ p : Int, __smtx_model_eval M n.toSmt = .Binary w p ∧ p = p % (2 : Int) ^ w :=
  LogosFacts.eval_bv M _ w hM (width_type h)

private noncomputable def packed (M : SmtModel) (n : Node) : BVExpr.PackedBitVec :=
  match width? n with
  | some w =>
    let value := match __smtx_model_eval M n.toSmt with | .Binary _ x => x | _ => 0
    ⟨BitVec.ofInt w value⟩
  | none => ⟨(0 : BitVec 0)⟩

private noncomputable def assignment (M : SmtModel) (terms : Array Node) : BVExpr.Assignment :=
  if h : 0 < terms.size then
    .branch terms.size (.ofFn (fun i => packed M terms[i]) h) (.leaf (packed M Node.mkFalse))
  else .leaf (packed M Node.mkFalse)

private theorem assignment_get (M : SmtModel) (terms : Array Node) (i : Nat) :
    (assignment M terms).get i = packed M (terms[i]?.getD Node.mkFalse) := by
  by_cases hi : i < terms.size
  · have h : 0 < terms.size := by omega
    simp only [assignment, h, ↓reduceDIte, BVExpr.Assignment.get,
      Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl, hi, ↓reduceIte, getElem?_pos, Option.getD_some]
    rw [← Lean.RArray.get_eq_getImpl]
    exact Lean.RArray.get_ofFn _ h ⟨i, hi⟩
  · unfold assignment
    split <;> simp [BVExpr.Assignment.get, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl, hi, getElem?_neg]

private theorem smt_eq (a b : Node) : (Node.eqNode a b).toSmt = .eq a.toSmt b.toSmt := by
  unfold Node.toSmt Node.eqNode Node.mkNode
  rw [Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
  rfl

private theorem smt_extract (n : Node) (i : Nat) :
    (Node.mkIndexedNode .BITVECTOR_EXTRACT #[i, i] #[n]).toSmt = .extract (.Numeral i) (.Numeral i) n.toSmt := by
  unfold Node.toSmt Node.mkIndexedNode
  rw [Node.toEo_app]
  simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
  rfl

private theorem evalEq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (.eq a b) =
      __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

private theorem evalFalse (M : SmtModel) :
    __smtx_model_eval M Node.mkFalse.toSmt = .Boolean false := by
  unfold Node.mkFalse Node.toSmt Node.toEo Const.toEo
  rw [__eo_to_smt.eq_def]
  simp only
  rw [__smtx_model_eval.eq_def]

private theorem evalBit {M : SmtModel} {n : Node} {i w : Nat} {p : Int}
    (hv : __smtx_model_eval M n.toSmt = .Binary w p)
    (hp : p = p % (2 : Int) ^ w) :
    __smtx_model_eval M (bit n i).toSmt =
      .Boolean ((BitVec.ofInt w p).getLsbD i) := by
  unfold bit
  rw [smt_eq, smt_extract, smt_bin, evalEq, evalBin, __smtx_model_eval.eq_def]
  simp only [__smtx_model_eval, hv, __smtx_model_eval_extract, native_zplus, native_zneg]
  rw [show (i : Int) + 1 + -(i : Int) = 1 by omega]
  have hp0 : 0 ≤ p := by rw [hp]; exact Int.emod_nonneg _ (by positivity)
  simp only [__smtx_model_eval_eq, native_veq, native_binary_extract, native_div_total,
    native_mod_total, native_int_pow2, native_zexp_total]
  simp [BitVec.getLsbD, BitVec.toNat_ofInt, ← hp, Nat.testBit_eq_decide_div_mod_eq,
    show ¬ (i : Int) < 0 by omega]
  conv => rhs; rw [← Int.ofNat_inj]
  push_cast
  rw [Int.toNat_of_nonneg hp0]

private theorem evalInputBit {M : SmtModel} (hM : model_wf M) (terms : Array Node) (v : BVBit) :
    __smtx_model_eval M (inputBit terms v).toSmt =
      .Boolean ((assignment M terms).toAIGAssignment v) := by
  rw [BVExpr.Assignment.toAIGAssignment_apply, assignment_get]
  unfold inputBit packed
  split <;> rename_i hw
  · rename_i w
    obtain ⟨p, hp, hmod⟩ := evalWord hM hw
    rw [hp]
    by_cases hi : v.idx.val < w
    · simpa [hw, hi] using (evalBit (i := v.idx.val) hp hmod)
    · simp [hw, hi, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi), evalFalse]
  · simp [hw, evalFalse]

private theorem evalInvert {M : SmtModel} {n : Node} {b : Bool}
    (h : __smtx_model_eval M n.toSmt = .Boolean b) (neg : Bool) :
    __smtx_model_eval M (invert n neg).toSmt = .Boolean (b ^^ neg) := by
  cases neg with
  | false => simpa [invert] using h
  | true =>
    have hs : (Node.notNode n).toSmt = .not n.toSmt := by
      unfold Node.toSmt Node.notNode Node.mkNode
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    simp only [invert, ↓reduceIte, hs]
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [h]
    cases b <;> rfl

private theorem evalAnd {M : SmtModel} {a b : Node} {x y : Bool}
    (ha : __smtx_model_eval M a.toSmt = .Boolean x)
    (hb : __smtx_model_eval M b.toSmt = .Boolean y) :
    __smtx_model_eval M (Node.andNode a b).toSmt = .Boolean (x && y) := by
  have hs : (Node.andNode a b).toSmt = .and a.toSmt (.and b.toSmt (.Boolean true)) := by
    unfold Node.toSmt Node.andNode Node.mkNode
    rw [Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, eoRightAssocNil, Nil.eval, eoApp2]
    rfl
  rw [hs]
  rw [eval_and, eval_and, ha, hb, eval_true]
  cases x <;> cases y <;> rfl

private def GateInv (M : SmtModel) (terms : Array Node) (aig : AIG BVBit) (nodes : Array Node) : Prop :=
  nodes.size ≤ aig.decls.size ∧ ∀ i (hi : i < nodes.size) (hg : i < aig.decls.size),
    __smtx_model_eval M nodes[i].toSmt =
      .Boolean (AIG.denote.go i aig.decls (assignment M terms).toAIGAssignment hg aig.hdag)

private theorem appendGates_sound {M : SmtModel} (hM : model_wf M) (terms : Array Node) (aig : AIG BVBit)
    (count : Nat) (nodes : Array Node) (h : GateInv M terms aig nodes)
    (hlen : nodes.size + count ≤ aig.decls.size) :
    GateInv M terms aig (addGates terms aig count nodes) ∧
      (addGates terms aig count nodes).size = nodes.size + count := by
  induction count generalizing nodes with
  | zero => simpa [addGates] using h
  | succ count ih =>
    have hi : nodes.size < aig.decls.size := by omega
    simp only [addGates, getElem?_pos aig.decls nodes.size hi, Option.getD_some]
    let n := gate terms nodes aig.decls[nodes.size]
    have hn : __smtx_model_eval M n.toSmt = .Boolean
        (AIG.denote.go nodes.size aig.decls (assignment M terms).toAIGAssignment hi aig.hdag) := by
      rw [AIG.denote.go.eq_def]
      unfold n
      split
      · simp [gate, evalFalse, *]
      · rename_i v hv
        simpa [gate, hv] using evalInputBit hM terms v
      · rename_i l r hg
        have ⟨hl, hr⟩ := aig.hdag hi hg
        simp only [hg, gate, getElem?_pos nodes l.gate hl, getElem?_pos nodes r.gate hr, Option.getD_some]
        exact evalAnd (evalInvert (h.2 l.gate hl _) l.invert)
          (evalInvert (h.2 r.gate hr _) r.invert)
    have hp : GateInv M terms aig (nodes.push n) := by
      refine ⟨by simpa using Nat.succ_le_of_lt hi, ?_⟩
      intro i hi' hg
      by_cases hlt : i < nodes.size
      · simpa [Array.getElem_push, hlt] using h.2 i hlt hg
      · have he : i = nodes.size := by simp at hi'; omega
        subst i
        simpa using hn
    have hlen' : (nodes.push n).size + count ≤ aig.decls.size := by simp; omega
    simpa [n, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (nodes.push n) hp hlen'

private theorem evalBvAdd (x y : BitVec w) :
    __smtx_model_eval_bvadd (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x + y).toNat := by
  simp [__smtx_model_eval_bvadd, native_zplus, native_mod_total, native_int_pow2,
    native_zexp_total, BitVec.toNat_add, show ¬ (w : Int) < 0 by omega]

private theorem evalBvMul (x y : BitVec w) :
    __smtx_model_eval_bvmul (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x * y).toNat := by
  simp [__smtx_model_eval_bvmul, native_zmult, native_mod_total, native_int_pow2,
    native_zexp_total, BitVec.toNat_mul, show ¬ (w : Int) < 0 by omega]

private theorem evalBvAnd (x y : BitVec w) :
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

private theorem evalBvOr (x y : BitVec w) :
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

private theorem evalBvNeg (x : BitVec w) :
    __smtx_model_eval_bvneg (.Binary w x.toNat) = .Binary w (-x).toNat := by
  simp only [__smtx_model_eval_bvneg, native_mod_total, native_zneg, native_int_pow2,
    native_zexp_total, show ¬ (w : Int) < 0 by omega, ↓reduceIte, Int.toNat_natCast,
    BitVec.toNat_neg, Int.natCast_emod, Int.ofNat_sub (Nat.le_of_lt x.isLt), Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  rw [sub_eq_add_neg, Int.add_emod]
  simp

theorem evalBvComp (x y : BitVec w) :
    __smtx_model_eval_bvcomp (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary 1 (BitVec.ofBool (x == y)).toNat := by
  by_cases h : x = y
  · subst y
    simp [__smtx_model_eval_bvcomp, __smtx_model_eval_ite, __smtx_model_eval_eq, native_veq]
  · have h' : x.toNat ≠ y.toNat := fun he => h (BitVec.toNat_inj.mp he)
    simp [__smtx_model_eval_bvcomp, __smtx_model_eval_ite, __smtx_model_eval_eq, native_veq,
      Bool.beq_eq_decide_eq, h, h']

private theorem array_one {α : Type} (cs : Array α) (hc : cs.size = 1) : cs = #[cs[0]] := by
  ext i hi hj
  · simpa using hc
  · have : i = 0 := by omega
    subst i
    rfl

private theorem array_two {α : Type} (cs : Array α) (hc : cs.size = 2) : cs = #[cs[0], cs[1]] := by
  ext i hi hj
  · simpa using hc
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl

theorem array_three {α : Type} (cs : Array α) (hc : cs.size = 3) :
    cs = #[cs[0], cs[1], cs[2]] := by
  ext i hi hj
  · simpa using hc
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

private theorem mapM_rel {α β γ : Type} (proj : α → β) {f : α → Option γ} {P : β → γ → Prop}
    (hf : ∀ a b, f a = some b → P (proj a) b) :
    ∀ {xs : List α} {ys : List γ}, xs.mapM f = some ys → List.Forall₂ P (xs.map proj) ys
  | [], _, h => by cases (show some [] = some _ from h); exact .nil
  | a :: xs, _, h => by
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hx : xs.mapM f with
      | none => simp [List.mapM_cons, ha, hx] at h
      | some zs =>
        simp [List.mapM_cons, ha, hx] at h
        subst_vars
        exact .cons (hf _ _ ha) (mapM_rel proj hf hx)

private theorem input_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs)
    {n : Node} {w : Nat} (hw : width? n = some w) {e : BVExpr w}
    (h : inputExpr inputs w n = some e) :
    __smtx_model_eval M n.toSmt = .Binary w (e.eval (assignment M inputs.terms)).toNat := by
  unfold inputExpr at h
  split at h
  next i hi =>
    split at h
    next hterm =>
      obtain rfl := Option.some.inj h
      obtain ⟨p, hp, hm⟩ := evalWord hM hw
      rw [hp, BVExpr.eval_var, assignment_get, hterm]
      have hpak : packed M n = ⟨BitVec.ofInt w p⟩ := by
        unfold packed
        rw [hw]
        simp [hp]
      rw [show (some n).getD Node.mkFalse = n from rfl, hpak]
      rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, toInt_ofInt_mod, ← hm]
    next => cases h
  next => cases h

private theorem evalChain {M : SmtModel} (a : BVExpr.Assignment) (u : UserOp) (op : BVBinOp)
    (nil : Term) (v : BitVec w)
    (hNil : __smtx_model_eval M (__eo_to_smt nil) = .Binary w v.toNat)
    (hOp : ∀ (x y : Term) (p q : BitVec w),
      __smtx_model_eval M (__eo_to_smt x) = .Binary w p.toNat →
      __smtx_model_eval M (__eo_to_smt y) = .Binary w q.toNat →
      __smtx_model_eval M (__eo_to_smt (eoApp2 u x y)) = .Binary w (op.eval p q).toNat)
    {xs : List Node} {es : List (BVExpr w)}
    (h : List.Forall₂ (fun x e => width? x = some w ∧
      __smtx_model_eval M x.toSmt = .Binary w (e.eval a).toNat) xs es) :
    __smtx_model_eval M (__eo_to_smt (eoRightAssocNil u nil (xs.map Node.toEo))) =
      .Binary w ((es.foldr (fun x y => BVExpr.bin x op y) (.const v)).eval a).toNat := by
  induction h with
  | nil => exact hNil
  | @cons x e xs es hx hr ih =>
    simp only [List.map_cons, eoRightAssocNil, List.foldr_cons, BVExpr.eval_bin]
    exact hOp _ _ _ _ hx.2 ih

private theorem chainSpec {k : Kind} {op : BVBinOp} {initial : Int}
    (h : chainOp k = some (op, initial)) :
    ∃ u, k.eoShape = .rightAssocNil u .typed ∧
      (∀ (M : SmtModel) (w : Nat),
        __smtx_model_eval M (__eo_to_smt (typedNilOfType u (.BitVec w))) =
          .Binary w (BitVec.ofInt w initial).toNat) ∧
      (∀ (M : SmtModel) (w : Nat) (x y : Term) (p q : BitVec w),
        __smtx_model_eval M (__eo_to_smt x) = .Binary w p.toNat →
        __smtx_model_eval M (__eo_to_smt y) = .Binary w q.toNat →
        __smtx_model_eval M (__eo_to_smt (eoApp2 u x y)) = .Binary w (op.eval p q).toNat) := by
  cases k <;> simp only [chainOp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, rfl, ?_, ?_⟩
    · intro M w
      rw [toInt_ofInt_mod]
      simp only [typedNilOfType]
      change __smtx_model_eval M (SmtTerm.Binary _ _) = _
      rw [evalBin]
      all_goals
        have hp : 0 < (2 : Int) ^ w := by positivity
        have hmax : (-1 : Int) % 2 ^ w = 2 ^ w - 1 :=
          Int.neg_emod_eq_sub_emod.trans (Int.emod_eq_of_lt (by omega) (by omega))
        simp only [hmax, Int.zero_emod]
    · intro M w x y p q hx hy
      first
      | change __smtx_model_eval M (.bvadd (__eo_to_smt x) (__eo_to_smt y)) = _
      | change __smtx_model_eval M (.bvmul (__eo_to_smt x) (__eo_to_smt y)) = _
      | change __smtx_model_eval M (.bvand (__eo_to_smt x) (__eo_to_smt y)) = _
      | change __smtx_model_eval M (.bvor (__eo_to_smt x) (__eo_to_smt y)) = _
      | change __smtx_model_eval M (.bvxor (__eo_to_smt x) (__eo_to_smt y)) = _
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hx, hy]
      first | exact evalBvAdd p q | exact evalBvMul p q | exact evalBvAnd p q | exact evalBvOr p q | exact evalBvXor p q

private theorem evalConcatChain {M : SmtModel} (a : BVExpr.Assignment)
    {xs : List Node} {es : List (Σ w, BVExpr w)}
    (h : List.Forall₂ (fun x (e : Σ w, BVExpr w) =>
      width? x = some e.1 ∧ __smtx_model_eval M x.toSmt = .Binary e.1 (e.2.eval a).toNat) xs es) :
    __smtx_model_eval M (__eo_to_smt (eoRightAssocNil .concat (.Binary 0 0) (xs.map Node.toEo))) =
      .Binary (concatWords es).1 ((concatWords es).2.eval a).toNat := by
  induction h with
  | nil => exact evalBin M 0 0
  | @cons x e xs es hx hr ih =>
    simp only [List.map_cons, eoRightAssocNil, concatWords, BVExpr.eval_append]
    change __smtx_model_eval M (.concat x.toSmt
      (__eo_to_smt (eoRightAssocNil .concat (.Binary 0 0) (xs.map Node.toEo)))) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [hx.2, ih]
    exact evalBvConcat _ _

private theorem eval_cast {v w : Nat} (e : BVExpr v) (h : v = w) (a : BVExpr.Assignment) :
    ((h ▸ e : BVExpr w).eval a).toNat = (e.eval a).toNat := by
  subst w
  rfl

private theorem eval_negWord (a : BVExpr.Assignment) (e : BVExpr w) :
    (negWord e).eval a = -(e.eval a) := by
  simpa only [negWord, BVExpr.eval_bin, BVExpr.eval_const, BVExpr.eval_un, BVBinOp.eval_add,
    BVUnOp.eval_not] using (BitVec.neg_eq_not_add (e.eval a)).symm

private theorem eval_signExtendWord (a : BVExpr.Assignment) (e : BVExpr w) (count : Nat) :
    (signExtendWord count e).eval a = (e.eval a).signExtend (count + w) := by
  rw [signExtendWord, BVExpr.eval_append, BVExpr.eval, BVExpr.eval_extract]
  have cast_eq {m n : Nat} (x : BitVec m) (h : m = n) : (h ▸ x : BitVec n) = x.cast h := by
    subst n
    rfl
  rw [cast_eq]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, BitVec.getLsbD_replicate,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, Nat.one_mul, Nat.mod_one, Nat.add_zero, Nat.zero_lt_one,
    decide_true, Bool.true_and]
  by_cases hw : i < w
  · simp [hw, hi]
  · simp [hw, hi, show i - w < count by omega, BitVec.msb_eq_getLsbD_last]

private theorem extract_one (x : BitVec w) (i : Nat) :
    x.extractLsb' i 1 = BitVec.ofBool (x.getLsbD i) := by
  apply BitVec.eq_of_getElem_eq
  intro bit hb
  have : bit = 0 := by omega
  subst bit
  simp [BitVec.getElem_extractLsb', BitVec.getElem_ofBool]

private theorem eval_compBits (a : BVExpr.Assignment) (x y : BVExpr w) (count : Nat) :
    (compBits x y count).eval a =
      BitVec.ofBool (decide (∀ i < count, (x.eval a).getLsbD i = (y.eval a).getLsbD i)) := by
  induction count with
  | zero => simp [compBits]
  | succ i ih =>
    simp only [compBits, BVExpr.eval_bin, BVBinOp.eval_and, BVBinOp.eval_xor,
      BVExpr.eval_un, BVUnOp.eval_not, BVExpr.eval_extract, extract_one, ih,
      BitVec.ofBool_xor_ofBool, BitVec.not_ofBool, BitVec.ofBool_and_ofBool]
    congr 1
    simp only [Nat.forall_lt_succ_right]
    cases (x.eval a).getLsbD i <;> cases (y.eval a).getLsbD i <;> rfl

private theorem native_pow2 (w : Nat) : native_int_pow2 (w : Int) = (2 : Int) ^ w := by
  simp [native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]

private theorem modWord {w n : Nat} (h : n < 2 ^ w) : ((n : Int) % (2 : Int) ^ w) = n :=
  Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h)

private theorem evalBvUDiv (x y : BitVec w) :
    __smtx_model_eval_bvudiv (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x.smtUDiv y).toNat := by
  rw [BitVec.smtUDiv_eq]
  by_cases hy : y = 0#w
  · subst y
    rw [ite_eq_left rfl]
    have hz : native_zeq ((0#w).toNat : Int) 0 = true := by simp [native_zeq]
    have hm : native_binary_max (w : Int) = ((2 ^ w - 1 : Nat) : Int) := by
      simp only [native_binary_max, native_zplus, native_zneg, native_pow2,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Int.sub_eq_add_neg]
    simp only [__smtx_model_eval_bvudiv, hz, native_ite, ↓reduceIte, hm, native_pow2, native_mod_total,
      BitVec.toNat_allOnes]
    rw [modWord (by have := Nat.two_pow_pos w; omega)]
  · have hny : (y.toNat : Int) ≠ 0 := by
      have hnat : y.toNat ≠ 0 := by simpa [← BitVec.toNat_inj] using hy
      exact_mod_cast hnat
    simp only [__smtx_model_eval_bvudiv, native_zeq, hny, decide_false, native_ite, Bool.false_eq_true,
      ↓reduceIte, hy, BitVec.toNat_udiv, native_mod_total, native_div_total, native_pow2]
    rw [← Int.natCast_ediv, modWord (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)]

private theorem evalBvURem (x y : BitVec w) :
    __smtx_model_eval_bvurem (.Binary w x.toNat) (.Binary w y.toNat) = .Binary w (x % y).toNat := by
  simp only [__smtx_model_eval_bvurem, native_zeq, native_ite, native_mod_total, native_pow2, BitVec.toNat_umod]
  by_cases hy : (y.toNat : Int) = 0
  · have h : y.toNat = 0 := by exact_mod_cast hy
    simp [h, modWord x.isLt]
  · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [← Int.natCast_emod, modWord (Nat.lt_of_le_of_lt (Nat.mod_le ..) x.isLt)]

private theorem evalBvShl (x y : BitVec w) :
    __smtx_model_eval_bvshl (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x <<< y.toNat).toNat := by
  simp only [__smtx_model_eval_bvshl, native_mod_total, native_zmult, native_pow2,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  norm_cast

private theorem evalBvLshr (x y : BitVec w) :
    __smtx_model_eval_bvlshr (.Binary w x.toNat) (.Binary w y.toNat) =
      .Binary w (x >>> y.toNat).toNat := by
  simp only [__smtx_model_eval_bvlshr, native_mod_total, native_div_total, native_pow2,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Int) ^ y.toNat = (↑(2 ^ y.toNat : Nat) : Int) from (Int.natCast_pow 2 y.toNat).symm,
    ← Int.natCast_ediv, modWord (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)]

private theorem evalBvAshr (x y : BitVec w) :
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

private theorem eval_mask (a : BVExpr.Assignment) (b : BVExpr 1) (w : Nat) :
    ((.replicate w b (Nat.one_mul w).symm : BVExpr w).eval a) =
      if (b.eval a).getLsbD 0 then BitVec.allOnes w else 0 := by
  rw [BVExpr.eval]
  have cast_eq {m n : Nat} (x : BitVec m) (h : m = n) : (h ▸ x : BitVec n) = x.cast h := by
    subst n
    rfl
  rw [cast_eq]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_replicate, Nat.one_mul, Nat.mod_one, hi,
    decide_true, Bool.true_and]
  cases h : (b.eval a).getLsbD 0 <;> simp [hi]

private theorem eval_iteWord (a : BVExpr.Assignment) (c : BVExpr 1) (t e : BVExpr w) :
    (iteWord c t e).eval a = if (c.eval a).toNat = 1 then t.eval a else e.eval a := by
  simp only [iteWord, BVExpr.eval_bin, BVExpr.eval_un, BVBinOp.eval_and, BVBinOp.eval_or,
    BVUnOp.eval_not, eval_mask]
  have hc := (c.eval a).isLt
  have hb : (c.eval a).getLsbD 0 = decide ((c.eval a).toNat = 1) := by
    rw [show (0 : Nat) = 1 - 1 by decide, BitVec.getLsbD_last]
    simp only [Nat.reduceSub, pow_zero, decide_eq_decide]
    omega
  rw [hb]
  split <;> simp_all

theorem wordIte_sound (M : SmtModel) {c t e : Node} {b : Nat} {vt ve : SmtValue}
    (hc : __smtx_model_eval M c.toSmt = .Binary 1 b)
    (ht : __smtx_model_eval M t.toSmt = vt) (he : __smtx_model_eval M e.toSmt = ve) :
    __smtx_model_eval M (Node.app (.kind .BITVECTOR_ITE) #[c, t, e]).toSmt =
      if b = 1 then vt else ve := by
  unfold Node.toSmt
  rw [Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
  change __smtx_model_eval M (.ite (.eq c.toSmt (.Binary 1 1)) t.toSmt e.toSmt) = _
  rw [__smtx_model_eval.eq_def]
  simp only [evalEq, evalBin, hc, ht, he, __smtx_model_eval_eq, native_veq]
  by_cases hb : b = 1 <;> simp [hb, __smtx_model_eval_ite]

private theorem eval_compile (op : WordBinOp) (a : BVExpr.Assignment) (x y : BVExpr w) :
    (op.compile x y).eval a = op.eval (x.eval a) (y.eval a) := by
  cases op
  case udiv =>
    by_cases hxy : x = y
    · subst x
      simp only [WordBinOp.compile, WordBinOp.eval, ↓reduceIte, BVExpr.eval_bin, BVBinOp.eval_or,
        eval_mask, eval_compBits, BVExpr.eval_const, ← BitVec.eq_of_getLsbD_eq_iff,
        BitVec.getLsbD_ofBool, decide_true, Bool.true_and, BitVec.smtUDiv_eq]
      by_cases hy : y.eval a = 0#w <;> simp [hy]
    · simp only [WordBinOp.compile, WordBinOp.eval, hxy, ↓reduceIte, BVExpr.eval_bin, BVBinOp.eval_or,
        BVBinOp.eval_udiv, eval_mask, eval_compBits, BVExpr.eval_const, ← BitVec.eq_of_getLsbD_eq_iff,
        BitVec.getLsbD_ofBool, decide_true, Bool.true_and, BitVec.smtUDiv_eq]
      by_cases hy : y.eval a = 0#w
      · simp [hy, BitVec.udiv_zero]
      · simp [hy]
  case shl =>
    simp only [WordBinOp.compile, WordBinOp.eval, BVExpr.eval_shiftLeft]
    change (x.eval a) <<< (y.eval a).toNat = _
    by_cases hy : w ≤ (y.eval a).toNat
    · simp [hy]
    · simp [hy]
  all_goals rfl

theorem wordBinOp_sound (M : SmtModel) {k : Kind} {op : WordBinOp} {a b : Node} {x y : BitVec w}
    (hop : wordBinOp k = some op) (hx : __smtx_model_eval M a.toSmt = .Binary w x.toNat)
    (hy : __smtx_model_eval M b.toSmt = .Binary w y.toNat) :
    __smtx_model_eval M (Node.app (.kind k) #[a, b]).toSmt = .Binary w (op.eval x y).toNat := by
  unfold wordBinOp at hop
  split at hop <;> cases hop
  all_goals
    unfold Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
    first
    | change __smtx_model_eval M (.bvudiv a.toSmt b.toSmt) = _
    | change __smtx_model_eval M (.bvurem a.toSmt b.toSmt) = _
    | change __smtx_model_eval M (.bvshl a.toSmt b.toSmt) = _
    | change __smtx_model_eval M (.bvlshr a.toSmt b.toSmt) = _
    | change __smtx_model_eval M (.bvashr a.toSmt b.toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [hx, hy]
  · exact evalBvUDiv x y
  · exact evalBvURem x y
  · by_cases h : w ≤ y.toNat
    · rw [evalBvShl, BitVec.shiftLeft_eq_zero h]
      simp only [WordBinOp.eval, h, ↓reduceIte]
      rfl
    · simpa only [WordBinOp.eval, h, ↓reduceIte] using evalBvShl x y
  · exact evalBvLshr x y
  · exact evalBvAshr x y

private theorem firstRelated {β : Type} {P : Node → β → Prop} {cs : Array Node} {es : List β}
    (hs : 2 ≤ cs.size) (h : List.Forall₂ P cs.toList es) : ∃ b, P cs[0] b := by
  rcases cs with ⟨l⟩
  cases l with
  | nil => simp at hs
  | cons x xs =>
    cases h with
    | @cons _ e _ _ hx _ => exact ⟨e, hx⟩

/-- `e` is a word of `n`. -/
private def IsWord (M : SmtModel) (inputs : Inputs) (n : Node) (w : Nat) (e : BVExpr w) : Prop :=
  width? n = some w ∧
    __smtx_model_eval M n.toSmt = .Binary w (e.eval (assignment M inputs.terms)).toNat

private theorem word_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs)
    {child : (v : Nat) → Node → Option (BVExpr v)}
    (ih : ∀ v n e, child v n = some e → IsWord M inputs n v e) (w : Nat) (n : Node)
    (expr : BVExpr w) (h : word inputs child w n = some expr) : IsWord M inputs n w expr := by
  revert h
  fun_cases word inputs child w n
  case case2 w j p hwidth =>
    intro h
    have hw : width? (Node.const (.bitVector j p)) = some w := by simpa using hwidth
    obtain rfl := Option.some.inj h
    obtain ⟨v, hv, hm⟩ := evalWord hM hw
    have hc : __smtx_model_eval M (Node.const (.bitVector j p)).toSmt = .Binary j p := by
      rw [smt_bin, evalBin]
    rw [hc] at hv
    have hval := (SmtValue.Binary.inj hv).2
    subst v
    exact ⟨hw, by rw [hc, hv, BVExpr.eval_const, toInt_ofInt_mod, ← hm]⟩
  case case3 w is cs hi hc lo high hwidth =>
    intro h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    next hcheck =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
      obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
      obtain rfl := Option.some.inj h
      refine ⟨by simpa using hwidth, ?_⟩
      have hto : (Node.app (.indexed .BITVECTOR_EXTRACT is) cs).toSmt =
          .extract (.Numeral is[0]) (.Numeral is[1]) cs[0].toSmt := by
        rw [show Node.app (.indexed .BITVECTOR_EXTRACT is) cs =
          Node.app (.indexed .BITVECTOR_EXTRACT #[is[0], is[1]]) #[cs[0]] from
            congrArg₂ Node.app (congrArg (Op.indexed .BITVECTOR_EXTRACT) (array_two is hi)) (array_one cs hc)]
        unfold Node.toSmt
        rw [Node.toEo_app]
        simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
        rfl
      rw [hto, __smtx_model_eval.eq_def]
      simp only [__smtx_model_eval, (ih _ _ _ he).2, BVExpr.eval_extract]
      exact evalBvExtract _ _ _ _ hcheck.1.1.1 (by omega)
    next => cases h
  case case6 w is cs hi hc hwidth =>
    intro h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    next hcount =>
      split at h
      next hsize =>
        obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
        obtain rfl := Option.some.inj h
        refine ⟨by simpa using hwidth, ?_⟩
        have hto : (Node.app (.indexed .BITVECTOR_SIGN_EXTEND is) cs).toSmt =
            .sign_extend (.Numeral is[0]) cs[0].toSmt := by
          rw [show Node.app (.indexed .BITVECTOR_SIGN_EXTEND is) cs =
            Node.app (.indexed .BITVECTOR_SIGN_EXTEND #[is[0]]) #[cs[0]] from
              congrArg₂ Node.app (congrArg (Op.indexed .BITVECTOR_SIGN_EXTEND) (array_one is hi))
                (array_one cs hc)]
          unfold Node.toSmt
          rw [Node.toEo_app]
          simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
          rfl
        rw [hto, __smtx_model_eval.eq_def]
        simp only [(ih _ _ _ he).2, eval_cast, eval_signExtendWord]
        rw [show __smtx_model_eval M (.Numeral is[0]) = .Numeral is[0] from rfl]
        rw [show SmtValue.Numeral is[0] = .Numeral (is[0].toNat : Int) from
          congrArg SmtValue.Numeral (Int.toNat_of_nonneg hcount).symm, LogosFacts.eval_bv_sign_extend]
        exact congrArg (fun t : Nat =>
          SmtValue.Binary t (((e.eval (assignment M inputs.terms)).signExtend
            (is[0].toNat + v)).toNat : Int)) hsize
      next => cases h
    next => cases h
  case case9 w cs hc hwidth =>
    intro h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨by simpa using hwidth, ?_⟩
    have hto : (Node.app (.kind .BITVECTOR_NOT) cs).toSmt = .bvnot cs[0].toSmt := by
      rw [congrArg (Node.app (.kind .BITVECTOR_NOT)) (array_one cs hc)]
      unfold Node.toSmt
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    rw [hto, __smtx_model_eval.eq_def]
    simp only [(ih _ _ _ he).2, BVExpr.eval_un, BVUnOp.eval_not]
    exact evalBvNot _
  case case11 w cs hc hwidth =>
    intro h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨by simpa using hwidth, ?_⟩
    have hto : (Node.app (.kind .BITVECTOR_NEG) cs).toSmt = .bvneg cs[0].toSmt := by
      rw [congrArg (Node.app (.kind .BITVECTOR_NEG)) (array_one cs hc)]
      unfold Node.toSmt
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    rw [hto, __smtx_model_eval.eq_def]
    simp only [(ih _ _ _ he).2, eval_negWord]
    exact evalBvNeg _
  case case13 w cs hc hwidth =>
    intro h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨by simpa using hwidth, ?_⟩
    have hto : (Node.app (.kind .BITVECTOR_SUB) cs).toSmt = .bvsub cs[0].toSmt cs[1].toSmt := by
      rw [congrArg (Node.app (.kind .BITVECTOR_SUB)) (array_two cs hc)]
      unfold Node.toSmt
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    rw [hto, __smtx_model_eval.eq_def]
    simp only [(ih _ _ _ he).2, (ih _ _ _ hf).2, __smtx_model_eval_bvsub,
      BVExpr.eval_bin, BVBinOp.eval_add, eval_negWord, evalBvNeg, evalBvAdd]
  case case15 w cs hc h1 hwidth =>
    intro h
    subst h1
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨by simpa using hwidth, ?_⟩
    have hto : (Node.app (.kind .BITVECTOR_COMP) cs).toSmt = .bvcomp cs[0].toSmt cs[1].toSmt := by
      rw [congrArg (Node.app (.kind .BITVECTOR_COMP)) (array_two cs hc)]
      unfold Node.toSmt
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
      rfl
    rw [hto, __smtx_model_eval.eq_def]
    simp only [(ih _ _ _ hx).2, (ih _ _ _ hy).2, evalBvComp, eval_compBits]
    simp only [Bool.beq_eq_decide_eq, BitVec.eq_of_getLsbD_eq_iff]
    rfl
  case case18 w cs hc hwidth =>
    intro h
    obtain ⟨c, hcond, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨by simpa using hwidth, ?_⟩
    rw [eval_iteWord, congrArg (Node.app (.kind .BITVECTOR_ITE)) (array_three cs hc),
      wordIte_sound M (ih _ _ _ hcond).2 (ih _ _ _ ht).2 (ih _ _ _ he).2]
    split <;> rfl
  case case21 w cs hc hwidth =>
    intro h
    obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.1 h
    have rel := mapM_rel id
      (P := fun x (e : Σ v, BVExpr v) =>
        width? x = some e.1 ∧
          __smtx_model_eval M x.toSmt = .Binary e.1 (e.2.eval (assignment M inputs.terms)).toNat)
      (fun x e (he : (do
        let v ← width? x
        return ⟨v, ← child v x⟩) = some e) => by
        obtain ⟨v, hv, he⟩ := Option.bind_eq_some_iff.1 he
        obtain ⟨y, hy, he⟩ := Option.bind_eq_some_iff.1 he
        obtain rfl := Option.some.inj he
        exact ih v x y hy) hes
    rw [List.map_id] at rel
    obtain ⟨first, hfirst⟩ := firstRelated (by omega) rel
    have he := evalConcatChain (assignment M inputs.terms) rel
    dsimp only at h
    split at h
    next hw =>
      obtain rfl := Option.some.inj h
      refine ⟨by simpa using hwidth, ?_⟩
      unfold Node.toSmt
      rw [toEo_chain cs (by omega) (op := .concat) rfl, Node.typedNil_eq, Node.termTy_toEo,
        show cs[0].smtType = .BitVec first.1 from width_type hfirst.1, typedNilOfType, eval_cast, he]
      exact congrArg (fun v : Nat =>
        SmtValue.Binary v ((concatWords es).2.eval (assignment M inputs.terms)).toNat) hw
    next => cases h
  case case23 w cs k _ _ _ _ _ _ op nil hop hc hwidth =>
    intro h
    obtain ⟨es, hes, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    obtain ⟨u, hu, hnil, hstep⟩ := chainSpec hop
    have rel := mapM_rel id
      (P := fun x e => width? x = some w ∧ __smtx_model_eval M x.toSmt =
        .Binary w (BVExpr.eval (assignment M inputs.terms) e).toNat)
      (fun x e he => ih w x e he) hes
    rw [List.map_id] at rel
    refine ⟨by simpa using hwidth, ?_⟩
    obtain ⟨_, hf⟩ := firstRelated (by omega) rel
    have hfirst : cs[0].smtType = .BitVec w := width_type hf.1
    unfold Node.toSmt
    rw [toEo_chain cs (by omega) hu, Node.typedNil_eq, Node.termTy_toEo, hfirst]
    exact evalChain (assignment M inputs.terms) u op _ _ (hnil M w) (hstep M w) rel
  case case24 w cs k _ _ _ _ _ _ _ op hop hc hwidth =>
    intro h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    refine ⟨by simpa using hwidth, ?_⟩
    rw [eval_compile, congrArg (Node.app (.kind k)) (array_two cs hc)]
    exact wordBinOp_sound M hop (ih _ _ _ hx).2 (ih _ _ _ hy).2
  case case26 w cs k _ _ _ _ _ _ _ hop hwidth =>
    intro h
    have hw : width? (.app (.kind k) cs) = some w := by simpa using hwidth
    exact ⟨hw, input_sound hM inputs hw h⟩
  case case27 w hwidth _ _ _ _ =>
    intro h
    have hw : width? n = some w := by simpa using hwidth
    exact ⟨hw, input_sound hM inputs hw h⟩
  all_goals (intro h; cases h)

/-- The words compiled so far are words of their terms. -/
private def WordsInv (M : SmtModel) (inputs : Inputs) (s : Words) : Prop :=
  ∀ n e, s.get? ⟨n⟩ = some e → IsWord M inputs n e.1 e.2

private theorem find_sound {M : SmtModel} {inputs : Inputs} {s : Words} (hs : WordsInv M inputs s)
    (v : Nat) (n : Node) (e : BVExpr v) (h : s.find? v n = some e) : IsWord M inputs n v e := by
  unfold Words.find? at h
  split at h
  next e' he =>
    split at h
    next hv =>
      obtain ⟨v', e'⟩ := e'
      obtain rfl : v' = v := hv
      obtain rfl := Option.some.inj h
      exact hs n _ he
    next => cases h
  next => cases h

private theorem foldlM_inv {α β : Type} {P : β → Prop} {f : β → α → Option β}
    (hf : ∀ a s t, P s → f s a = some t → P t) :
    ∀ {xs : List α} {s t : β}, P s → xs.foldlM f s = some t → P t
  | [], _, _, hs, h => by obtain rfl := Option.some.inj h; exact hs
  | a :: xs, s, t, hs, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
    exact foldlM_inv hf (hf a s u hs hu) h

private theorem compile_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (n : Node)
    (s t : Words) (hs : WordsInv M inputs s) (h : s.compile inputs n = some t) :
    WordsInv M inputs t := by
  obtain ⟨w, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := Option.some.inj h
  intro m f hf
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hf
  split at hf
  next hm =>
    obtain rfl : n = m := congrArg Key.node (eq_of_beq hm)
    obtain rfl := Option.some.inj hf
    exact word_sound hM inputs (find_sound hs) w n e he
  next => exact hs m f hf

private theorem add_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (n : Node)
    (s t : Words) (hs : WordsInv M inputs s) (h : s.add inputs n = some t) : WordsInv M inputs t := by
  by_cases hn : s.contains ⟨n⟩
  · rw [Words.add.eq_def, ite_eq_left hn] at h
    obtain rfl := Option.some.inj h; exact hs
  match n, h with
  | .app op cs, h =>
    rw [Words.add.eq_def, ite_eq_right hn] at h
    dsimp only at h
    split at h
    · obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      exact compile_sound hM inputs _ u t
        (foldlM_inv (fun ⟨c, hc⟩ s t hs h => add_sound hM inputs c s t hs h) hs hu) h
    · exact compile_sound hM inputs _ s t hs h
  | .const _, h | .var .., h | .boundVar .., h | .skolem .., h =>
    rw [Words.add.eq_def, ite_eq_right hn] at h
    exact compile_sound hM inputs _ s t hs h
termination_by sizeOf n
decreasing_by simp_wf; have := Array.sizeOf_lt_of_mem hc; omega

private theorem predicate_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (n : Node)
    (words words' : Words) (r : Option BVLogicalExpr) (hs : WordsInv M inputs words)
    (h : predicate inputs words n = (r, words')) : WordsInv M inputs words' ∧
      ∀ e, r = some e → __smtx_model_eval M n.toSmt = .Boolean (e.eval (assignment M inputs.terms)) := by
  have none_sound {s : Words} (hs : WordsInv M inputs s)
      (h : ((none : Option BVLogicalExpr), s) = (r, words')) : WordsInv M inputs words' ∧
      ∀ e, r = some e → __smtx_model_eval M n.toSmt = .Boolean (e.eval (assignment M inputs.terms)) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hs, fun _ h => by cases h⟩
  have empty : WordsInv M inputs {} := fun _ _ h => by simp at h
  unfold predicate at h
  split at h
  next k cs =>
    split at h
    next hcs =>
      split at h
      · exact none_sound hs h
      next hkind =>
        split at h
        · exact none_sound hs h
        next w _ =>
        split at h
        · exact none_sound empty h
        next t ht =>
        obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.1 ht
        have hs := add_sound hM inputs _ _ _ (add_sound hM inputs _ _ _ hs hu) ht
        split at h
        · exact none_sound empty h
        next e he =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨hs, fun e' h' => ?_⟩
        obtain rfl := Option.some.inj h'
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 he
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
        have h1 := (find_sound hs w cs[0] x hx).2
        have h2 := (find_sound hs w cs[1] y hy).2
        have hk : k = .EQUAL ∨ k = .BITVECTOR_ULT ∨ k = .BITVECTOR_SLT := by
          by_contra! hn
          simp [hn.1, hn.2.1, hn.2.2] at hkind
        have hcs' : cs = #[cs[0], cs[1]] := array_two cs hcs
        rcases hk with rfl | rfl | rfl <;> simp only [comparison, Option.some.injEq] at h <;> subst e
        · rw [congrArg (Node.app (.kind .EQUAL)) hcs',
            show Node.app (.kind .EQUAL) #[cs[0], cs[1]] = Node.eqNode cs[0] cs[1] from rfl,
            smt_eq, evalEq, h1, h2]
          simp [BVLogicalExpr.eval, BVPred.eval_bin, __smtx_model_eval_eq, native_veq,
            BitVec.toNat_inj, Bool.beq_eq_decide_eq]
        · have ht : (Node.app (.kind .BITVECTOR_ULT) cs).toSmt = .bvult cs[0].toSmt cs[1].toSmt := by
            rw [congrArg (Node.app (.kind .BITVECTOR_ULT)) hcs']
            unfold Node.toSmt
            rw [Node.toEo_app]
            simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
            rfl
          rw [ht, __smtx_model_eval.eq_def]
          simp only [h1, h2]
          simp [BVLogicalExpr.eval, BVPred.eval_bin, __smtx_model_eval_bvult, __smtx_model_eval_bvugt,
            native_zlt, BitVec.ult]
        · have ht : (Node.app (.kind .BITVECTOR_SLT) cs).toSmt = .bvslt cs[0].toSmt cs[1].toSmt := by
            rw [congrArg (Node.app (.kind .BITVECTOR_SLT)) hcs']
            unfold Node.toSmt
            rw [Node.toEo_app]
            simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
            rfl
          rw [ht, __smtx_model_eval.eq_def]
          simp only [h1, h2, LogosFacts.eval_bv_slt]
          simp [Gate.eval, BitVec.slt_eq_ult, BitVec.msb_eq_getLsbD_last, bne]
    next => exact none_sound hs h
  next => exact none_sound hs h

private def CircuitInv (M : SmtModel) (inputs : Inputs) (s : Circuit) : Prop :=
  GateInv M inputs.terms s.aig s.nodes ∧
    BVExpr.Cache.Inv (assignment M inputs.terms) s.aig s.cache ∧ WordsInv M inputs s.words

private theorem emptyInv (M : SmtModel) (inputs : Inputs) : CircuitInv M inputs {} :=
  ⟨⟨Nat.zero_le _, fun _ h => by cases h⟩, BVExpr.Cache.Inv_empty _,
    fun _ _ h => by change (∅ : Words).get? _ = _ at h; simp at h⟩

private theorem extend_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) (s : Circuit)
    (h : CircuitInv M inputs s) (atom : Node) (r : Option Node) (next : Circuit)
    (he : extend s inputs atom = (r, next)) :
    (∀ link, r = some link → TrueIn M link.toEo) ∧ CircuitInv M inputs next := by
  obtain ⟨aig, cache, nodes0, words⟩ := s
  unfold extend at he
  obtain ⟨r', words', hp⟩ : ∃ r' words', predicate inputs words atom = (r', words') := ⟨_, _, rfl⟩
  obtain ⟨hw, hatom⟩ := predicate_sound hM inputs atom _ _ _ h.2.2 hp
  cases r' with
  | none =>
    simp only [hp, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨fun _ h => (by cases h), h.1, h.2.1, hw⟩
  | some expr =>
    simp only [hp] at he
    let blasted := expr.bitblastWithCache aig cache
    let entry := blasted.result.val
    let nodes := addGates inputs.terms entry.aig (entry.aig.decls.size - nodes0.size) nodes0
    change ((nodes[entry.ref.gate]?.map fun n => Node.eqNode atom (invert n entry.ref.invert)),
      ({ aig := entry.aig, cache := blasted.cache, nodes := nodes, words := words' } : Circuit)) = (r, next) at he
    have hle : nodes0.size ≤ entry.aig.decls.size := h.1.1.trans blasted.result.property
    have hprefix : GateInv M inputs.terms entry.aig nodes0 := by
      refine ⟨hle, fun i hi hg => ?_⟩
      have hi' : i < aig.decls.size := Nat.lt_of_lt_of_le hi h.1.1
      have hd := BVLogicalExpr.bitblastWithCache.go_denote_mem_prefix
        (expr := expr) (inv := false) (assign := (assignment M inputs.terms).toAIGAssignment)
        aig cache hi'
      simp only [AIG.denote, Bool.xor_false] at hd
      exact (h.1.2 i hi hi').trans (congrArg SmtValue.Boolean hd.symm)
    have ⟨hn, hlen⟩ := appendGates_sound hM inputs.terms entry.aig
      (entry.aig.decls.size - nodes0.size) nodes0 hprefix (by omega)
    have hsize : nodes.size = entry.aig.decls.size := by
      change nodes.size = nodes0.size + (entry.aig.decls.size - nodes0.size) at hlen
      omega
    have hi : entry.ref.gate < nodes.size := by rw [hsize]; exact entry.ref.hgate
    rw [getElem?_pos nodes entry.ref.gate hi] at he
    simp only [Option.map_some, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨?_, hn, BVLogicalExpr.bitblastWithCache.go_Inv_of_Inv expr _ _ _ h.2.1, hw⟩
    intro link hl
    cases hl
    have hlink := evalInvert (hn.2 entry.ref.gate hi entry.ref.hgate) entry.ref.invert
    have hout := BVLogicalExpr.bitblastWithCache.go_eval_eq_eval expr _ _ _ h.2.1
    have hatom := hatom expr rfl
    change __smtx_model_eval M (Node.eqNode atom (invert nodes[entry.ref.gate] entry.ref.invert)).toSmt =
      .Boolean true
    rw [smt_eq, evalEq, hatom, hlink]
    change (AIG.denote.go entry.ref.gate entry.aig.decls (assignment M inputs.terms).toAIGAssignment
      entry.ref.hgate entry.aig.hdag ^^ entry.ref.invert) = _ at hout
    rw [hout]
    simp [__smtx_model_eval_eq, native_veq]

private theorem replayFrom_sound {M : SmtModel} (hM : model_wf M) (inputs : Inputs) :
    ∀ (atoms : List Node) (s : Circuit), CircuitInv M inputs s →
      ∀ n, some n ∈ replayFrom inputs s atoms → TrueIn M n.toEo
  | [], _, _, _, h => by simp [replayFrom] at h
  | atom :: atoms, s, h, n, hm => by
    simp only [replayFrom] at hm
    obtain ⟨hl, hn⟩ := extend_sound hM inputs s h atom _ _ rfl
    rcases List.mem_cons.1 hm with he | hm
    · exact hl n he.symm
    · exact replayFrom_sound hM inputs atoms _ hn n hm

theorem replay_sound {M : SmtModel} (hM : model_wf M) (terms atoms : Array Node) (n : Node)
    (h : some n ∈ replay terms atoms) : TrueIn M n.toEo := by
  apply replayFrom_sound hM (Inputs.ofTerms terms) atoms.toList {} (emptyInv M _) n
  simpa [replay] using h

end Telos.Solver.Bv.BitBlast
