import TelosProofs.Core.ArithNorm
import TelosProofs.Core.Theory.Builtin.DistinctCheck
import TelosProofs.Core.Template
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Booleans.Absorb
import TelosProofs.Core.Theory.Quantifiers.Rewrite
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Strings.ListRewrite
import TelosProofs.Core.Theory.Strings.ReConcat
import TelosProofs.Core.Theory.Strings.ArithBounds
import TelosProofs.Core.Theory.Booleans.DeMorgan
import TelosProofs.Core.Theory.Datatypes.DtTester
import TelosProofs.Core.Theory.Datatypes.Rewrite
import TelosProofs.Core.Theory.Strings.ReIncl
import TelosProofs.Core.Theory.Strings.ReLoop
import TelosProofs.Core.Theory.Strings.ReSigma
import TelosProofs.Core.Theory.Strings.ReNullable
import TelosProofs.Core.Theory.Strings.ReEvalBoundary
import TelosProofs.Core.Theory.Strings.Overlap
import TelosProofs.Core.Theory.Strings.ReAtom
import TelosProofs.Core.Theory.Strings.ReComposite
import TelosProofs.Core.Theory.Strings.ReSearch
import TelosProofs.Core.Theory.Strings.ReReplaceAll
import TelosProofs.Core.Theory.Strings.ReConsume
import TelosProofs.Core.Theory.Strings.Multiset
import TelosProofs.Core.Theory.Strings.SeqMultiset
import TelosProofs.Core.Theory.Strings.SeqEval
import TelosProofs.Core.Native.EvalConst
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Theory.Arith.Mult
import TelosProofs.Core.Theory.Bv.BvConvert
import TelosProofs.Core.Theory.Bv.MulOverflow
import TelosProofs.Core.Theory.Arrays.Lemmas
import TelosProofs.Core.Theory.Sets.Eval
import TelosProofs.Core.Theory.Sets.Lemmas
import TelosProofs.Core.Theory.Quantifiers.Lemmas
import TelosProofs.Core.Theory.Strings.Ext
import TelosProofs.Core.Theory.Strings.ReUnfoldPos
import TelosProofs.Core.Theory.Strings.Lemmas
import TelosProofs.Core.Theory.Strings.Reduce
import TelosProofs.Core.Theory.Strings.Inference

/-!
# Statically justified steps are CPC steps

`StaticProc.provesEq`: under its side condition, the commands a static step
stands for are accepted by Logos's checker (`Telos/Core/Step/Static.lean`). One
case per procedure; `Certified.equiv` uses it for every `Certified.static` step.
-/

namespace Telos

open Eo Smtm SmtEval Node Template in
/-- **A purification step is a CPC step**: `skolem_intro` gives
`(= (@purify n) n)`, and `symm` turns it around. -/
theorem purify_provesEq [LogosFacts] {n m : Node} (h : m = mkPurifySkolem n ∧ n.checkedType.isSome = true) :
    ProvesEq (StaticProc.purifyCmds m) n m := by
  obtain ⟨rfl, hT⟩ := h
  have hT := Node.checked_ne_none hT
  rw [smtTypeF_eq] at hT
  have hk : (mkPurifySkolem n).toEo = Term.Apply (Term.UOp UserOp._at_purify) n.toEo := by
    rw [mkPurifySkolem, skolem_toEo]; rfl
  have hkT : (mkPurifySkolem n).smtType = n.smtType := smtType_purify n
  have hty : __smtx_typeof (__eo_to_smt (eqFormula (mkPurifySkolem n) n)) = SmtType.Bool := by
    rw [typeof_eqFormula, hkT]
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hT]
  refine provesEq_one_symm ?_ ?_ hty
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [termTy_toEo, hkT]; exact hT
  · show __eo_prog_skolem_intro (mkPurifySkolem n).toEo = _
    rw [hk, __eo_prog_skolem_intro, eqFormula, eoApp2, hk]

open Eo Smtm SmtEval Node Template in
/-- **The purification lemma is a CPC step.** -/
theorem purifyLemma_provesEq [LogosFacts] {k n m : Node}
    (h : n = mkTrue ∧ m = eqNode (mkPurifySkolem k) k ∧ k.checkedType.isSome = true) :
    ProvesEq (StaticProc.cmds (.purifyLemma k) n m) n m := by
  obtain ⟨rfl, rfl, hT⟩ := h
  have hT := Node.checked_ne_none hT
  rw [smtTypeF_eq] at hT
  have hk : (mkPurifySkolem k).toEo = Term.Apply (Term.UOp UserOp._at_purify) k.toEo := by
    rw [mkPurifySkolem, skolem_toEo]; rfl
  have hkT : (mkPurifySkolem k).smtType = k.smtType := smtType_purify k
  have hE : (eqNode (mkPurifySkolem k) k).toEo = eqFormula (mkPurifySkolem k) k :=
    toEo_spine2 rfl _ _
  refine provesEq_lemma ?_ ?_ ?_
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [termTy_toEo, hkT]; exact hT
  · show __eo_prog_skolem_intro (mkPurifySkolem k).toEo = _
    rw [hE, hk, __eo_prog_skolem_intro, eqFormula, eoApp2, hk]
  · show termTy (eqNode (mkPurifySkolem k) k).toEo = _
    rw [hE]
    show __smtx_typeof (__eo_to_smt (eqFormula _ _)) = _
    rw [typeof_eqFormula, hkT]
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hT]

open Eo Smtm SmtEval Node Template in
/-- **The `ite_eq` lemma is a CPC step.** -/
theorem iteLemma_provesEq [LogosFacts] {c t e n m : Node}
    (h : n = mkTrue ∧ m = StaticProc.iteLemmaOf c t e ∧ (mkNode .ITE #[c, t, e]).checkedType.isSome = true) :
    ProvesEq (StaticProc.cmds (.iteLemma c t e) n m) n m := by
  obtain ⟨rfl, rfl, hT⟩ := h
  have hT := Node.checked_ne_none hT
  rw [smtTypeF_eq] at hT
  have h3 : ∀ x y z : Node, (mkNode .ITE #[x, y, z]).toEo =
      Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) x.toEo) y.toEo) z.toEo := by
    intro x y z; rw [mkNode, Node.toEo_app]; simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
  have h2 : ∀ x y : Node, (eqNode x y).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.eq) x.toEo) y.toEo :=
    fun x y => toEo_spine2 rfl _ _
  set N := mkNode .ITE #[c, t, e] with hN
  have hNT : N.smtType = __smtx_typeof_ite c.smtType t.smtType e.smtType := by
    show termTy N.toEo = _
    rw [h3, termTy_ite, termTy_toEo, termTy_toEo, termTy_toEo]
  rw [hNT] at hT
  have hc : c.smtType = .Bool := by
    revert hT; unfold __smtx_typeof_ite; split <;> simp_all
  have hte : t.smtType = e.smtType ∧ t.smtType ≠ .None := by
    revert hT; rw [hc]; simp only [__smtx_typeof_ite, native_ite, native_Teq]
    by_cases h : t.smtType = e.smtType <;> simp [h]
  have hNt : N.smtType = t.smtType := by rw [hNT, hc, hte.1]; simp [__smtx_typeof_ite, native_ite, native_Teq]
  have heq : ∀ x : Node, x.smtType = t.smtType → (eqNode N x).smtType = .Bool := by
    intro x hx
    show termTy (eqNode N x).toEo = _
    rw [h2, termTy_eq, termTy_toEo, termTy_toEo, hNt, hx]
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hte.2]
  refine provesEq_lemma ?_ ?_ ?_
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [termTy_toEo, hNT, hc, hte.1]; simp [__smtx_typeof_ite, native_ite, native_Teq]; rw [← hte.1]; exact hte.2
  · show __eo_prog_ite_eq N.toEo = _
    rw [hN]
    simp only [StaticProc.iteLemmaOf, h3, h2]
    rw [__eo_prog_ite_eq]
  · show termTy (StaticProc.iteLemmaOf c t e).toEo = _
    rw [StaticProc.iteLemmaOf, h3, termTy_ite, termTy_toEo, termTy_toEo, termTy_toEo, hc,
      heq t rfl, heq e hte.1.symm]
    rfl

open Eo Smtm SmtEval Node Template in
/-- **The native conclusion of `arith_reduction` is a CPC step**
(`ArithRedProof.predOf_toEo`). -/
theorem arithRed_provesEq [LogosFacts] {t n m : Node}
    (h : n = mkTrue ∧ m = ArithRed.predOf t ∧ ArithRed.Ok t = true ∧ t.checkedType.isSome = true ∧
      m.checkedBool = true) :
    ProvesEq (StaticProc.cmds (.arithRed t) n m) n m := by
  obtain ⟨rfl, rfl, hok, ht, hb⟩ := h
  have ht := Node.checked_ne_none ht
  have hs : t.toEo ≠ .Stuck := toEo_ne_stuck ht
  refine provesEq_lemma ?_ ?_ ?_
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [termTy_toEo, ← smtTypeF_eq]; exact ht
  · show __eo_prog_arith_reduction t.toEo = _
    unfold __eo_prog_arith_reduction; split
    · rename_i h; exact absurd h hs
    · exact (ArithRedProof.predOf_toEo hok).symm
  · exact checkedBool_sound hb

open Eo Smtm SmtEval Node ArithRedProof in
private theorem ubvRange_program [LogosFacts] {b : Node} {w : Nat}
    (hb : b.smtType = .BitVec w) (hw : w < 4294967296) :
    __eo_prog_ubv_to_int_range (mkNode .BITVECTOR_UBV_TO_INT #[b]).toEo =
      (StaticProc.ubvRangeOf b w).toEo := by
  have hNeg : __eo_is_neg (.Numeral (w : Int)) = .Boolean false := by
    simp [__eo_is_neg, native_zlt, SmtEval.native_zlt]
  have hPow : __eo_pow (.Numeral 2) (.Numeral (w : Int)) = .Numeral ((2 : Int) ^ w) := by
    rw [BvConvertProof.powTwo (Int.natCast_nonneg w) (Int.ofNat_lt.mpr hw), Int.toNat_natCast]
  rw [StaticProc.ubvRangeOf, toEo_and2, toEo_k2 (op := .leq) rfl, toEo_k2 (op := .lt) rfl,
    toEo_k1 (op := .ubv_to_int) rfl, toEo_cint, toEo_cint, __eo_prog_ubv_to_int_range.eq_1,
    BvConvertProof.bitwidth hb]
  simp only [show __eo_is_z (.Numeral (w : Int)) = .Boolean true from rfl, hNeg,
    __eo_ite, native_ite, native_teq, hPow]
  rfl

open Eo Smtm SmtEval Node ArithRedProof in
theorem ubvRange_provesEq [LogosFacts] {b n m : Node} {w : Nat}
    (h : (StaticProc.ubvRange b w).Ok n m) :
    ProvesEq (StaticProc.cmds (.ubvRange b w) n m) n m := by
  obtain ⟨rfl, rfl, hb, hw, hm⟩ := h
  have hb := checkedWidth_sound hb
  rw [smtTypeF_eq] at hb
  refine provesEq_lemma (r := .ubv_to_int_range)
    (args := .cons (mkNode .BITVECTOR_UBV_TO_INT #[b]).toEo .nil) ?_ ?_ ?_
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [toEo_k1 (op := .ubv_to_int) rfl, termTyG_ubv_to_int, termTy_toEo, hb]
    simp [__smtx_typeof_bv_op_1_ret]
  · exact ubvRange_program hb hw
  · exact Node.checkedBool_sound hm

open Eo Smtm SmtEval Node Template ArithRedProof in
private theorem numeral_translation (i : Int) : eoHasSmtTranslation (.Numeral i) := by
  unfold eoHasSmtTranslation
  rw [EvalConstProof.typeof_numeral]
  simp

open Eo Smtm SmtEval Node Template ArithRedProof in
theorem sbvElim_provesEq [LogosFacts] {b n m : Node} {w : Nat}
    (h : (StaticProc.sbvElim b w).Ok n m) :
    ProvesEq (StaticProc.cmds (.sbvElim b w) n m) n m := by
  obtain ⟨rfl, rfl, hb, hw, hEq⟩ := h
  have hbT : b.smtType = .BitVec w := (smtTypeF_eq _).symm.trans (checkedWidth_sound hb)
  let n := mkNode .BITVECTOR_SBV_TO_INT #[b]
  let m := SbvElim.rhs b w
  let i : Node := .const (.integer ((w : Int) - 1))
  let z : Node := .const (.integer ((2 : Int) ^ w))
  let I := SbvElim.indexExpr b
  let Z := SbvElim.boundExpr b
  let B : Term := .Apply (.UOp ._at_bvsize) b.toEo
  have hi : i.toEo = .Numeral ((w : Int) - 1) := by simp [i, Node.toEo, Const.toEo]
  have hz : z.toEo = .Numeral ((2 : Int) ^ w) := by simp [z, Node.toEo, Const.toEo]
  have hI : I.toEo = .Apply (.Apply (.UOp .neg) B) (.Numeral 1) := by
    simp only [I, SbvElim.indexExpr, toEo_k2 (k := .SUB) (op := .neg) rfl,
      toEo_k1 (k := .BITVECTOR_SIZE) (op := ._at_bvsize) rfl, toEo_cint, B]
  have hZ : Z.toEo = .Apply (.UOp .int_pow2) B := by
    simp only [Z, SbvElim.boundExpr, toEo_k1 (k := .POW2) (op := .int_pow2) rfl,
      toEo_k1 (k := .BITVECTOR_SIZE) (op := ._at_bvsize) rfl, B]
  have hBT : termTy B = .Int := by
    rw [show B = .Apply (.UOp ._at_bvsize) b.toEo from rfl, termTy_bvsize, termTy_toEo, hbT]
    simp [__eo_to_smt_bv_size, native_zleq, native_nat_to_int, native_ite]
  have hIT : termTy I.toEo = .Int := by
    rw [hI, termTyG_neg, hBT]
    rfl
  have hZT : termTy Z.toEo = .Int := by
    rw [hZ, termTyG_int_pow2, hBT]
    rfl
  have hB : __run_evaluate B = .Numeral (w : Int) := BvConvertProof.bitwidth hbT
  have hEvalI : __run_evaluate I.toEo = i.toEo := by
    rw [hI, __run_evaluate, hB, EvalConstProof.run_numeral, hi]
    rfl
  have hEvalZ : __run_evaluate Z.toEo = z.toEo := by
    rw [hZ, __run_evaluate, hB]
    have hp := BvConvertProof.powTwo (Int.natCast_nonneg w) (Int.ofNat_lt.mpr hw)
    simp [__eo_is_z, __eo_is_z_internal, __eo_is_neg, native_zlt, native_and, native_not,
      not_lt.mpr (Int.natCast_nonneg w), decide_false, __eo_ite, native_ite, native_teq, hp,
      Int.toNat_natCast, hz]
  have hEqT : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact Node.checkedBool_sound hEq
  have eqInt {a d : Node} (ha : termTy a.toEo = .Int) (hd : termTy d.toEo = .Int) :
      HasBoolType (eqFormula a d) := by
    unfold HasBoolType
    rw [typeof_eqFormula, ← termTy_toEo a, ← termTy_toEo d, ha, hd]
    rfl
  have hIi := eqInt hIT (smtType_int ((w : Int) - 1))
  have hiI := eqInt (smtType_int ((w : Int) - 1)) hIT
  have hZz := eqInt hZT (smtType_int ((2 : Int) ^ w))
  have hzZ := eqInt (smtType_int ((2 : Int) ^ w)) hZT
  have evalStep {a d : Node} (h : __run_evaluate a.toEo = d.toEo)
      (ha : termTy a.toEo = .Int) (hd : termTy d.toEo = .Int) :
      __eo_prog_evaluate a.toEo = eqFormula a d := by
    have hn : ∀ x : Node, termTy x.toEo = .Int → x.toEo ≠ .Stuck := fun x hx =>
      toEo_ne_stuck (by rw [smtTypeF_eq, ← termTy_toEo, hx]; simp)
    unfold __eo_prog_evaluate
    split
    next e => exact absurd e (hn a ha)
    next => rw [h, eqFormula, eoApp2]; simp [__eo_mk_apply, hn d hd]
  let args : CArgList := .cons b.toEo (.cons (.Numeral ((w : Int) - 1)) (.cons (.Numeral (2 ^ w)) .nil))
  let sI : CState := .cons (.proven (eqFormula I i)) .nil
  let si : CState := .cons (.proven (eqFormula i I)) sI
  let sZ : CState := .cons (.proven (eqFormula Z z)) si
  let sz : CState := .cons (.proven (eqFormula z Z)) sZ
  have hprog : __eo_cmd_step_proven sz .uf_sbv_to_int_elim args (.cons 2 (.cons 0 .nil)) =
      eqFormula n m := by
    have hbN : b.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hbT]; simp)
    change __eo_prog_uf_sbv_to_int_elim b.toEo (.Numeral ((w : Int) - 1)) (.Numeral (2 ^ w))
      (.pf (eqFormula i I)) (.pf (eqFormula z Z)) = _
    rw [eqFormula, eqFormula, eoApp2, eoApp2, hI, hZ, hi, hz]
    rw [__eo_prog_uf_sbv_to_int_elim.eq_4 _ _ _ _ _ _ _ hbN (by simp) (by simp),
      __eo_eq.eq_3 _ _ hbN hbN]
    simp only [__eo_eq, native_teq, decide_true, __eo_and, native_and,
      __eo_requires, native_not, native_ite]
    rw [eqFormula, eoApp2]
    dsimp only [n, m, SbvElim.rhs]
    rw [toEo_k1 (op := .sbv_to_int) rfl, toEo_k3 (op := .ite) rfl, toEo_eqN, toEo_k1 (op := .ubv_to_int) rfl,
      toEo_k2 (op := .neg) rfl, toEo_cint]
    simp [mkIndexedNode, Node.toEo_app, Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts,
      toEo_cint, toEo_k1 (k := .BITVECTOR_UBV_TO_INT) (op := .ubv_to_int) rfl]
  have hRun : runFromEmpty (SbvElim.cmds b w) = .cons (.proven (eqFormula n m)) sz := by
    show __eo_invoke_cmd_list .nil _ = _
    unfold SbvElim.cmds
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven (__eo_prog_evaluate I.toEo) .nil) _ = _
    rw [evalStep hEvalI hIT (smtType_int _), __eo_push_proven,
      is_bool_type_of (eqFormula_ne_stuck _ _) hIi, __eo_push_proven_check]
    change __eo_invoke_cmd_list sI _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven (eqFormula i I) sI) _ = _
    rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck _ _) hiI, __eo_push_proven_check]
    change __eo_invoke_cmd_list si _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven (__eo_prog_evaluate Z.toEo) si) _ = _
    rw [evalStep hEvalZ hZT (smtType_int _), __eo_push_proven,
      is_bool_type_of (eqFormula_ne_stuck _ _) hZz, __eo_push_proven_check]
    change __eo_invoke_cmd_list sZ _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven (eqFormula z Z) sZ) _ = _
    rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck _ _) hzZ, __eo_push_proven_check]
    change __eo_invoke_cmd_list sz _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven
      (__eo_cmd_step_proven sz .uf_sbv_to_int_elim args (.cons 2 (.cons 0 .nil))) sz) .nil = _
    rw [hprog, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck _ _) hEqT, __eo_push_proven_check]
    all_goals first | rfl | simp [sz, sZ, si, sI]
  change ProvesEq (SbvElim.cmds b w) n m
  refine ⟨?_, ?_, ?_⟩
  · have translation {t : Term} {T : SmtType} (ht : termTy t = T) (hn : T ≠ .None) :
        eoHasSmtTranslation t := by
      show termTy t ≠ .None
      rw [ht]
      exact hn
    exact .cons _ _ (Telos.cmdTranslationOk_of_args ⟨translation hIT (by simp), trivial⟩) (.cons _ _ rfl
      (.cons _ _ (Telos.cmdTranslationOk_of_args ⟨translation hZT (by simp), trivial⟩) (.cons _ _ rfl
        (.cons _ _ (Telos.cmdTranslationOk_of_args ⟨translation hbT (by simp),
          numeral_translation _, numeral_translation _, trivial⟩) .nil))))
  · rw [hRun]; rfl
  · rw [hRun]; rfl

open Eo Smtm SmtEval Node Template ArithRedProof in
theorem ubvGeq_provesEq [LogosFacts] {b n m : Node} {c : Int} {w : Nat}
    (h : (StaticProc.ubvGeq b c w).Ok n m) :
    ProvesEq (StaticProc.cmds (.ubvGeq b c w) n m) n m := by
  obtain ⟨rfl, rfl, hb, hEq⟩ := h
  have hbT : b.smtType = .BitVec w := (smtTypeF_eq _).symm.trans (checkedWidth_sound hb)
  have hbN : b.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hbT]; simp)
  let n := UbvGeq.lhs b c
  let m := UbvGeq.rhs b c w
  let B := mkNode .BITVECTOR_SIZE #[b]
  let W : Node := .const (.integer w)
  have hB : B.toEo = .Apply (.UOp ._at_bvsize) b.toEo := toEo_k1 rfl b
  have hW : W.toEo = .Numeral (w : Int) := toEo_cint _
  have hBT : termTy B.toEo = .Int := by
    rw [hB, termTy_bvsize, termTy_toEo, hbT]
    simp [__eo_to_smt_bv_size, native_zleq, native_nat_to_int, native_ite]
  have hBW : HasBoolType (eqFormula B W) := by
    unfold HasBoolType
    rw [typeof_eqFormula, ← termTy_toEo B, hBT, show W.smtType = .Int from smtType_int _]
    rfl
  have hWB : HasBoolType (eqFormula W B) := by
    unfold HasBoolType
    rw [typeof_eqFormula, ← termTy_toEo B, hBT, show W.smtType = .Int from smtType_int _]
    rfl
  have hEqT : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact Node.checkedBool_sound hEq
  have hEval : __eo_prog_evaluate B.toEo = eqFormula B W := by
    rw [eqFormula, eoApp2, hB, hW]
    show __eo_mk_apply _ (__run_evaluate _) = _
    rw [show __run_evaluate (.Apply (.UOp ._at_bvsize) b.toEo) = .Numeral (w : Int)
      from BvConvertProof.bitwidth hbT]
    rfl
  let s₁ : CState := .cons (.proven (eqFormula B W)) .nil
  let s₂ : CState := .cons (.proven (eqFormula W B)) s₁
  let args : CArgList := .cons b.toEo (.cons (.Numeral c) (.cons (.Numeral w) .nil))
  have hprog : __eo_cmd_step_proven s₂ .uf_bv2nat_geq_elim args (.cons 0 .nil) = eqFormula n m := by
    change __eo_prog_uf_bv2nat_geq_elim b.toEo (.Numeral c) (.Numeral w) (.pf (eqFormula W B)) = _
    rw [eqFormula, eoApp2, hB, hW, __eo_prog_uf_bv2nat_geq_elim.eq_4 _ _ _ _ _ hbN (by simp) (by simp),
      __eo_eq.eq_3 _ _ hbN hbN]
    simp only [__eo_eq, native_teq, decide_true, __eo_and, native_and, __eo_requires, native_not, native_ite]
    rw [eqFormula, eoApp2]
    dsimp only [n, m, UbvGeq.lhs, UbvGeq.rhs]
    simp only [toEo_iteN, toEo_geq, toEo_lt, toEo_k1 (k := .BITVECTOR_UBV_TO_INT) (op := .ubv_to_int) rfl,
      toEo_k1 (k := .POW2) (op := .int_pow2) rfl, toEo_k2 (k := .BITVECTOR_UGE) (op := .bvuge) rfl,
      toEo_cint]
    simp [mkIndexedNode, Node.toEo_app, Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts,
      mkFalse, mkTrue, Node.toEo, Const.toEo]
  have hRun : runFromEmpty (UbvGeq.cmds b c w) = .cons (.proven (eqFormula n m)) s₂ := by
    show __eo_invoke_cmd_list .nil _ = _
    unfold UbvGeq.cmds
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven (__eo_prog_evaluate B.toEo) .nil) _ = _
    rw [hEval, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck _ _) hBW, __eo_push_proven_check]
    change __eo_invoke_cmd_list s₁ _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven (eqFormula W B) s₁) _ = _
    rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck _ _) hWB, __eo_push_proven_check]
    change __eo_invoke_cmd_list s₂ _ = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd]
    change __eo_invoke_cmd_list (__eo_push_proven
      (__eo_cmd_step_proven s₂ .uf_bv2nat_geq_elim args (.cons 0 .nil)) s₂) .nil = _
    rw [hprog, __eo_push_proven, is_bool_type_of (eqFormula_ne_stuck _ _) hEqT, __eo_push_proven_check]
    all_goals first | rfl | simp [s₂, s₁]
  change ProvesEq (UbvGeq.cmds b c w) n m
  have ht : eoHasSmtTranslation B.toEo := by
    show termTy B.toEo ≠ _
    rw [hBT]; simp
  have htb : eoHasSmtTranslation b.toEo := by
    show b.smtType ≠ _
    rw [hbT]; simp
  refine ⟨.cons _ _ (Telos.cmdTranslationOk_of_args ⟨ht, trivial⟩)
    (.cons _ _ rfl (.cons _ _ (Telos.cmdTranslationOk_of_args ⟨htb, ?_⟩) .nil)), ?_, ?_⟩
  · exact ⟨numeral_translation _, numeral_translation _, trivial⟩
  · rw [hRun]; rfl
  · rw [hRun]; rfl

section BvXor
open Eo Smtm SmtEval Node Template
variable [LogosFacts]

omit [LogosFacts] in
private theorem xorTerm (a b : Node) {w : Nat} (ha : a.smtType = .BitVec w) :
    (StaticProc.bvXor a b).toEo =
      eoApp2 .bvxor a.toEo (eoApp2 .bvxor b.toEo (.Binary w 0)) := by
  change __smtx_typeof (__eo_to_smt a.toEo) = .BitVec w at ha
  rw [StaticProc.bvXor, mkNode, Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil,
    typedNilOfType, eoRightAssocNil, eoApp2, ha]

omit [LogosFacts] in
private theorem bvWidthGuard {k : Int} (h : k < 4294967296) :
    native_zlt k 4294967296 = true := decide_eq_true h

private theorem xorNil {a : Node} {w : Nat} (ha : a.smtType = .BitVec w)
    (hw : w < 4294967296) : __eo_nil (.UOp .bvxor) (__eo_typeof a.toEo) = .Binary w 0 := by
  have hwidth := BvConvertProof.bitwidth ha
  generalize __eo_typeof a.toEo = ty at hwidth ⊢
  unfold __bv_bitwidth at hwidth
  split at hwidth
  · rename_i t
    subst t
    change __eo_to_bin (.Numeral (w : Int)) (.Numeral 0) = _
    have hnonneg : native_zleq 0 (w : Int) = true := decide_eq_true (Int.natCast_nonneg w)
    have hbound := bvWidthGuard (k := (w : Int)) (Int.ofNat_lt.mpr hw)
    rw [__eo_to_bin, hnonneg, hbound]
    change __eo_mk_binary (w : Int) 0 = _
    unfold __eo_mk_binary
    rw [hnonneg]
    change Term.Binary (w : Int) (0 % _) = _
    rw [Int.zero_emod]
  · cases hwidth

private theorem bvXorComm_provesEq {a b : Node} {w : Nat} {n m : Node}
    (h : (StaticProc.bvXorComm a b w).Ok n m) :
    ProvesEq ((StaticProc.bvXorComm a b w).cmds n m) n m := by
  obtain ⟨rfl, rfl, ha, hb, hw, he⟩ := h
  have ha := checkedWidth_sound ha
  have hb := checkedWidth_sound hb
  have he := checkedBool_sound he
  rw [smtTypeF_eq] at ha hb
  have hA := toEo_ne_stuck (a := a) (by rw [smtTypeF_eq, ha]; simp)
  have hB := toEo_ne_stuck (a := b) (by rw [smtTypeF_eq, hb]; simp)
  refine provesEq_one ?_ ?_ (by simpa only [Node.smtType, Node.toSmt, toEo_eq] using he)
  · exact cmdTranslationOk_of_args ⟨by change a.smtType ≠ _; simp [ha],
      by change b.smtType ≠ _; simp [hb], trivial⟩
  · change __eo_prog_bv_commutative_xor a.toEo b.toEo = _
    rw [eqFormula, xorTerm _ _ ha, xorTerm _ _ hb]
    unfold __eo_prog_bv_commutative_xor
    split <;> simp_all [xorNil ha hw, xorNil hb hw, __eo_mk_apply, eoApp2]

private theorem bvXorSolve_provesEq {a b c : Node} {w : Nat} {n m : Node}
    (h : (StaticProc.bvXorSolve a b c w).Ok n m) :
    ProvesEq ((StaticProc.bvXorSolve a b c w).cmds n m) n m := by
  obtain ⟨rfl, rfl, ha, hb, hc, hw, he⟩ := h
  have ha := checkedWidth_sound ha
  have hb := checkedWidth_sound hb
  have hc := checkedWidth_sound hc
  have he := checkedBool_sound he
  rw [smtTypeF_eq] at ha hb hc
  have hA := toEo_ne_stuck (a := a) (by rw [smtTypeF_eq, ha]; simp)
  have hB := toEo_ne_stuck (a := b) (by rw [smtTypeF_eq, hb]; simp)
  have hC := toEo_ne_stuck (a := c) (by rw [smtTypeF_eq, hc]; simp)
  refine provesEq_one_symm ?_ ?_ ?_
  · exact cmdTranslationOk_of_args ⟨by change a.smtType ≠ _; simp [ha],
      by change b.smtType ≠ _; simp [hb], by change c.smtType ≠ _; simp [hc], trivial⟩
  · change __eo_prog_bv_eq_xor_solve a.toEo b.toEo c.toEo = _
    simp only [eqFormula, StaticProc.bvXorEquation, toEo_eq, eqFormula, xorTerm _ _ ha,
      xorTerm _ _ hc, mkTrue, Node.toEo, Const.toEo]
    unfold __eo_prog_bv_eq_xor_solve
    split <;> simp_all [xorNil ha hw, xorNil hc hw, __eo_mk_apply, eoApp2]
  · rw [typeof_eqFormula]
    apply typeof_eq_comm
    simpa only [Node.smtType, Node.toSmt, toEo_eq, typeof_eqFormula] using he

end BvXor

open Eo Smtm SmtEval Node Template in
/-- **An arithmetic equality split is a CPC step**: `arith_eq_elim_int` (or
`_real`) of `a` and `b` is `(= (= a b) (and (>= a b) (<= a b)))`. -/
private theorem arithEqElim_provesEq [LogosFacts] {int : Bool} {a b n m : Node}
    (h : (StaticProc.arithEqElim int a b).Ok n m) :
    ProvesEq ((StaticProc.arithEqElim int a b).cmds n m) n m := by
  obtain ⟨rfl, rfl, ha, hb, he⟩ := h
  have ha := checked_ne_none ha
  have hb := checked_ne_none hb
  have he := checkedBool_sound he
  have hA := toEo_ne_stuck (a := a) ha
  have hB := toEo_ne_stuck (a := b) hb
  rw [smtTypeF_eq] at ha hb
  have hty := by simpa only [Node.smtType, Node.toSmt, toEo_eq] using he
  have hc : __eo_prog_arith_eq_elim_int a.toEo b.toEo =
      eqFormula (eqNode a b) (StaticProc.arithEqElimOf a b) := by
    rw [eqFormula, toEo_eq, StaticProc.arithEqElimOf, ArithRedProof.toEo_and2, toEo_geq,
      toEo_leq, eqFormula]
    unfold __eo_prog_arith_eq_elim_int
    split <;> simp_all [eoApp2]
  cases int
  · show ProvesEq (.cons (.step .arith_eq_elim_real (argListT [a.toEo, b.toEo]) .nil) .nil) _ _
    refine provesEq_one ?_ ?_ hty
    · exact cmdTranslationOk_of_args ⟨by change a.smtType ≠ _; exact ha,
        by change b.smtType ≠ _; exact hb, trivial⟩
    · change __eo_prog_arith_eq_elim_real a.toEo b.toEo = _
      rw [← hc]
      unfold __eo_prog_arith_eq_elim_real __eo_prog_arith_eq_elim_int
      split <;> simp_all
  · show ProvesEq (.cons (.step .arith_eq_elim_int (argListT [a.toEo, b.toEo]) .nil) .nil) _ _
    refine provesEq_one ?_ hc hty
    exact cmdTranslationOk_of_args ⟨by change a.smtType ≠ _; exact ha,
      by change b.smtType ≠ _; exact hb, trivial⟩

open Eo Node Template ScopedLemma in
theorem split_provesEq [LogosFacts] {x n m : Node} (h : (StaticProc.split x).Ok n m) :
    ProvesEq ((StaticProc.split x).cmds n m) n m := by
  obtain ⟨rfl, rfl, hx⟩ := h
  have hx := checked_bool hx
  have hs : x.toEo ≠ .Stuck := neStuck (by rw [hx]; simp)
  rw [smtTypeF_eq] at hx
  have ht : (orNode x (notNode x)).smtType = .Bool := by
    show termTy _ = _
    rw [orNode, or2_toEo, not_toEo, termTy_or, termTy_or, termTy_not, termTy_boolean, termTy_toEo, hx]
    rfl
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ ht
  · change x.smtType ≠ .None
    rw [hx]; simp
  · show __eo_prog_split _ = _
    rw [__eo_prog_split.eq_2 _ hs, orNode, or2_toEo, not_toEo]

open Eo Smtm SmtEval Node Template PolyNorm in
theorem arithPoly_provesEq [LogosFacts] {n m : Node} (h : StaticProc.arithPoly.Ok n m) :
    ProvesEq (StaticProc.arithPoly.cmds n m) n m := by
  obtain ⟨hs, hp⟩ := h
  obtain ⟨ht, heq⟩ := PolyNorm.sameArithSort_sound hs
  exact provesEq_one (cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, heq]; simp, trivial⟩)
    (prog_poly_norm_eq (polyEq_get_norm ht heq (.perm hp))) heq

open Eo Smtm Node Template in
private theorem seqEval_provesEq [LogosFacts] {n m : Node} (h : StaticProc.seqEval.Ok n m) :
    ProvesEq (StaticProc.seqEval.cmds n m) n m := by
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound h.2
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hb
  · rw [eoHasSmtTranslation, hb]; simp
  · have hm : m.smtTypeF ≠ .None := by
      rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at hb
      rw [smtTypeF_eq, ← hb.2]
      exact hb.1
    change __eo_prog_seq_eval_op (eqFormula n m) = _
    rw [eqFormula, eoApp2, __eo_prog_seq_eval_op, SeqEval.eval h.1,
      QuantBinderProof.requires_self (toEo_ne_stuck hm)]

open Eo Smtm Node Template in
private theorem reEqElim_provesEq [LogosFacts] {a b n m : Node}
    (h : (StaticProc.reEqElim a b).Ok n m) :
    ProvesEq ((StaticProc.reEqElim a b).cmds n m) n m := by
  obtain ⟨rfl, rfl, hc, ht⟩ := h
  have hb : HasBoolType (eqFormula (eqNode a b) (StaticProc.reEqElimOf a b)) := by
    rw [← toEo_eq]
    exact Node.checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hb
  · rw [eoHasSmtTranslation, hb]; simp
  · change __eo_prog_re_eq_elim (eqFormula _ _) = _
    have hclosed := QuantFreeVars.closed_substitute hc
    rw [toEo_eq, eqFormula, eoApp2] at hclosed
    have hforall (vs : Array Node) (body : Node) :
        (forallNode vs body).toEo = eoApp2 .forall (eoList (vs.toList.map Node.toEo)) body.toEo := by
      simp [forallNode, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo]
    simp only [StaticProc.reEqElimOf, eqFormula, toEo_eq, hforall,
      ArithRedProof.toEo_k2 (k := .STRING_IN_REGEXP) (op := .str_in_re) rfl, eoApp2,
      __eo_prog_re_eq_elim.eq_1, hclosed, AciProof.requires_true]
    simp only [mkBoundVar, List.map_cons, List.map_nil, eoList, Node.toEo, TypeNode.toEo]
    exact QuantBinderProof.requires_self (by simp) _

open Eo Smtm Node Template in
private theorem seqEmptyLen_provesEq [LogosFacts] {T : TypeNode} {n m : Node}
    (h : (StaticProc.seqEmptyLen T).Ok n m) :
    ProvesEq ((StaticProc.seqEmptyLen T).cmds n m) n m := by
  obtain ⟨rfl, rfl, ht⟩ := h
  have hb : HasBoolType (eqFormula (LenConcat.lenNode (.const (.emptySeq T))) (.const (.integer 0))) := by
    rw [← toEo_eq]
    exact Node.checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hb
  · rw [eoHasSmtTranslation, hb]; simp
  · change __eo_prog_seq_eval_op (eqFormula _ _) = _
    rw [eqFormula, LenConcat.toEo_len, Node.toEo, Node.toEo, Const.toEo, Const.toEo, TypeNode.toEo,
      eoApp2, __eo_prog_seq_eval_op, __seq_eval, __eo_list_singleton_intro]
    let e := Term.UOp1 .seq_empty (.Apply (.UOp .Seq) T.toEo)
    have hl : __eo_is_list (.UOp .str_concat) e = .Boolean true := rfl
    rw [hl, AciProof.eo_ite_true, __str_value_len.eq_3 _ (by simp) (by simp),
      show __eo_is_str e = .Boolean false from rfl, AciProof.eo_ite_false,
      show __is_seq_const e = .Boolean true from rfl, AciProof.requires_true, __eo_list_len, hl,
      AciProof.requires_true, show __eo_list_len_rec e = .Numeral 0 from rfl]
    rfl

variable [LogosFacts] in
theorem StaticProc.provesEq : ∀ (p : StaticProc) (n m : Node), p.Ok n m → ProvesEq (p.cmds n m) n m
  | .distinct _, _, _, h => DistinctCheck.provesEq h
  | .arithNorm _, n, _, ⟨rfl, h⟩ => arithNorm_provesEq h
  | .arithPoly, _, _, h => arithPoly_provesEq h
  | .arithRel _ _, _, _, h => arithRel_provesEq h
  | .template _ _ false, _, _, h => TRule.provesEq h
  | .template _ _ true, _, _, h => TRule.provesEq_rev h
  | .aci, _, _, h => aci_provesEq h
  | .absorb, _, _, h => absorb_provesEq h
  | .quantRewrite _, _, _, h => QuantRewrite.provesEq h
  | .dtRewrite _, _, _, h => DtRewrite.provesEq h
  | .lenConcat _ _ _, _, _, h => lenConcat_provesEq h
  | .revConcat _ _ _, _, _, h => RevConcat.provesEq h
  | .reSplit _ _ _ _ _, _, _, h => ReSplit.provesEq h
  | .reStarUnion _ _ _, _, _, h => ReStarUnion.provesEq h
  | .reConcatPair _ _ _, _, _, h => ReConcat.provesEq h
  | .arithString _, _, _, h => ArithBounds.provesEq h
  | .boolList _, _, _, h => BoolList.provesEq h
  | .deMorgan _ _ _ _, _, _, h => DeMorgan.provesEq h
  | .dtTester _ _ _ _ _, _, _, h => DtTester.provesEq h
  | .reEqElim _ _, _, _, h => reEqElim_provesEq h
  | .reIncl _ _ _, _, _, h => reIncl_provesEq h
  | .reLoop, _, _, h => ReLoop.provesEq h
  | .reSigma _, _, _, h => ReSigma.provesEq h
  | .reConcatStar, _, _, h => ReSigma.concatStar_provesEq h
  | .reNullable, _, _, h => ReNullable.provesEq h
  | .reEvalBoundary _, _, _, h => ReEvalBoundary.provesEq h
  | .strOverlap _, _, _, h => StrOverlap.provesEq h
  | .reAtom, _, _, h => ReAtom.provesEq h
  | .reComposite, _, _, h => ReComposite.provesEq h
  | .reIndexOf, _, _, h => ReSearch.indexProvesEq h
  | .reReplace, _, _, h => ReSearch.replaceProvesEq h
  | .reReplaceAll, _, _, h => ReReplaceAll.provesEq h
  | .reConsume, _, _, h => ReConsume.provesEq h
  | .strMultiset, _, _, h => StrMultiset.provesEq h
  | .seqMultiset, _, _, h => SeqMultiset.provesEq h
  | .seqEval, _, _, h => seqEval_provesEq h
  | .seqEmptyLen _, _, _, h => seqEmptyLen_provesEq h
  | .evalConst, _, _, h => EvalConstProof.evalConst_provesEq h
  | .evalConstRev, _, _, h => EvalConstProof.evalConstRev_provesEq h
  | .purify, _, _, h => purify_provesEq h
  | .iteLemma _ _ _, _, _, h => iteLemma_provesEq h
  | .purifyLemma _, _, _, h => purifyLemma_provesEq h
  | .arithRed _, _, _, h => arithRed_provesEq h
  | .arithMultBound .., _, _, h => ArithMult.bound_provesEq h
  | .arithMultTangent .., _, _, h => ArithMult.tangent_provesEq h
  | .ubvRange _ _, _, _, h => ubvRange_provesEq h
  | .sbvElim _ _, _, _, h => sbvElim_provesEq h
  | .ubvGeq _ _ _, _, _, h => ubvGeq_provesEq h
  | .bvConvert _ _ _, _, _, h => BvConvertProof.provesEq h
  | .bvMulOverflow .., _, _, h => MulOverflow.provesEq h
  | .bvXorComm _ _ _, _, _, h => bvXorComm_provesEq h
  | .bvXorSolve _ _ _ _, _, _, h => bvXorSolve_provesEq h
  | .arithEqElim _ _ _, _, _, h => arithEqElim_provesEq h
  | .arraysRow _ _ _ _ _, _, _, h => arraysRow_provesEq h
  | .arraysExt _ _, _, _, h => arraysExt_provesEq h
  | .arraysRow1 _ _ _, _, _, h => arraysRow1_provesEq h
  | .setsEmpty .., _, _, h => EmptySetRule.provesEq h
  | .setsEval, _, _, h => SetEval.provesEq h
  | .setsChooseMember _ _, _, _, h => SetsLemma.chooseMember_provesEq h
  | .setsExt _ _, _, _, h => SetsLemma.ext_provesEq h
  | .quantAlpha _ _, _, _, h => QuantLemma.alpha_provesEq h
  | .quantInstantiate _ _ _, _, _, h => QuantLemma.instantiate_provesEq h
  | .quantSkolemize _ _, _, _, h => QuantLemma.skolemize_provesEq h
  | .stringExt _ _ _, _, _, h => stringExt_provesEq h
  | .stringLengthPos _ _, _, _, h => StringsLemma.lengthPos_provesEq h
  | .stringCodeInj _ _, _, _, h => StringsLemma.codeInj_provesEq h
  | .stringEagerReduction _, _, _, h => StringsLemma.eager_provesEq h
  | .stringReduction _, _, _, h => StringsReduce.reduction_provesEq h
  | .reUnfoldPos _ _ _, _, _, h => ReUnfold.pos_provesEq h
  | .reUnfoldNeg _ _ _ _, _, _, h => ReUnfold.neg_provesEq h
  | .stringLengthNonEmpty _ _, _, _, h => StringsLemma.nonEmpty_provesEq h
  | .stringContains _ _, _, _, h => StringsReduce.contains_provesEq h
  | .stringDecompose _ _, _, _, h => StringsReduce.decompose_provesEq h
  | .seqUnitInj _ _, _, _, h => StringsInference.unit_provesEq h
  | .reInter _ _ _, _, _, h => StringsInference.inter_provesEq h
  | .reConcat _ _ _ _, _, _, h => StringsInference.concat_provesEq h
  | .concatLprop _ _ _ _ _ _, _, _, h => StringsInference.lprop_provesEq h
  | .concatCprop _ _ _ _ _ _, _, _, h => StringsInference.cprop_provesEq h
  | .concatEq _ _ _ _, _, _, h => ConcatEq.provesEq h
  | .concatUnify _ _ _ _ _, _, _, h => ConcatEq.unify_provesEq h
  | .concatCsplit _ _ _ _ _, _, _, h => ConcatEq.csplit_provesEq h
  | .concatSplit _ _ _ _ _ _, _, _, h => ConcatEq.split_provesEq h
  | .split _, _, _, h => split_provesEq h
  | .dtSplit _ _ _, _, _, h => DtTester.split_provesEq h

end Telos
