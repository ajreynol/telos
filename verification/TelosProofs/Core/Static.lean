import TelosProofs.Core.ArithNorm
import TelosProofs.Core.Template
import TelosProofs.Core.AciConcat
import TelosProofs.Core.LenConcat
import TelosProofs.Core.ReIncl
import TelosProofs.Core.EvalConst
import TelosProofs.Core.ArithRed

/-!
# Statically justified steps are CPC steps

`StaticProc.provesEq`: under its side condition, the commands a static step
stands for are accepted by Logos's checker (`Telos/Core/Static.lean`). One
case per procedure; `Certified.equiv` uses it for every `Certified.static` step.
-/

namespace Telos

open Eo Smtm SmtEval Node Template in
/-- **A purification step is a CPC step**: `skolem_intro` gives
`(= (@purify n) n)`, and `symm` turns it around. -/
theorem purify_provesEq [LogosFacts] {n m : Node} (h : m = mkPurifySkolem n ∧ n.smtTypeF ≠ .None) :
    ProvesEq (StaticProc.purifyCmds m) n m := by
  obtain ⟨rfl, hT⟩ := h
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
/-- A step that proves the formula `L` from the empty state, then `true_intro` and
`symm`: `L` as a rewrite of `true`. -/
theorem provesEq_lemma [LogosFacts] {r : CRule} {args : CArgList} {L : Node}
    (hT : cmdTranslationOk (.step r args .nil))
    (hstep : __eo_cmd_step_proven CState.nil r args .nil = L.toEo)
    (hty : L.smtType = SmtType.Bool) :
    ProvesEq (StaticProc.lemmaCmds (.step r args .nil)) mkTrue L := by
  have hL : L.toEo ≠ .Stuck := toEo_ne_stuck (by rw [smtTypeF_eq, hty]; simp)
  have hty1 : __smtx_typeof (__eo_to_smt L.toEo) = SmtType.Bool := hty
  have htyt : mkTrue.smtType = SmtType.Bool := smtType_bool true
  have hT0 : mkTrue.toEo = Term.Boolean true := by
    rw [mkTrue, Node.toEo]; rfl
  have hty2 : __smtx_typeof (__eo_to_smt (eqFormula L mkTrue)) = SmtType.Bool := by
    rw [typeof_eqFormula, hty, htyt]; rfl
  have hty3 : __smtx_typeof (__eo_to_smt (eqFormula mkTrue L)) = SmtType.Bool := by
    rw [typeof_eqFormula, hty, htyt]; rfl
  have hrun : runFromEmpty (StaticProc.lemmaCmds (.step r args .nil)) =
      CState.cons (CStateObj.proven (eqFormula mkTrue L))
        (CState.cons (CStateObj.proven (eqFormula L mkTrue))
          (CState.cons (CStateObj.proven L.toEo) CState.nil)) := by
    show __eo_invoke_cmd_list CState.nil (.cons (.step r args .nil) _) = _
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [hstep, __eo_push_proven, is_bool_type_of hL hty1, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [show __eo_cmd_step_proven (CState.cons (CStateObj.proven L.toEo) CState.nil) CRule.true_intro .nil
        (.cons 0 .nil) = eqFormula L mkTrue by rw [eqFormula, eoApp2, hT0]; rfl]
    rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck L mkTrue) hty2, __eo_push_proven_check]
    rw [__eo_invoke_cmd_list, __eo_invoke_cmd_list, __eo_invoke_cmd] <;> try simp
    rw [show __eo_cmd_step_proven (CState.cons (CStateObj.proven (eqFormula L mkTrue))
        (CState.cons (CStateObj.proven L.toEo) CState.nil)) CRule.symm .nil
        (.cons 0 .nil) = eqFormula mkTrue L by rw [eqFormula, eqFormula, eoApp2, eoApp2, hT0]; rfl]
    rw [__eo_push_proven, is_bool_type_of (eqFormula_ne_stuck mkTrue L) hty3, __eo_push_proven_check]
  refine ⟨CmdListTranslationOk.cons _ _ hT (CmdListTranslationOk.cons _ _ rfl
    (CmdListTranslationOk.cons _ _ rfl CmdListTranslationOk.nil)), ?_, ?_⟩
  · rw [hrun]; rfl
  · rw [hrun]; rfl

open Eo Smtm SmtEval Node Template in
/-- **The purification lemma is a CPC step.** -/
theorem purifyLemma_provesEq [LogosFacts] {k n m : Node}
    (h : n = mkTrue ∧ m = eqNode (mkPurifySkolem k) k ∧ k.smtTypeF ≠ .None) :
    ProvesEq (StaticProc.cmds (.purifyLemma k) n m) n m := by
  obtain ⟨rfl, rfl, hT⟩ := h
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
    (h : n = mkTrue ∧ m = StaticProc.iteLemmaOf c t e ∧ (mkNode .ITE #[c, t, e]).smtTypeF ≠ .None) :
    ProvesEq (StaticProc.cmds (.iteLemma c t e) n m) n m := by
  obtain ⟨rfl, rfl, hT⟩ := h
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
    (h : n = mkTrue ∧ m = ArithRed.predOf t ∧ ArithRed.Ok t = true ∧ t.smtTypeF ≠ .None ∧
      m.smtTypeF = .Bool) :
    ProvesEq (StaticProc.cmds (.arithRed t) n m) n m := by
  obtain ⟨rfl, rfl, hok, ht, hb⟩ := h
  have hs : t.toEo ≠ .Stuck := toEo_ne_stuck ht
  refine provesEq_lemma ?_ ?_ ?_
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [termTy_toEo, ← smtTypeF_eq]; exact ht
  · show __eo_prog_arith_reduction t.toEo = _
    unfold __eo_prog_arith_reduction; split
    · rename_i h; exact absurd h hs
    · exact (ArithRedProof.predOf_toEo hok).symm
  · rw [← smtTypeF_eq]; exact hb

open Eo Smtm SmtEval Node ArithRedProof in
private theorem ubvRange_width [LogosFacts] {b : Node} {w : Nat}
    (hb : b.smtType = .BitVec w) : __bv_bitwidth (__eo_typeof b.toEo) = .Numeral (w : Int) := by
  have hbT : termTy b.toEo = .BitVec w := hb
  let width : Term := .Apply (.UOp .BitVec) (.Numeral (w : Int))
  have hwidth : __eo_to_smt_type width = .BitVec w := by
    simp [width, __eo_to_smt_type, native_zleq, SmtEval.native_zleq, native_ite, native_int_to_nat]
  have hEoTy : __eo_typeof b.toEo = width :=
    LogosFacts.eo_typeof_of_smt _ _ (by rw [← termTy, hbT]; simp)
      (by rw [hwidth]; simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        SmtEval.native_and]) (by rw [hwidth]; exact hbT)
  rw [hEoTy]; rfl

open Eo Smtm SmtEval Node ArithRedProof in
private theorem ubvRange_pow {w : Int} (h0 : 0 ≤ w) (hw : w < 4294967296) :
    __eo_pow (.Numeral 2) (.Numeral w) = .Numeral ((2 : Int) ^ w.toNat) := by
  simp [__eo_pow, native_and, native_zlt, native_zleq, h0, hw, native_ite, native_zexp_total,
    not_lt.mpr h0]

open Eo Smtm SmtEval Node ArithRedProof in
private theorem ubvRange_program [LogosFacts] {b : Node} {w : Nat}
    (hb : b.smtType = .BitVec w) (hw : w < 4294967296) :
    __eo_prog_ubv_to_int_range (mkNode .BITVECTOR_UBV_TO_INT #[b]).toEo =
      (StaticProc.ubvRangeOf b w).toEo := by
  have hNeg : __eo_is_neg (.Numeral (w : Int)) = .Boolean false := by
    simp [__eo_is_neg, native_zlt, SmtEval.native_zlt]
  have hPow : __eo_pow (.Numeral 2) (.Numeral (w : Int)) = .Numeral ((2 : Int) ^ w) := by
    rw [ubvRange_pow (Int.natCast_nonneg w) (Int.ofNat_lt.mpr hw), Int.toNat_natCast]
  rw [StaticProc.ubvRangeOf, toEo_and2, toEo_k2 (op := .leq) rfl, toEo_k2 (op := .lt) rfl,
    toEo_k1 (op := .ubv_to_int) rfl, toEo_cint, toEo_cint, __eo_prog_ubv_to_int_range.eq_1,
    ubvRange_width hb]
  simp only [show __eo_is_z (.Numeral (w : Int)) = .Boolean true from rfl, hNeg,
    __eo_ite, native_ite, native_teq, hPow]
  rfl

open Eo Smtm SmtEval Node ArithRedProof in
theorem ubvRange_provesEq [LogosFacts] {b n m : Node} {w : Nat}
    (h : (StaticProc.ubvRange b w).Ok n m) :
    ProvesEq (StaticProc.cmds (.ubvRange b w) n m) n m := by
  obtain ⟨rfl, rfl, hb, hw, hm⟩ := h
  rw [smtTypeF_eq] at hb
  refine provesEq_lemma (r := .ubv_to_int_range)
    (args := .cons (mkNode .BITVECTOR_UBV_TO_INT #[b]).toEo .nil) ?_ ?_ ?_
  · refine Telos.cmdTranslationOk_of_args ⟨?_, trivial⟩
    show termTy _ ≠ _
    rw [toEo_k1 (op := .ubv_to_int) rfl, termTyG_ubv_to_int, termTy_toEo, hb]
    simp [__smtx_typeof_bv_op_1_ret]
  · exact ubvRange_program hb hw
  · exact (smtTypeF_eq _).symm.trans hm

variable [LogosFacts] in
theorem StaticProc.provesEq : ∀ (p : StaticProc) (n m : Node), p.Ok n m → ProvesEq (p.cmds n m) n m
  | .arithNorm _, n, _, ⟨rfl, h⟩ => arithNorm_provesEq h
  | .arithRel _ _, _, _, h => arithRel_provesEq h
  | .template _ _ false, _, _, h => TRule.provesEq h
  | .template _ _ true, _, _, h => TRule.provesEq_rev h
  | .aci, _, _, h => aci_provesEq h
  | .aciConcat, _, _, h => aciConcat_provesEq h
  | .lenConcat _ _ _, _, _, h => lenConcat_provesEq h
  | .reIncl _ _ _, _, _, h => reIncl_provesEq h
  | .evalConst, _, _, h => EvalConstProof.evalConst_provesEq h
  | .purify, _, _, h => purify_provesEq h
  | .iteLemma _ _ _, _, _, h => iteLemma_provesEq h
  | .purifyLemma _, _, _, h => purifyLemma_provesEq h
  | .arithRed _, _, _, h => arithRed_provesEq h
  | .ubvRange _ _, _, _, h => ubvRange_provesEq h

end Telos
