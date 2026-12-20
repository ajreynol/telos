import TelosProofs.Core.Theory.Strings.ConcatEq
import TelosProofs.Core.Theory.Strings.Overlap

/-! The conclusions of the string solver's membership and propagation
inferences agree with CPC, including the order of the premises. -/

open Eo Smtm SmtEval

namespace Telos.StringsInference

open Node Template AciProof ConcatEq

theorem unit_provesEq [LogosFacts] {x y n m : Node} (h : (StaticProc.seqUnitInj x y).Ok n m) :
    ProvesEq ((StaticProc.seqUnitInj x y).cmds n m) n m := by
  obtain ⟨rfl, rfl, hp, hcl, hc⟩ := h
  have hp := checkedBool_sound hp
  have hc := checkedBool_sound hc
  refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hp hcl ?_ hc
  show __eo_prog_string_seq_unit_inj (Proof.pf (unitEq x y).toEo) = _
  have he : ∀ a, (mkNode .SEQ_UNIT #[a]).toEo = .Apply (.UOp .seq_unit) a.toEo :=
    fun a => toEo_spine1 rfl a
  rw [unitEq, ScopedLemma.eq_toEo, he, he, __eo_prog_string_seq_unit_inj.eq_1, ScopedLemma.eq_toEo]

private theorem mem_eo (x r : Node) :
    (mem x r).toEo = .Apply (.Apply (.UOp .str_in_re) x.toEo) r.toEo := toEo_spine2 rfl _ _

theorem inter_provesEq [LogosFacts] {x r s n m : Node} (h : (StaticProc.reInter x r s).Ok n m) :
    ProvesEq ((StaticProc.reInter x r s).cmds n m) n m := by
  obtain ⟨rfl, rfl, hx, hp, hq, hc, hpc, hqc⟩ := h
  have hx : x.smtTypeF = .Seq .Char := checked_smtTypeF hx
  have hp := checkedBool_sound hp
  have hq := checkedBool_sound hq
  have hc := checkedBool_sound hc
  refine provesEq_scoped2 (cmdTranslationOk_of_args ⟨⟩) hp hpc hq hqc ?_ hc
  show __eo_prog_re_inter (Proof.pf (mem x r).toEo) (Proof.pf (mem x s).toEo) = _
  have hxs := ScopedLemma.neStuck (a := x) (by rw [hx]; simp)
  rw [mem_eo, mem_eo, __eo_prog_re_inter.eq_1, ScopedLemma.eqSelf hxs, requires_true, inter, mem_eo]
  rw [mkNode, toEo_chain_const (op := .re_inter) (e := .UOp .re_all) rfl (by simp)]
  rfl

theorem concat_provesEq [LogosFacts] {x r y s n m : Node} (h : (StaticProc.reConcat x r y s).Ok n m) :
    ProvesEq ((StaticProc.reConcat x r y s).cmds n m) n m := by
  obtain ⟨rfl, rfl, hx, hp, hq, hc, hpc, hqc⟩ := h
  have hx : x.smtType = .Seq .Char := checkedType_sound hx
  have hp := checkedBool_sound hp
  have hq := checkedBool_sound hq
  have hc := checkedBool_sound hc
  refine provesEq_scoped2 (cmdTranslationOk_of_args ⟨⟩) hp hpc hq hqc ?_ hc
  show __eo_prog_re_concat (Proof.pf (__eo_mk_premise_list (.UOp .and) (.cons 1 (.cons 0 .nil))
    (.cons (.assume_push (mem y s).toEo) (.cons (.assume_push (mem x r).toEo) .nil)))) = _
  rw [mem_eo, mem_eo, concat, mem_eo]
  have he : (mkNode .STRING_CONCAT #[x, y]).toEo =
      .Apply (.Apply (.UOp .str_concat) x.toEo) (.Apply (.Apply (.UOp .str_concat) y.toEo) (.String [])) := by
    simp [mkNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, eoRightAssocNil,
      eoApp2, Nil.eval, typedNil, show __smtx_typeof (__eo_to_smt x.toEo) = .Seq .Char from hx, typedNilOfType]
  rw [he, mkNode, toEo_chain_const (op := .re_concat) (e := .Apply (.UOp .str_to_re) (.String [])) rfl (by simp)]
  rfl

theorem lprop_provesEq [LogosFacts] {rev : Bool} {t s a b N n m : Node}
    (h : (StaticProc.concatLprop rev t s a b N).Ok n m) :
    ProvesEq ((StaticProc.concatLprop rev t s a b N).cmds n m) n m := by
  obtain ⟨rfl, rfl, ha, hb, hn, hk, hp, hq, hc, hpc, hqc⟩ := h
  obtain ⟨hn, hnt, same⟩ := nilFor_sound hn
  have hk := same _ hk
  have hp := checkedBool_sound hp
  have hq := checkedBool_sound hq
  have hc := checkedBool_sound hc
  have hrev : termTy (.Boolean rev) ≠ .None := by rw [termTy_boolean]; simp
  refine provesEq_scoped2 (cmdTranslationOk_of_args ⟨hrev, trivial⟩) hp hpc hq hqc ?_ hc
  show __eo_prog_concat_lprop (.Boolean rev) (Proof.pf (hyp t s).toEo) (Proof.pf (longer a b).toEo) = _
  have hEq : __smtx_typeof_eq t.smtType s.smtType = .Bool := by
    rw [← typeof_eqFormula, ← toEo_eq]; exact hp
  obtain ⟨ht0, hts⟩ := typeof_eq_inv' hEq
  have F := nilFacts hn hnt
  have haT : termTy a.toEo = t.smtType := head_ty ha ht0
  have hbT : termTy b.toEo = t.smtType := (head_ty hb (hts ▸ ht0)).trans hts.symm
  have haS : a.toEo ≠ .Stuck := ne_of_ty (by rw [haT]; exact ht0)
  have hbS : b.toEo ≠ .Stuck := ne_of_ty (by rw [hbT]; exact ht0)
  have hKS : (splitRest rev a b).toEo ≠ .Stuck := ne_of_ty (by rw [termTy_toEo, hk]; exact ht0)
  have hNS : typedNilOfType .str_concat t.smtType ≠ .Stuck := by
    rw [← F.toEo]; exact ne_of_ty (by rw [termTy_toEo, hnt]; exact ht0)
  have hk' : termTy (splitRest rev a b).toEo = t.smtType := hk
  rw [hyp, ScopedLemma.eq_toEo, longer, gt_toEo, StringsReduce.mkLen, StringsReduce.mkLen,
    len_toEo', len_toEo', __eo_prog_concat_lprop.eq_2 _ _ _ _ _ (by simp),
    head_spec ha ht0, head_spec hb (hts ▸ ht0), QuantBinderProof.requires_self haS,
    QuantBinderProof.requires_self hbS, splitRest_toEo rev haS hbS, F.nil _ hk', F.nil _ hbT, F.empty _ hk']
  rw [lprop, and3_toEo', ScopedLemma.eq_toEo, ScopedLemma.not_toEo, ScopedLemma.eq_toEo,
    gt_toEo, StringsReduce.mkLen, len_toEo', StringsReduce.intConst, ScopedLemma.const_int_toEo, withRest, F.toEo]
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte, eo_ite_false]
    rw [pair_toEo F hbT hk']
    simp (disch := simp [haS, hbS, hKS, hNS]) only [mk_apply]
  · simp only [↓reduceIte, eo_ite_true]
    rw [pair_toEo F hk' hbT]
    simp (disch := simp [haS, hbS, hKS, hNS]) only [mk_apply]

private theorem second_spec [LogosFacts] {rev : Bool} {t a : Node}
    (h : second? rev t = some a) (ht : t.smtType = .Seq .Char) :
    __eo_list_nth (.UOp .str_concat)
      (__eo_ite (.Boolean rev)
        (__eo_list_rev (.UOp .str_concat) (__eo_list_singleton_intro (.UOp .str_concat) t.toEo))
        (__eo_list_singleton_intro (.UOp .str_concat) t.toEo)) (.Numeral 1) = a.toEo := by
  unfold second? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hxs, h⟩ := h
  obtain ⟨hi, -⟩ := ConcatEq.intro strNil hxs rfl ht (ne_of_ty (by rw [termTy_toEo, ht]; simp))
  rw [hi, ite_rev strNil.list]
  cases hl : revIf rev xs with
  | nil => rw [hl] at h; cases h
  | cons b l =>
    rw [hl] at h
    cases l with
    | nil => cases h
    | cons c cs =>
      obtain rfl := Option.some.inj (show some c = some a from h)
      rw [List.map_cons, List.map_cons, __eo_list_nth, is_list strNil.list _, requires_true,
        chain_cons, chain_cons]
      rfl

private theorem cutLast {w : List Nat} (h : 2 ≤ w.length) :
    __eo_extract (.String w) (.Numeral 0) (__eo_add (__eo_len (.String w)) (.Numeral (-2))) =
      .String (w.take (w.length - 1)) := by
  change Term.String (native_str_substr w 0 (((w.length : Int) + (-2)) + -0 + 1)) = _
  have hs : ((w.length : Int) + (-2)) + -0 + 1 = (w.length : Int) - 1 := by omega
  rw [hs]
  simp [native_str_substr, native_str_len, show ¬ (w.length : Int) - 1 ≤ 0 by omega,
    show w ≠ [] by intro hw; simp [hw] at h]

private theorem cutFirst {w : List Nat} (h : 2 ≤ w.length) :
    __eo_extract (.String w) (.Numeral 1) (__eo_len (.String w)) = .String (w.drop 1) := by
  change Term.String (native_str_substr w 1 ((w.length : Int) + -1 + 1)) = _
  rw [show (w.length : Int) + -1 + 1 = (w.length : Int) by omega]
  simp [native_str_substr, native_str_len, show w ≠ [] by intro hw; simp [hw] at h,
    show ¬ (w.length : Int) ≤ 1 by omega]

private theorem overlapEval (rev : Bool) {w v : List Nat} (h : 2 ≤ w.length)
    (hw : w.length < 4294967296) (hv : v.length < 4294967296) :
    let f := fun z => __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) z)
    let x := f (__eo_ite (.Boolean rev)
      (__eo_extract (.String w) (.Numeral 0) (__eo_add (__eo_len (.String w)) (.Numeral (-2))))
      (__eo_extract (.String w) (.Numeral 1) (__eo_len (.String w))))
    let y := f (.String v)
    __eo_add (.Numeral 1) (__str_overlap_rec (__eo_ite (.Boolean rev) (__eo_list_rev (.UOp .str_concat) x) x)
      (__eo_ite (.Boolean rev) (__eo_list_rev (.UOp .str_concat) y) y)) = .Numeral (overlapLen rev w v) := by
  dsimp only
  cases rev
  · simp only [eo_ite_false]
    rw [cutFirst h, WordChain.flatten _ (by simp; omega), WordChain.flatten v (by omega), StrOverlap.offsetEval]
    simp [overlapLen, __eo_add, native_zplus]
  · simp only [eo_ite_true]
    rw [cutLast h, WordChain.flatten _ (by simp; omega), WordChain.flatten v (by omega),
      WordChain.rev, WordChain.rev, StrOverlap.offsetEval]
    simp [overlapLen, __eo_add, native_zplus]


private theorem strNilOfTerm [LogosFacts] {a : Term} (h : termTy a = .Seq .Char) :
    __eo_nil (.UOp .str_concat) (__eo_typeof a) = .String [] := by
  rw [typeof_str h]; rfl

theorem cprop_provesEq [LogosFacts] {rev : Bool} {t s u n m : Node} {w v : List Nat}
    (h : (StaticProc.concatCprop rev t s u w v).Ok n m) :
    ProvesEq ((StaticProc.concatCprop rev t s u w v).cmds n m) n m := by
  obtain ⟨rfl, rfl, hu, hv, hw, ht, h2, hw', hv', hp, hq, hc, hpc, hqc⟩ := h
  have ht : t.smtType = .Seq .Char := checkedType_sound ht
  have hp := checkedBool_sound hp
  have hq := checkedBool_sound hq
  have hc := checkedBool_sound hc
  have hrev : termTy (.Boolean rev) ≠ .None := by rw [termTy_boolean]; simp
  refine provesEq_scoped2 (cmdTranslationOk_of_args ⟨hrev, trivial⟩) hp hpc hq hqc ?_ hc
  show __eo_prog_concat_cprop (.Boolean rev) (Proof.pf (hyp t s).toEo) (Proof.pf (lenNonZero u).toEo) = _
  have hEq : __smtx_typeof_eq t.smtType s.smtType = .Bool := by
    rw [← typeof_eqFormula, ← toEo_eq]; exact hp
  obtain ⟨ht0, hts⟩ := typeof_eq_inv' hEq
  have huT : termTy u.toEo = .Seq .Char := (head_ty hu ht0).trans ht
  have huS := ne_of_ty (t := u.toEo) (by rw [huT]; simp)
  have he : ∀ a, (Node.const (.string a)).toEo = .String a := by intro a; rw [Node.toEo]; rfl
  have hwT : termTy (Term.String w) = .Seq .Char := by rw [← he, head_ty hw (hts ▸ ht0), ← hts, ht]
  rw [hyp, ScopedLemma.eq_toEo, lenNonZero_toEo, __eo_prog_concat_cprop.eq_2 _ _ _ _ (by simp),
    head_spec hu ht0, second_spec hv ht, head_spec hw (hts ▸ ht0), QuantBinderProof.requires_self huS,
    he, he, overlapEval rev h2 hw' hv']
  have hn : ∀ a, typedNil .str_concat a = typedNilOfType .str_concat (termTy a) := fun _ => rfl
  cases rev <;>
    simp (disch := simp [huS, termTy_str_substr, termTy_numeral, termTy_str_len, termTy_neg, termTy_purify,
      __smtx_typeof_arith_overload_op_2, __smtx_typeof_str_substr, __smtx_typeof_seq_op_1_ret,
      native_ite, native_Teq, hwT, huT])
      [cprop, StringsReduce.Reduce.substr, StringsReduce.Reduce.sub, StringsReduce.mkLen,
       StringsReduce.intConst, mkNode, eqNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo,
       Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, ScopedLemma.const_int_toEo, he, purify_toEo',
       eo_ite_true, eo_ite_false, mk_apply, strNilOfTerm, hn, termTy_str_substr, termTy_numeral,
       termTy_str_len, termTy_neg, termTy_purify, __smtx_typeof_str_substr, __smtx_typeof_seq_op_1_ret,
       __smtx_typeof_arith_overload_op_2, hwT, huT, typedNilOfType]

end Telos.StringsInference
