import Telos.Core.Theory.Strings.SubstrInclude
import TelosProofs.Core.Theory.Strings.ListRewrite
import TelosProofs.Core.Step.Lemma

/-! The two substring length bounds justify the corresponding CPC list rewrites. -/

open Eo Smtm SmtEval

namespace Telos.SubstrInclude

open Node Template LenConcat AciProof

private theorem types {c : SubstrInclude} (h : c.check = true) :
    (LenConcat.check c.first c.second c.rest = true ∧ c.start.smtType = .Int) ∧
      c.count.smtType = .Int := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨⟨h.1.1, checkedType_sound h.1.2⟩, checkedType_sound h.2⟩

private theorem geq_toEo (x y : Node) :
    (mkNode .GEQ #[x, y]).toEo = eoApp2 .geq x.toEo y.toEo :=
  toEo_spine2 rfl _ _

private theorem sum_toEo {i : Node} (hi : i.smtType = .Int) (k : Node) :
    (mkNode .ADD #[i, k]).toEo = eoApp2 .plus i.toEo (eoApp2 .plus k.toEo (.Numeral 0)) :=
  toEo_add hi

theorem premise_wellTyped {c : SubstrInclude} (h : c.check = true) : c.premise.WellTyped := by
  obtain ⟨⟨hc, hi⟩, hk⟩ := types h
  obtain ⟨_, _, ha, _⟩ := checkTyped_sound hc
  show termTy c.premise.toEo ≠ .None
  rw [premise]
  cases hr : c.rule with
  | within i =>
    rw [start, hr] at hi
    change i.smtType = .Int at hi
    rw [geq_toEo, sum_toEo hi, eoApp2, termTy_geq, eoApp2, termTy_plus, eoApp2, termTy_plus,
      termTy_numeral, termTy_toEo, termTy_toEo, termTy_toEo, ty_len ha, hi, hk]
    exact show SmtType.Bool ≠ .None by simp
  | takePrefix =>
    rw [geq_toEo, eoApp2, termTy_geq, termTy_toEo, termTy_toEo, hk, ty_len ha]
    exact show SmtType.Bool ≠ .None by simp

private theorem true_toEo : mkTrue.toEo = .Boolean true := by
  rw [mkTrue, Node.toEo]; rfl

private theorem zero_toEo : zero.toEo = .Numeral 0 := by
  rw [zero, Node.toEo]; rfl

private theorem substr_toEo (s i k : Node) :
    (mkNode .STRING_SUBSTR #[s, i, k]).toEo =
      .Apply (.Apply (.Apply (.UOp .str_substr) s.toEo) i.toEo) k.toEo :=
  ScopedLemma.toEo_spine3 rfl _ _ _

private theorem substr_type {s i k : Node} {E : SmtType}
    (hs : s.smtType = .Seq E) (hi : i.smtType = .Int) (hk : k.smtType = .Int) :
    (mkNode .STRING_SUBSTR #[s, i, k]).smtType = .Seq E := by
  rw [← termTy_toEo, substr_toEo, termTy_str_substr, termTy_toEo, termTy_toEo, termTy_toEo, hs, hi, hk]
  rfl

private theorem minus_toEo (x y : Node) :
    (mkNode .SUB #[x, y]).toEo = eoApp2 .neg x.toEo y.toEo :=
  toEo_spine2 rfl _ _

private theorem fromStep [LogosFacts] {c : SubstrInclude} {E : SmtType}
    (hp : c.premise.Equiv mkTrue) (hl : c.lhs.smtType = .Seq E) (hr : c.rhs.smtType = .Seq E)
    (r : CRule) (args : CArgList) (htr : cmdTranslationOk (.step r args (idxList 1)))
    (hstep : __eo_cmd_step_proven (provenState [eqFormula c.premise mkTrue]) r args (idxList 1) =
      eqFormula c.lhs c.rhs) : c.lhs.Equiv c.rhs := by
  have hvalid : ∀ p ∈ [eqFormula c.premise mkTrue], Valid p := by
    intro p hm
    rw [List.mem_singleton.mp hm]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff, hl, hr]
    exact ⟨by simp, rfl⟩
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htr (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

theorem equiv [LogosFacts] {c : SubstrInclude} (h : c.check = true) (hp : c.premise.Equiv mkTrue) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨⟨hc, hi⟩, hk⟩ := types h
  obtain ⟨E, N, ha, hn, hN, hb, hcs⟩ := checkTyped_sound hc
  let T := SmtType.Seq E
  have F := ConcatEq.nilFacts hn hN
  have hnil : termTy (typedNilOfType .str_concat T) = T := by
    rw [← F.toEo, termTy_toEo]; exact hN
  have hs : ∀ x ∈ c.second :: c.rest, x.smtType = .Seq E := List.forall_mem_cons.mpr ⟨hb, hcs⟩
  have hcat : (mkNode .STRING_CONCAT ⟨c.first :: c.second :: c.rest⟩).toEo =
      tail (c.first :: c.second :: c.rest) T := toEo_concat ha
  have hcatTy : (mkNode .STRING_CONCAT ⟨c.first :: c.second :: c.rest⟩).smtType = T := by
    rw [← termTy_toEo, hcat]
    exact tail_type_of_nil hnil (List.forall_mem_cons.mpr ⟨ha, hs⟩)
  have hl : c.lhs.smtType = T := substr_type hcatTy hi hk
  have haS := toEo_ne_stuck (a := c.first) (by simp [smtTypeF_eq, ha])
  have hkS := toEo_ne_stuck (a := c.count) (by simp [smtTypeF_eq, hk])
  cases hr : c.rule with
  | within i =>
    have hi' : i.smtType = .Int := by simpa only [start, hr] using hi
    have hiS := toEo_ne_stuck (a := i) (by simp [smtTypeF_eq, hi'])
    have ht := tail_type_of_nil hnil hs
    have hm : c.rhs.smtType = T := by
      rw [rhs, hr]
      exact substr_type ha hi' hk
    refine fromStep hp hl hm .str_substr_len_include
      (argListT [c.first.toEo, tail (c.second :: c.rest) T, i.toEo, c.count.toEo]) ?_ ?_
    · exact cmdTranslationOk_of_args ⟨show c.first.WellTyped by simp [WellTyped, ha],
        show termTy (tail (c.second :: c.rest) T) ≠ .None by rw [ht]; simp,
        show i.WellTyped by simp [WellTyped, hi'], show c.count.WellTyped by simp [WellTyped, hk], trivial⟩
    · show __eo_prog_str_substr_len_include _ _ _ _ (Proof.pf (eqFormula c.premise mkTrue)) = _
      rw [eqFormula, premise, hr, geq_toEo, toEo_len, sum_toEo hi', true_toEo]
      simp only [eoApp2]
      rw [__eo_prog_str_substr_len_include.eq_5 _ _ _ _ _ _ _ haS (tail_ne _) hiS hkS,
        eo_eq haS haS, eo_eq hiS hiS, eo_eq hkS hkS, decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl]
      change __eo_requires (.Boolean true) (.Boolean true) _ = _
      rw [AciProof.requires_true, eqFormula, lhs, start, rhs, hr, substr_toEo, hcat, substr_toEo]
      rfl
  | takePrefix =>
    have ht := tail_type_of_nil hnil hcs
    have hbS := toEo_ne_stuck (a := c.second) (by simp [smtTypeF_eq, hb])
    let remaining := mkNode .SUB #[c.count, lenNode c.first]
    let part := mkNode .STRING_SUBSTR #[concatOf c.second c.rest, zero, remaining]
    have hz : zero.smtType = .Int := by simpa only [start, hr] using hi
    have hoff : remaining.smtType = .Int := by
      rw [← termTy_toEo, minus_toEo, eoApp2, termTy_neg, termTy_toEo, termTy_toEo, hk, ty_len ha]
      rfl
    have hrest : (concatOf c.second c.rest).smtType = T := by
      cases hrst : c.rest with
      | nil => exact hb
      | cons d ds =>
        change termTy (Node.app (.kind .STRING_CONCAT) ⟨c.second :: d :: ds⟩).toEo = _
        rw [toEo_concat hb]
        exact tail_type_of_nil hnil (hrst ▸ hs)
    have hpart : part.smtType = T := substr_type hrest hz hoff
    have hmE : c.rhs.toEo = tail [c.first, part] T := by
      rw [rhs, hr]
      exact toEo_concat ha
    have hm : c.rhs.smtType = T := by
      rw [← termTy_toEo, hmE]
      exact tail_type_of_nil hnil (by simp [ha, hpart, T])
    refine fromStep hp hl hm .str_substr_len_include_pre
      (argListT [c.first.toEo, c.second.toEo, tail c.rest T, c.count.toEo]) ?_ ?_
    · exact cmdTranslationOk_of_args ⟨show c.first.WellTyped by simp [WellTyped, ha],
        show c.second.WellTyped by simp [WellTyped, hb],
        show termTy (tail c.rest T) ≠ .None by rw [ht]; simp,
        show c.count.WellTyped by simp [WellTyped, hk], trivial⟩
    · have hoffS := toEo_ne_stuck (a := remaining) (by simp [smtTypeF_eq, hoff])
      have hrestS := toEo_ne_stuck (a := concatOf c.second c.rest) (by simp [smtTypeF_eq, hrest, T])
      show __eo_prog_str_substr_len_include_pre _ _ _ _ (Proof.pf (eqFormula c.premise mkTrue)) = _
      rw [eqFormula, premise, hr, geq_toEo, toEo_len, true_toEo, eoApp2, eoApp2,
        __eo_prog_str_substr_len_include_pre.eq_5 _ _ _ _ _ _ haS hbS (tail_ne _) hkS,
        eo_eq hkS hkS, eo_eq haS haS, decide_eq_true rfl, decide_eq_true rfl]
      change __eo_requires (.Boolean true) (.Boolean true) _ = _
      have hsingle : __eo_list_singleton_elim (.UOp .str_concat)
          (.Apply (.Apply (.UOp .str_concat) c.second.toEo) (tail c.rest T)) =
            (concatOf c.second c.rest).toEo := LenConcat.singleton hb
      have he : remaining.toEo = .Apply (.Apply (.UOp .neg) c.count.toEo)
          (.Apply (.UOp .str_len) c.first.toEo) := by
        rw [minus_toEo, toEo_len]; rfl
      rw [AciProof.requires_true, hsingle, ← he, F.nil _ ha]
      simp (disch := first | exact hrestS | exact hoffS | exact F.list.ne | simp) only [AciProof.mk_apply]
      rw [eqFormula, lhs, start, hr, substr_toEo, hcat, hmE]
      have hpartE : part.toEo = .Apply (.Apply (.Apply (.UOp .str_substr)
          (concatOf c.second c.rest).toEo) (.Numeral 0)) remaining.toEo := by
        rw [substr_toEo, zero_toEo]
      change _ = eoApp2 .eq _ (eoApp2 .str_concat c.first.toEo
        (eoApp2 .str_concat part.toEo (typedNilOfType .str_concat T)))
      rw [hpartE, zero_toEo]
      rfl

end Telos.SubstrInclude
