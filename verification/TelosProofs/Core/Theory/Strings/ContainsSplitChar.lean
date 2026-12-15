import Telos.Core.Theory.Strings.ContainsSplitChar
import TelosProofs.Core.Theory.Strings.ContainsConcat
import TelosProofs.Core.Step.Lemma

/-! The length-one premise justifies splitting containment over concatenation. -/

open Eo Smtm SmtEval

namespace Telos.ContainsSplitChar

open Node Template LenConcat AciProof

theorem premise_wellTyped {c : ContainsSplitChar} (h : c.check = true) : c.premise.WellTyped := by
  obtain ⟨_, hw, _, _⟩ := LenConcat.check_sound h
  change (lenNode c.needle).smtType ≠ .None
  rw [ty_len hw]; simp

private theorem one_toEo : one.toEo = .Numeral 1 := by
  rw [one, Node.toEo]
  rfl

theorem equiv [LogosFacts] {c : ContainsSplitChar} (h : c.check = true) (hp : c.premise.Equiv one) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨E, hw, hs, hall⟩ := LenConcat.check_sound h
  let T := SmtType.Seq E
  have hwf := LogosFacts.seq_type_wf c.needle.toSmt E (show c.needle.smtType ≠ .None by rw [hw]; simp) hw
  have ha := hall c.first (by simp)
  have hb := hall c.second (by simp)
  have hrest : ∀ x ∈ c.rest, x.smtType = T := fun x hx => hall x (by simp [hx])
  have hcat := ty_concat hs hwf hall
  have hcatRest := ty_concatOf hs hwf (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  let t := LenConcat.tail c.rest T
  have ht := LenConcat.tail_type hs hwf hrest
  have tr (x : Term) (hx : termTy x = T) : eoHasSmtTranslation x := by
    show termTy x ≠ .None
    rw [hx]; simp [T]
  have haS := toEo_ne_stuck (a := c.first) (by rw [smtTypeF_eq, ha]; simp)
  have hbS := toEo_ne_stuck (a := c.second) (by rw [smtTypeF_eq, hb]; simp)
  have hwS := toEo_ne_stuck (a := c.needle) (by rw [smtTypeF_eq, hw]; simp)
  have htS : t ≠ .Stuck := tail_ne _
  have hRestS := toEo_ne_stuck (a := concatOf c.second c.rest) (by rw [smtTypeF_eq, hcatRest]; simp)
  have hl : c.lhs.smtType = .Bool := ContainsConcat.contains_type hcat hw
  have heoL : c.lhs.toEo = eoApp2 .str_contains
      (eoApp2 .str_concat c.first.toEo (eoApp2 .str_concat c.second.toEo t)) c.needle.toEo := by
    rw [lhs, ContainsConcat.contains_toEo, LenConcat.toEo_concat ha]
    rfl
  let l := StrOverlap.contains c.first c.needle
  let r := StrOverlap.contains (concatOf c.second c.rest) c.needle
  have heoR : c.rhs.toEo = eoApp2 .or l.toEo (eoApp2 .or r.toEo (.Boolean false)) :=
    ScopedLemma.or2_toEo _ _
  have hr : c.rhs.smtType = .Bool := by
    show termTy c.rhs.toEo = _
    rw [heoR, eoApp2, termTy_or, eoApp2, termTy_or, termTy_toEo, termTy_toEo, termTy_boolean,
      ContainsConcat.contains_type ha hw, ContainsConcat.contains_type hcatRest hw]
    rfl
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [HasBoolType, typeof_eqFormula, hl, hr]; rfl
  let args := argListT [c.first.toEo, c.second.toEo, t, c.needle.toEo]
  let ps := [eqFormula c.premise one]
  have htrans : cmdTranslationOk (.step .str_contains_split_char args (idxList 1)) :=
    cmdTranslationOk_of_args ⟨tr _ ha, tr _ hb, tr _ ht, tr _ hw, trivial⟩
  have hstep : __eo_cmd_step_proven (provenState ps) .str_contains_split_char args (idxList 1) =
      eqFormula c.lhs c.rhs := by
    show __eo_prog_str_contains_split_char _ _ _ _ (Proof.pf (eqFormula c.premise one)) = _
    have heoP : c.premise.toEo = .Apply (.UOp .str_len) c.needle.toEo := LenConcat.toEo_len _
    rw [eqFormula, eqFormula, heoP, one_toEo, heoL, heoR, eoApp2,
      __eo_prog_str_contains_split_char.eq_5 _ _ _ _ _ haS hbS htS hwS, eo_eq hwS hwS,
      decide_eq_true rfl, AciProof.requires_true]
    have hsingle :
        __eo_list_singleton_elim (.UOp .str_concat) (eoApp2 .str_concat c.second.toEo t) =
          (concatOf c.second c.rest).toEo := LenConcat.singleton hb
    change __eo_mk_apply _ (__eo_mk_apply _ (__eo_mk_apply
      (__eo_mk_apply (.UOp .or) (__eo_mk_apply (__eo_mk_apply (.UOp .str_contains)
        (__eo_list_singleton_elim _ (eoApp2 .str_concat c.second.toEo t))) _)) _)) = _
    rw [hsingle, AciProof.mk_apply (by simp) hRestS, AciProof.mk_apply (by simp) hwS]
    simp [__eo_mk_apply, l, r, ContainsConcat.contains_toEo, eoApp2]
  have hvalid : ∀ p ∈ ps, Valid p := by
    intro p hm
    rw [List.mem_singleton.mp hm]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htrans (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

end Telos.ContainsSplitChar
