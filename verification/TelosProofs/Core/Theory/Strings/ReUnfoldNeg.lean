import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Theory.Strings.Ext
import TelosProofs.Core.Theory.Strings.ReSigma

/-! Negative membership in a concatenation or star. In the fixed suffix
case CPC reverses the concatenation to take its head, then reverses the tail
back before removing a singleton. -/

namespace Telos.ReUnfold

open Eo Smtm Node Template ScopedLemma StringsExtProof ReSigma AciProof

abbrev epsilon : Term := .Apply (.UOp .str_to_re) (.String [])

theorem concatList : ListOp .re_concat epsilon := ⟨rfl, fun _ _ _ => rfl, by simp, fun _ _ _ => by simp⟩

def reChain (rs : List Node) : Term := chain .re_concat epsilon (rs.map Node.toEo)

theorem reChain_cons (a : Node) (rs : List Node) :
    reChain (a :: rs) = .Apply (.Apply (.UOp .re_concat) a.toEo) (reChain rs) := rfl

theorem concatEo (a b : Node) (rs : List Node) :
    (mkNode .REGEXP_CONCAT (a :: b :: rs).toArray).toEo = reChain (a :: b :: rs) :=
  toEo_chain_const rfl (by simp)

theorem membershipEo (s r : Node) :
    (membership s r).toEo = .Apply (.Apply (.UOp .str_in_re) s.toEo) r.toEo :=
  toEo_spine2 rfl _ _

theorem starEo (a : Node) : (star a).toEo = .Apply (.UOp .re_mult) a.toEo := toEo_spine1 rfl _
theorem emptyEo : empty.toEo = .String [] := by rw [empty, Node.toEo]; rfl

private theorem reverseRec (rs acc : List Node) :
    __eo_list_rev_rec (reChain rs) (reChain acc) = reChain (rs.reverse ++ acc) := by
  induction rs generalizing acc with
  | nil =>
    have ha : reChain acc ≠ .Stuck := chain_ne concatList _
    rw [List.reverse_nil, List.nil_append]
    exact __eo_list_rev_rec.eq_4 _ _ (by simp [reChain, chain, eoRightAssocNil])
      (by simp [reChain, chain, eoRightAssocNil]) ha
  | cons a rs ih =>
    have ha : reChain acc ≠ .Stuck := chain_ne concatList _
    rw [reChain_cons, __eo_list_rev_rec.eq_3 _ _ _ _ ha, ← reChain_cons, ih]
    simp

private theorem reverseEo (rs : List Node) :
    __eo_list_rev (.UOp .re_concat) (reChain rs) = reChain rs.reverse := by
  unfold reChain
  rw [__eo_list_rev, is_list concatList, get_nil concatList, AciProof.requires_true]
  exact (reverseRec rs []).trans (by simp [reChain])

private theorem catEo {rs : List Node} (hne : rs ≠ []) :
    __eo_list_singleton_elim (.UOp .re_concat) (reChain rs) = (cat rs).toEo := by
  unfold reChain
  rw [singleton_elim concatList]
  match rs with
  | [] => contradiction
  | [_] => rfl
  | a :: b :: rs => exact (concatEo a b rs).symm

private theorem catNe {rs : List Node} (hne : rs ≠ []) (h : ∀ x ∈ rs, x.toEo ≠ .Stuck) :
    (cat rs).toEo ≠ .Stuck := by
  rw [← catEo hne, reChain, singleton_elim concatList]
  exact form_ne concatList (by simpa using h)

private theorem subEo (a b : Node) :
    (sub a b).toEo = .Apply (.Apply (.UOp .neg) a.toEo) b.toEo := toEo_spine2 rfl _ _

private theorem outsideEo (s i n r : Node) :
    (outside s i n r).toEo = .Apply (.UOp .not) (.Apply (.Apply (.UOp .str_in_re)
      (.Apply (.Apply (.Apply (.UOp .str_substr) s.toEo) i.toEo) n.toEo)) r.toEo) := by
  rw [outside, not_toEo, membershipEo]
  rw [show (mkNode .STRING_SUBSTR #[s, i, n]).toEo = _ from
    toEo_spine3 (k := .STRING_SUBSTR) (op := .str_substr) rfl s i n]

private theorem lenEo (s : Node) : (len s).toEo = .Apply (.UOp .str_len) s.toEo := toEo_spine1 rfl _

private theorem orEo (a b c d : Node) : (mkNode .OR #[a, b, c, d]).toEo =
    .Apply (.Apply (.UOp .or) a.toEo) (.Apply (.Apply (.UOp .or) b.toEo)
      (.Apply (.Apply (.UOp .or) c.toEo) (.Apply (.Apply (.UOp .or) d.toEo) (.Boolean false)))) :=
  toEo_chain_const rfl (by simp)

private theorem forallEo (b : Node) : (mkBoundedForall #[indexVar] b).toEo =
    .Apply (.Apply (.UOp .forall) (eoList [indexVar.toEo])) b.toEo := by
  simp [mkBoundedForall, mkNode, toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, eoApp2]

private theorem starNeg {s : Node} (hs : s.toEo ≠ .Stuck) (a : Node) :
    __mk_re_unfold_neg s.toEo (star a).toEo = (quantified s a (star a) true).toEo := by
  rw [starEo, __mk_re_unfold_neg.eq_2 _ _ hs]
  simp only [quantified, ite_true, and2_toEo, not_toEo, eq_toEo, emptyEo, forallEo, orEo, outsideEo,
    leq_toEo, lt_toEo, lenEo, subEo, starEo, zero, const_int_toEo]
  simp only [indexVar, Node.toEo, TypeNode.toEo, eoList]

private theorem catNeg {s a : Node} {rs : List Node} (hs : s.toEo ≠ .Stuck) (hne : rs ≠ [])
    (hb : (cat rs).toEo ≠ .Stuck) :
    __mk_re_unfold_neg s.toEo (reChain (a :: rs)) = (quantified s a (cat rs) false).toEo := by
  rw [reChain_cons, __mk_re_unfold_neg.eq_3 _ _ _ hs, catEo hne]
  simp only [quantified, Bool.false_eq_true, ite_false, forallEo, orEo, outsideEo, lt_toEo,
    lenEo, subEo, zero, const_int_toEo, mkApp, ne_eq, reduceCtorEq, hb, not_false_eq_true]
  simp only [indexVar, Node.toEo, TypeNode.toEo, eoList]

private theorem fixedFront {s a : Node} {rs : List Node} {n : Nat} (hs : s.toEo ≠ .Stuck)
    (ha : a.toEo ≠ .Stuck) (hne : rs ≠ []) (hb : (cat rs).toEo ≠ .Stuck) (hn : fixedLength? a = some n) :
    __mk_re_unfold_neg_concat_fixed s.toEo (reChain (a :: rs)) (.Boolean false) =
      (fixed s a (cat rs) n false).toEo := by
  rw [reChain_cons, __mk_re_unfold_neg_concat_fixed.eq_3 _ _ _ _ hs (by simp), eo_ite_false,
    fixedLength_sound _ _ hn, catEo hne]
  simp only [fixed, Bool.false_eq_true, ite_false, orNode, or2_toEo, outsideEo, subEo,
    lenEo, zero, const_int_toEo, mkApp, ne_eq, reduceCtorEq, ha, hb, not_false_eq_true]

private theorem fixedBack {s z : Node} {zs : List Node} {n : Nat} (hs : s.toEo ≠ .Stuck)
    (hz : z.toEo ≠ .Stuck) (hne : zs ≠ []) (hb : (cat zs.reverse).toEo ≠ .Stuck) (hn : fixedLength? z = some n) :
    __mk_re_unfold_neg_concat_fixed s.toEo (reChain (z :: zs)) (.Boolean true) =
      (fixed s z (cat zs.reverse) n true).toEo := by
  rw [reChain_cons, __mk_re_unfold_neg_concat_fixed.eq_3 _ _ _ _ hs (by simp), eo_ite_true,
    eo_ite_true, fixedLength_sound _ _ hn, reverseEo, catEo (by simpa using hne)]
  simp only [fixed, ite_true, orNode, or2_toEo, outsideEo, subEo, lenEo, zero, const_int_toEo,
    mkApp, ne_eq, reduceCtorEq, hz, hb, not_false_eq_true]

private def negProgram (s r : Term) : Option Bool → Term
  | none => __mk_re_unfold_neg s r
  | some rev => __mk_re_unfold_neg_concat_fixed s
      (__eo_ite (.Boolean rev) (__eo_list_rev (.UOp .re_concat) r) r) (.Boolean rev)

private theorem negEval {s r c : Node} {f : Option Bool} (hs : s.toEo ≠ .Stuck)
    (ht : ∀ x ∈ r.getChildren.toList, x.toEo ≠ .Stuck) (hc : neg? s r = some (c, f)) :
    negProgram s.toEo r.toEo f = c.toEo := by
  unfold neg? at hc
  split at hc
  · rename_i a
    cases hc
    exact starNeg hs a
  · rename_i a b rs
    change ∀ x ∈ a :: b :: rs, x.toEo ≠ .Stuck at ht
    have hb := catNe (rs := b :: rs) (by simp) (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    change negProgram _ (mkNode .REGEXP_CONCAT (a :: b :: rs).toArray).toEo _ = _
    rw [concatEo]
    split at hc
    · rename_i n hn
      cases hc
      rw [negProgram, eo_ite_false]
      exact fixedFront hs (ht a (by simp)) (by simp) hb hn
    · split at hc
      · rename_i z zs hz
        split at hc
        · rename_i n hn
          cases hc
          have ht' : ∀ x ∈ z :: zs, x.toEo ≠ .Stuck := by rw [← hz]; simpa only [List.mem_reverse] using ht
          have hne : zs ≠ [] := by
            have := congrArg List.length hz
            simp at this
            intro h; simp [h] at this
          have hrest := catNe (rs := zs.reverse) (by simpa using hne)
            (fun x hx => ht' x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx)))
          rw [negProgram, eo_ite_true, reverseEo, hz]
          exact fixedBack hs (ht' z (by simp)) hne hrest hn
        · cases hc
          exact catNeg hs (by simp) hb
      · cases hc
  · cases hc

theorem ok_sound {pos : Bool} {s r c : Node} (h : ok pos s r c = true) :
    (hyp pos s r).smtType = .Bool ∧ c.smtType = .Bool ∧ s.toEo ≠ .Stuck ∧
    (∀ x ∈ r.getChildren.toList, x.toEo ≠ .Stuck) ∧ QuantFreeVars.closed (hyp pos s r) = true := by
  simp only [ok, Bool.and_eq_true, allChecked_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hh, hc⟩, hs⟩, ht⟩, hcl⟩ := h
  exact ⟨checkedBool_sound hh, checkedBool_sound hc, neStuck (checked_ne_none hs),
    fun x hx => neStuck (checked_ne_none (ht x hx)), hcl⟩

theorem neg_provesEq [LogosFacts] {s r c n m : Node} {f : Option Bool}
    (h : (StaticProc.reUnfoldNeg s r c f).Ok n m) :
    ProvesEq ((StaticProc.reUnfoldNeg s r c f).cmds n m) n m := by
  obtain ⟨rfl, rfl, hc, hok⟩ := h
  obtain ⟨hH, hC, hs, ht, hcl⟩ := ok_sound hok
  have he := negEval hs ht hc
  cases f with
  | none =>
    refine provesEq_scoped (cmdTranslationOk_of_args ⟨⟩) hH hcl ?_ hC
    show __eo_prog_re_unfold_neg (Proof.pf _) = _
    simp only [hyp, Bool.false_eq_true, ite_false, nth0, not_toEo, membershipEo]
    exact he
  | some rev =>
    have hb : termTy (.Boolean rev) ≠ .None := by rw [termTy_boolean]; simp
    refine provesEq_scoped (cmdTranslationOk_of_args ⟨hb, trivial⟩) hH hcl ?_ hC
    show __eo_prog_re_unfold_neg_concat_fixed _ (Proof.pf _) = _
    simp only [hyp, Bool.false_eq_true, ite_false, nth0, not_toEo, membershipEo]
    exact he

end Telos.ReUnfold
