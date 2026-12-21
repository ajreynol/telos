import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Theory.Sets.Values
import TelosProofs.Core.Step.Lemma

/-! CPC accepts the native finite set operation check. -/

open Eo Smtm SmtEval

namespace Telos.SetEval

open Node Template AciProof

private abbrev nilT (T : Term) := Term.Apply (.UOp ._at__at_TypedList_nil) T
private abbrev listT (T : Term) := chain ._at__at_TypedList_cons (nilT T)

private theorem listOp (T : Term) : ListOp ._at__at_TypedList_cons (nilT T) :=
  ⟨rfl, fun _ _ _ => rfl, by simp [nilT], by simp [nilT]⟩

private theorem Chain.list [LogosFacts] {T s xs} (h : Chain T s xs) :
    __set_union_to_list s.toEo = listT T.toEo (xs.map Node.toEo) := by
  induction h with
  | empty => rw [emptyEo, __set_union_to_list]; rfl
  | single hx =>
    rw [oneEo, __set_union_to_list, valueType hx]
    have hn : __eo_nil (.UOp ._at__at_TypedList_cons) T.toEo = nilT T.toEo := by
      rw [__eo_nil.eq_2 _ (DtRewrite.sortNotStuck _),
        __eo_nil__at__at_TypedList_cons.eq_2 _ (DtRewrite.sortNotStuck _)]
    rw [hn, mk_apply (by simp) (by simp [nilT])]
    rfl
  | cons hx _ ih =>
    rw [joinEo, oneEo, __set_union_to_list, ih, mk_apply (by simp) (chain_ne (listOp _) _)]
    rfl

private theorem uniqueOk {xs : List Node} {seen : Std.HashSet Key} (h : unique xs seen = true) :
    xs.Nodup ∧ ∀ x ∈ xs, seen.contains ⟨x⟩ = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [unique, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hs⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, List.forall_mem_cons.mpr ⟨h.1, ?_⟩⟩
    · intro he
      simpa using hs x he
    · intro y hy
      have := hs y hy
      simp_all

private theorem sameOk {T xs zs} (hx : Values T xs) (hz : Values T zs) (hu : unique zs {} = true)
    (hs : Aci.same .set xs zs = true) :
    __eo_list_meq (.UOp ._at__at_TypedList_cons)
      (__eo_list_setof (.UOp ._at__at_TypedList_cons) (listT T.toEo (xs.map Node.toEo)))
      (listT T.toEo (zs.map Node.toEo)) = .Boolean true := by
  have hn : (zs.map Node.toEo).Nodup :=
    (uniqueOk hu).1.map_on fun x h y h' => (valueFacts T).1 (hz x h) (hz y h')
  have hl : ∀ x ∈ xs.map Node.toEo, x ≠ .Stuck := by
    intro x h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact valueAlive (hx a ha)
  rw [setof (listOp _) _ hl]
  apply meq (listOp _) (fun x h => hl x (mem_setofL.mp h))
  apply (List.perm_ext_iff_of_nodup (nodup_setofL _) hn).mpr
  obtain ⟨hlr, hrl⟩ := Bool.and_eq_true_iff.mp hs
  intro x
  rw [mem_setofL, List.mem_map, List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ => ⟨a, Aci.subset_mem hlr a ha, he⟩,
    fun ⟨a, ha, he⟩ => ⟨a, Aci.subset_mem hrl a ha, he⟩⟩

private abbrev memberOf (ys : List Node) := contains (keys ys)

private theorem memberOk (ys : List Node) (x : Node) : memberOf ys x = true ↔ x ∈ ys := by
  simp [memberOf, contains, keys, Std.HashSet.contains_ofList]

private theorem findOk {T x ys} (hx : value T x = true) (hy : Values T ys) :
    __eo_is_neg (__eo_list_find (.UOp ._at__at_TypedList_cons)
      (listT T.toEo (ys.map Node.toEo)) x.toEo) = .Boolean (!memberOf ys x) := by
  rw [__eo_list_find, is_list (listOp _), requires_true]
  suffices ∀ k : Int, 0 ≤ k → __eo_is_neg (__eo_list_find_rec
      (listT T.toEo (ys.map Node.toEo)) x.toEo (.Numeral k)) = .Boolean (!memberOf ys x) from
    this 0 (by decide)
  induction ys with
  | nil =>
    intro k _
    have hm : memberOf [] x = false := by simp [← Bool.not_eq_true, memberOk]
    change __eo_is_neg (__eo_list_find_rec (nilT _) _ _) = _
    rw [hm, __eo_list_find_rec.eq_5 _ _ _ (by simp [nilT]) (by simp [nilT]) (valueAlive hx) (by simp)]
    rfl
  | cons y ys ih =>
    intro k hk
    obtain ⟨hy, ht⟩ := List.forall_mem_cons.mp hy
    rw [List.map_cons, listT, chain_cons, __eo_list_find_rec.eq_4 _ _ _ _ _ (valueAlive hx) (by simp),
      eo_eq (valueAlive hy) (valueAlive hx)]
    by_cases he : x = y
    · subst y
      rw [decide_eq_true rfl, eo_ite_true, (memberOk _ _).mpr (by simp)]
      simp [__eo_is_neg, native_zlt, Int.not_lt.mpr hk]
    · have hn : x.toEo ≠ y.toEo := fun h => he ((valueFacts T).1 hx hy h)
      have hm : memberOf (y :: ys) x = memberOf ys x := by
        apply Bool.eq_iff_iff.mpr
        simp [memberOk, he]
      rw [decide_eq_false hn, eo_ite_false, hm]
      exact ih ht (k + 1) (by omega)

private theorem distinctOk {T x ys} (hx : value T x = true) (hy : Values T ys)
    (h : ∀ y ∈ ys, apart T x y = true) :
    __are_distinct_terms_list_rec x.toEo (listT T.toEo (ys.map Node.toEo)) T.toEo = .Boolean true := by
  have ht := DtRewrite.sortNotStuck T
  induction ys with
  | nil =>
    change __are_distinct_terms_list_rec _ (nilT T.toEo) _ = _
    rw [nilT, __are_distinct_terms_list_rec.eq_4 _ _ _ (valueAlive hx) ht, eo_eq ht ht,
      decide_eq_true rfl, requires_true]
  | cons y ys ih =>
    obtain ⟨hy, hv⟩ := List.forall_mem_cons.mp hy
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    have hc := (valueFacts T).2 hx hy
    unfold cmp at hc
    rw [List.map_cons, listT, chain_cons, __are_distinct_terms_list_rec.eq_3 _ _ _ _ (valueAlive hx) ht,
      hc, ha, eo_ite_true]
    exact ih hv hl

private theorem absent {T xs ys} (h : absences T xs ys (memberOf ys) = true) :
    ∀ x ∈ xs, memberOf ys x = false → ∀ y ∈ ys, apart T x y = true := by
  intro x hx hm y hy
  unfold absences at h
  split at h
  · have := List.all_eq_true.mp h x hx
    rw [hm, Bool.false_or] at this
    exact List.all_eq_true.mp this y hy
  · rename_i ht
    have hn : x ≠ y := fun he => Bool.false_ne_true (hm.symm.trans ((memberOk _ _).mpr (he ▸ hy)))
    rw [apart.eq_2 _ _ _ ht, bne_iff_ne.mpr hn, Bool.true_and]

private def evalFilter (inter : Bool) := if inter then __eval_sets_inter else __eval_sets_minus

private theorem filterOk [LogosFacts] {T xs ys} (hx : Values T xs) (hy : Values T ys)
    (ha : ∀ x ∈ xs, memberOf ys x = false → ∀ y ∈ ys, apart T x y = true) (inter : Bool) :
    evalFilter inter (listT T.toEo (xs.map Node.toEo)) (listT T.toEo (ys.map Node.toEo)) =
      listT T.toEo ((xs.filter fun x => memberOf ys x == inter).map Node.toEo) := by
  have hn := chain_ne (listOp T.toEo) (ys.map Node.toEo)
  induction xs with
  | nil =>
    change evalFilter inter (nilT T.toEo) _ = nilT T.toEo
    cases inter
    · exact __eval_sets_minus.eq_3 _ _ hn
    · exact __eval_sets_inter.eq_3 _ _ hn
  | cons x xs ih =>
    obtain ⟨hx, hv⟩ := List.forall_mem_cons.mp hx
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp ha
    have hi := ih hv hl
    have ht := chain_ne (listOp T.toEo) ((xs.filter fun x => memberOf ys x == inter).map Node.toEo)
    rw [List.map_cons, listT, chain_cons, List.filter_cons]
    cases inter <;> simp only [evalFilter, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · rw [__eval_sets_minus.eq_2 _ _ _ hn, findOk hx hy, hi]
      cases hm : memberOf ys x
      · rw [valueType hx, distinctOk hx hy (ha hm)]
        rw [Bool.not_false, eo_ite_true, requires_true, mk_apply (by simp) ht]
        rfl
      · rw [Bool.not_true, eo_ite_false]; rfl
    · rw [__eval_sets_inter.eq_2 _ _ _ hn, findOk hx hy, hi]
      cases hm : memberOf ys x
      · rw [valueType hx, distinctOk hx hy (ha hm), Bool.not_false, eo_ite_true, requires_true]
        rfl
      · rw [Bool.not_true, eo_ite_false, mk_apply (by simp) ht]
        rfl

private theorem resultOk [LogosFacts] {T a b xs ys zs k}
    (l : Chain T a xs) (r : Chain T b ys) (hx : Values T xs) (hy : Values T ys)
    (hz : Values T zs) (hu : unique zs {} = true) (hr : result k T xs ys zs = true) :
    __eo_list_meq (.UOp ._at__at_TypedList_cons)
      (__eo_list_setof (.UOp ._at__at_TypedList_cons)
        (__eval_sets_op (Node.app (.kind k) #[a, b]).toEo))
      (listT T.toEo (zs.map Node.toEo)) = .Boolean true := by
  unfold result at hr
  split at hr
  · rw [toEo_spine2 (op := .set_union) rfl, __eval_sets_op, l.list, r.list, __eo_list_concat,
      get_nil (listOp _), get_nil (listOp _), eo_eq (by simp [nilT]) (by simp [nilT]),
      decide_eq_true rfl, requires_true, concat_rec (listOp _), ← List.map_append]
    exact sameOk (List.forall_mem_append.mpr ⟨hx, hy⟩) hz hu hr
  · obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp hr
    have hf := filterOk hx hy (absent ha) true
    rw [toEo_spine2 (op := .set_inter) rfl, __eval_sets_op, l.list, r.list, ← show
      evalFilter true = __eval_sets_inter from rfl, hf]
    exact sameOk (fun x h => hx x (List.mem_filter.mp h).1) hz hu hs
  · obtain ⟨ha, hs⟩ := Bool.and_eq_true_iff.mp hr
    have hf := filterOk hx hy (absent ha) false
    rw [toEo_spine2 (op := .set_minus) rfl, __eval_sets_op, l.list, r.list, ← show
      evalFilter false = __eval_sets_minus from rfl, hf]
    exact sameOk (fun x h => hx x (List.mem_filter.mp h).1) hz hu hs
  · contradiction

theorem provesEq [LogosFacts] {n m : Node} (h : check n m = true) :
    ProvesEq (StaticProc.cmds .setsEval n m) n m := by
  unfold check at h
  obtain ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp h
  have heq : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact checkedBool_sound ht
  rw [StaticProc.cmds]
  refine provesEq_one (cmdTranslationOk_of_args ⟨by rw [eoHasSmtTranslation, heq]; simp, trivial⟩) ?_ heq
  change __eo_prog_sets_eval_op (eqFormula _ _) = _
  rw [eqFormula, eoApp2, __eo_prog_sets_eval_op]
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  split at hs <;> try contradiction
  rename_i xs ys zs ha hb hm
  simp only [Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨hx, hy⟩, hz⟩, hu⟩, hr⟩ := hs
  have he := resultOk (chainOf ha hx) (chainOf hb hy) hx hy hz hu hr
  rw [(chainOf hm hz).list, he, requires_true]

end Telos.SetEval
