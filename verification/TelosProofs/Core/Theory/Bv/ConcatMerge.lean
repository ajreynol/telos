import TelosProofs.Core.Theory.Bv.ExtractConcat
import Telos.Core.Theory.Bv.ConcatMerge

/-! Soundness of `SemProc.bvConcatMerge` and `SemProc.bvExtractWhole`. -/

open Eo Smtm SmtEval

namespace Telos.ConcatMerge

open BvEval ExtractConcat

private theorem asExtract_eq {c x : Node} {hi lo : Nat} (h : asExtract? c = some (hi, lo, x)) :
    c = extractNode hi lo x := by
  unfold asExtract? at h
  split at h
  next =>
    split at h
    next =>
      split at h
      next he =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact he
      next => cases h
    next => cases h
  next => cases h

/-- The chain of words is a word. -/
private theorem eval_words [LogosFacts] {M : SmtModel} (hM : model_wf M) :
    ∀ {cs : List Node}, (∀ c ∈ cs, (width? c).isSome) →
    ∃ (v : Nat) (x : BitVec v), __smtx_model_eval M (chain cs) = .Binary v x.toNat
  | [], _ => ⟨0, 0#0, evalBin M 0 0⟩
  | c :: cs, h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h c (by simp))
    obtain ⟨x, hx⟩ := evalWord hM hw
    obtain ⟨v, y, hy⟩ := eval_words (cs := cs) hM fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨_, _, eval_cons hx hy⟩

private theorem eval_single [LogosFacts] {M : SmtModel} (hM : model_wf M) {p : Node}
    (h : (width? p).isSome) :
    __smtx_model_eval M (chain [p]) = __smtx_model_eval M p.toSmt := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x, hx⟩ := evalWord hM hw
  have h0 : __smtx_model_eval M (chain []) = .Binary (0 : Nat) (0#0).toNat := evalBin M 0 0
  rw [eval_cons hx h0, hx]
  exact binary_eq _ _ (by omega) fun i hi => by simp

private theorem mergeTwo_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) {c d e : Node}
    {ds : List Node} (h : mergeTwo c d = some e) (hds : ∀ c ∈ ds, (width? c).isSome) :
    (width? e).isSome ∧
      __smtx_model_eval M (chain (e :: ds)) = __smtx_model_eval M (chain (c :: d :: ds)) := by
  unfold mergeTwo at h
  split at h
  next hi mid x mid' lo y hc hd =>
    dsimp only at h
    split at h
    next hok =>
      obtain ⟨rfl, hlo, hhi, rfl, hx, he⟩ := hok
      obtain rfl := Option.some.inj h
      refine ⟨he, ?_⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hx
      obtain ⟨a, ha⟩ := evalWord hM hw
      obtain ⟨v, z, hz⟩ := eval_words hM hds
      rw [asExtract_eq hc, asExtract_eq hd,
        eval_cons (eval_extract hi lo _ rfl (by omega) ha) hz,
        eval_cons (eval_extract hi (mid' + 1) _ rfl (by omega) ha)
          (eval_cons (eval_extract mid' lo _ rfl (by omega) ha) hz)]
      refine binary_eq _ _ (by omega) fun i hi' => ?_
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      by_cases h₁ : i < v
      · simp [h₁, show i < mid' + 1 - lo + v by omega]
      · by_cases h₂ : i < mid' + 1 - lo + v
        · simp [h₁, h₂, show i - v < hi + 1 - lo by omega, show i - v < mid' + 1 - lo by omega]
        · simp [h₁, h₂, show i - v < hi + 1 - lo by omega,
            show i - (mid' + 1 - lo + v) < hi - mid' by omega,
            show mid' + 1 + (i - (mid' + 1 - lo + v)) = lo + (i - v) by omega]
    next => cases h
  next => cases h

private theorem chain_cons_congr [LogosFacts] {M : SmtModel} (hM : model_wf M) {c : Node}
    {cs ds : List Node} (hc : (width? c).isSome) (hcs : ∀ c ∈ cs, (width? c).isSome)
    (h : __smtx_model_eval M (chain ds) = __smtx_model_eval M (chain cs)) :
    __smtx_model_eval M (chain (c :: ds)) = __smtx_model_eval M (chain (c :: cs)) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨x, hx⟩ := evalWord hM hw
  obtain ⟨v, y, hy⟩ := eval_words hM hcs
  rw [eval_cons hx hy, eval_cons hx (h.trans hy)]

private theorem merge_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) :
    ∀ {cs : List Node}, (∀ c ∈ cs, (width? c).isSome) →
    (∀ c ∈ merge cs, (width? c).isSome) ∧
      __smtx_model_eval M (chain (merge cs)) = __smtx_model_eval M (chain cs)
  | [], _ => ⟨by simp [merge], rfl⟩
  | c :: cs, h => by
    have hc := h c (by simp)
    have hcs : ∀ d ∈ cs, (width? d).isSome := fun d hd => h d (by simp [hd])
    obtain ⟨hw, he⟩ := merge_sound hM hcs
    have hcong := chain_cons_congr hM hc hcs he
    change (∀ p ∈ mergeCons c (merge cs), (width? p).isSome) ∧
      __smtx_model_eval M (chain (mergeCons c (merge cs))) = _
    generalize merge cs = ds at hw hcong
    unfold mergeCons
    split
    · exact ⟨by simpa using hc, hcong⟩
    next d ds =>
      split
      next e hm =>
        obtain ⟨he', heq⟩ := mergeTwo_sound (ds := ds) hM hm fun p hp => hw p (List.mem_cons_of_mem _ hp)
        exact ⟨fun p hp => (List.mem_cons.1 hp).elim (fun h => h ▸ he') fun hp => hw p (List.mem_cons_of_mem _ hp),
          heq.trans hcong⟩
      next => exact ⟨fun p hp => (List.mem_cons.1 hp).elim (fun h => h ▸ hc) (hw p), hcong⟩

theorem equiv [LogosFacts] {cs : Array Node} {n m : Node} (h : Ok cs n m) (hn : n.WellTyped) :
    n.Equiv m := by
  obtain ⟨rfl, hr, ht⟩ := h
  rw [Node.smtTypeF_eq, Node.smtTypeF_eq] at ht
  refine (Node.equiv_iff _ _).2 ⟨hn, ht, fun M hM => ?_⟩
  unfold rhs? at hr
  split at hr
  next hc =>
    obtain ⟨hs, hw⟩ := hc
    dsimp only at hr
    split at hr
    next =>
      obtain ⟨w, hw0⟩ := Option.isSome_iff_exists.1 (hw cs[0] (by simp))
      obtain ⟨hms, hme⟩ := merge_sound hM hw
      have hm : __smtx_model_eval M m.toSmt = __smtx_model_eval M (chain (merge cs.toList)) := by
        unfold join at hr
        split at hr
        · cases hr
        next p hp =>
          obtain rfl := Option.some.inj hr
          rw [hp, eval_single hM (hms _ (by rw [hp]; simp))]
        next p q ps hp =>
          split at hr
          next hsome =>
            obtain rfl := Option.some.inj hr
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
            rw [hp, chain_eq (by simp) (w := u) (by simpa using hu)]
          next => cases hr
      rw [chain_eq hs hw0, hm, hme]
      exact LogosFacts.value_rel_refl _
    next => cases hr
  next => cases hr

theorem wholeEquiv [LogosFacts] {n m : Node} (h : WholeOk n m) (hn : n.WellTyped) : n.Equiv m := by
  obtain ⟨w, hw, rfl, ht⟩ := h
  rw [Node.smtTypeF_eq, Node.smtTypeF_eq] at ht
  refine (Node.equiv_iff _ _).2 ⟨hn, ht, fun M hM => ?_⟩
  obtain ⟨x, hx⟩ := evalWord hM hw
  rw [eval_extract w 0 (w + 1) (by omega) (by omega) hx, hx]
  rw [binary_eq _ x rfl fun i hi => by simp [hi]]
  exact LogosFacts.value_rel_refl _

end Telos.ConcatMerge
