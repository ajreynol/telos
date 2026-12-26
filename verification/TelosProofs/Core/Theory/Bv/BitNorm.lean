import TelosProofs.Core.Theory.Bv.BitOp

/-! Soundness of `SemProc.bvBitNorm`: equal sets of literals have equal values. -/

open Eo Smtm SmtEval

namespace Telos.BitNorm

open BvEval ExtractConcat

private noncomputable def litVal (M : SmtModel) (w : Nat) (l : Node × Bool) : BitVec w :=
  if l.2 then ~~~(val M w l.1) else val M w l.1

/-- The value of a constant and literals. -/
private noncomputable def total (op : BitOp) (M : SmtModel) {w : Nat} (s : Lits w) : BitVec w :=
  op.eval s.1 (s.2.foldr (fun l a => op.eval (litVal M w l) a) (op.unit w))

private theorem lit_cases (c : Node) :
    (∃ x, c = .app (.kind .BITVECTOR_NOT) #[x] ∧ lit c = (x, true)) ∨ lit c = (c, false) := by
  fun_cases lit c
  case case1 cs x _ he => exact .inl ⟨x, he, ite_eq_left he⟩
  case case2 cs x _ he => exact .inr (ite_eq_right he)
  all_goals exact .inr rfl

private theorem lit_val [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} {c : Node}
    (hl : width? (lit c).1 = some w) : val M w c = litVal M w (lit c) := by
  rcases lit_cases c with ⟨x, hc, h⟩ | h
  · rw [h] at hl ⊢
    rw [hc, val_eq (eval_notNode (eval_val hM hl))]
    rfl
  · rw [h]
    rfl

private theorem collect_sound [LogosFacts] (op : BitOp) {M : SmtModel} (hM : model_wf M) {w : Nat} :
    ∀ {cs : List Node} {s : Lits w}, collect op w cs = some s →
    (∀ c ∈ cs, width? c = some w) ∧ op.fold M w cs = total op M s
  | [], s, h => by
    obtain rfl := Option.some.inj h
    exact ⟨by simp, (op.eval_unit _).symm⟩
  | c :: cs, s, h => by
    unfold collect at h
    split at h
    next k ls hcs =>
      obtain ⟨hw, hv⟩ := collect_sound op hM hcs
      split at h
      next hc =>
        refine ⟨fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ hc) (hw d), ?_⟩
        change op.eval (val M w c) (op.fold M w cs) = _
        rw [hv]
        split at h
        next j v =>
          obtain rfl := Option.some.inj h
          have : val M w (Node.const (.bitVector j v)) = BitVec.ofInt w v := by
            unfold val
            rw [smt_bin, evalBin]
          rw [this]
          exact (op.eval_assoc _ _ _).symm
        next =>
          split at h
          next hl =>
            obtain rfl := Option.some.inj h
            rw [lit_val hM hl]
            simp only [total, List.foldr_cons]
            rw [← op.eval_assoc, op.eval_comm _ k, op.eval_assoc]
          next => cases h
      next => cases h
    next => cases h

private theorem single_sound [LogosFacts] (op : BitOp) {M : SmtModel} (hM : model_wf M) {w : Nat}
    {n : Node} (h : width? n = some w) :
    __smtx_model_eval M n.toSmt = .Binary w (op.fold M w [n]).toNat :=
  (eval_val hM h).trans (by simp [BitOp.fold, op.eval_unit])

private theorem operands_sound [LogosFacts] (op : BitOp) {M : SmtModel} (hM : model_wf M) {w : Nat}
    {n : Node} (h : ∀ c ∈ operands op n, width? c = some w) :
    __smtx_model_eval M n.toSmt = .Binary w (op.fold M w (operands op n)).toNat := by
  revert h
  fun_cases operands op n
  case case1 cs hs =>
    intro h
    obtain ⟨rfl, hs⟩ := hs
    exact op.eval_app hs (h _ (by simp)) fun c hc => eval_val hM (h c hc)
  all_goals exact fun h => single_sound op hM (h _ (by simp))

private theorem and_bit (M : SmtModel) {w : Nat} (ls : List (Node × Bool)) {i : Nat} (hi : i < w) :
    (ls.foldr (fun l a => BitOp.and.eval (litVal M w l) a) (BitOp.and.unit w)).getLsbD i = true ↔
      ∀ l ∈ ls, (litVal M w l).getLsbD i = true := by
  induction ls with
  | nil => simp [BitOp.unit, hi]
  | cons l ls ih => simp only [List.foldr_cons, BitOp.eval, BitVec.getLsbD_and, Bool.and_eq_true,
      List.forall_mem_cons] at ih ⊢; rw [ih]

private theorem or_bit (M : SmtModel) {w : Nat} (ls : List (Node × Bool)) {i : Nat} :
    (ls.foldr (fun l a => BitOp.or.eval (litVal M w l) a) (BitOp.or.unit w)).getLsbD i = true ↔
      ∃ l ∈ ls, (litVal M w l).getLsbD i = true := by
  induction ls with
  | nil => simp [BitOp.unit]
  | cons l ls ih => simp only [List.foldr_cons, BitOp.eval, BitVec.getLsbD_or, Bool.or_eq_true,
      List.exists_mem_cons_iff] at ih ⊢; rw [ih]

/-- The same constant and literals, the same value. -/
private theorem total_congr {op : BitOp} (hop : op ≠ .xor) (M : SmtModel) {w : Nat} {s t : Lits w}
    (hk : s.1 = t.1) (h₁ : ∀ l ∈ s.2, l ∈ t.2) (h₂ : ∀ l ∈ t.2, l ∈ s.2) :
    total op M s = total op M t := by
  unfold total
  rw [hk]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Bool.eq_iff_iff]
  cases op with
  | xor => exact absurd rfl hop
  | and =>
    rw [and_bit M _ hi, and_bit M _ hi]
    exact ⟨fun h l hl => h l (h₂ l hl), fun h l hl => h l (h₁ l hl)⟩
  | or =>
    rw [or_bit, or_bit]
    exact ⟨fun ⟨l, hl, h⟩ => ⟨l, h₁ l hl, h⟩, fun ⟨l, hl, h⟩ => ⟨l, h₂ l hl, h⟩⟩

private theorem litVal_not (M : SmtModel) (w : Nat) (x : Node) (b : Bool) :
    litVal M w (x, !b) = ~~~(litVal M w (x, b)) := by
  cases b <;> simp [litVal]

private theorem isZero_sound {op : BitOp} (hop : op ≠ .xor) (M : SmtModel) {w : Nat} {s : Lits w}
    (h : isZero op s = true) : total op M s = ~~~(op.unit w) := by
  simp only [isZero, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Prod.exists,
    List.contains_iff_mem] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases h with h | ⟨x, b, h₁, h₂⟩
  · unfold total
    rw [h]
    cases op with
    | xor => exact absurd rfl hop
    | and => simp [BitOp.eval, BitOp.unit]
    | or => simp [BitOp.eval, BitOp.unit, hi]
  · have hn := congrArg (BitVec.getLsbD · i) (litVal_not M w x b)
    simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hn
    cases op with
    | xor => exact absurd rfl hop
    | and =>
      have : ¬ (total .and M s).getLsbD i = true := by
        unfold total
        simp only [BitOp.eval, BitVec.getLsbD_and, Bool.and_eq_true, not_and]
        intro _ h
        have hb := (and_bit M s.2 hi).1 h
        have e₁ := hb _ h₁
        have e₂ := hb _ h₂
        rw [hn, e₁] at e₂
        cases e₂
      simpa [BitOp.unit] using this
    | or =>
      have : (total .or M s).getLsbD i = true := by
        unfold total
        simp only [BitOp.eval, BitVec.getLsbD_or, Bool.or_eq_true]
        refine .inr ((or_bit M s.2).2 ?_)
        cases e : (litVal M w (x, b)).getLsbD i
        · exact ⟨_, h₂, by rw [hn, e]; rfl⟩
        · exact ⟨_, h₁, e⟩
      rw [this]
      simp [BitOp.unit, hi]

theorem equiv [LogosFacts] {op : BitOp} {n m : Node} (h : Ok op n m) (hn : n.WellTyped) :
    n.Equiv m := by
  unfold Ok check at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hop, h⟩ := h
  split at h
  · cases h
  next w hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, h⟩ := h
    refine (Node.equiv_iff _ _).2 ⟨hn, (width_type hw).trans (width_type hm).symm, fun M hM => ?_⟩
    split at h
    next s hs =>
      obtain ⟨cs, hcs, h⟩ := List.any_eq_true.1 h
      split at h
      swap
      · cases h
      next t ht =>
      obtain ⟨hwn, hvn⟩ := collect_sound op hM hs
      obtain ⟨hwm, hvm⟩ := collect_sound op hM ht
      have he : __smtx_model_eval M m.toSmt = .Binary w (op.fold M w cs).toNat := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
        rcases hcs with rfl | rfl
        · exact operands_sound op hM hwm
        · exact single_sound op hM hm
      have : total op M s = total op M t := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.contains_iff_mem] at h
        rcases h with ⟨⟨hk, h₁⟩, h₂⟩ | ⟨h₁, h₂⟩
        · exact total_congr hop M hk h₁ h₂
        · rw [isZero_sound hop M h₁, isZero_sound hop M h₂]
      rw [operands_sound op hM hwn, he, hvn, hvm, this]
      exact LogosFacts.value_rel_refl _
    next => cases h

end Telos.BitNorm
