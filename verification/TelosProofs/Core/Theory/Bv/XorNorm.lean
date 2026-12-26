import TelosProofs.Core.Theory.Bv.ExtractConcat
import Telos.Core.Theory.Bv.XorNorm

/-! Soundness of `SemProc.bvXorNorm`: equal sums have equal values. -/

open Eo Smtm SmtEval

namespace Telos.XorNorm

open BvEval ExtractConcat

/-- The value of a term of width `w`. -/
private noncomputable def val (M : SmtModel) (w : Nat) (n : Node) : BitVec w :=
  match __smtx_model_eval M n.toSmt with
  | .Binary _ p => BitVec.ofInt w p
  | _ => 0

private theorem val_eq {M : SmtModel} {w : Nat} {n : Node} {x : BitVec w}
    (h : __smtx_model_eval M n.toSmt = .Binary w x.toNat) : val M w n = x := by
  unfold val
  rw [h]
  exact ofInt_toNat x

private theorem eval_val [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} {n : Node}
    (h : width? n = some w) : __smtx_model_eval M n.toSmt = .Binary w (val M w n).toNat := by
  obtain ⟨x, hx⟩ := evalWord hM h
  rw [val_eq hx, hx]

private noncomputable def xors (M : SmtModel) (w : Nat) (xs : List Node) : BitVec w :=
  xs.foldr (fun x a => val M w x ^^^ a) 0#w

/-- The value of a sum. -/
private noncomputable def total (M : SmtModel) {w : Nat} (s : Sum w) : BitVec w := s.1 ^^^ xors M w s.2

private theorem xors_erase {M : SmtModel} {w : Nat} {x : Node} :
    ∀ {xs : List Node}, x ∈ xs → xors M w (xs.erase x) = val M w x ^^^ xors M w xs
  | y :: ys, h => by
    by_cases hy : y = x
    · subst hy
      simp [xors, ← BitVec.xor_assoc]
    · have hm : x ∈ ys := (List.mem_cons.1 h).resolve_left fun h => hy h.symm
      rw [List.erase_cons_tail (by simpa using hy)]
      change val M w y ^^^ xors M w (ys.erase x) = val M w x ^^^ (val M w y ^^^ xors M w ys)
      rw [xors_erase hm, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (val M w y)]

private theorem xors_toggle (M : SmtModel) (w : Nat) (x : Node) (xs : List Node) :
    xors M w (toggle x xs) = val M w x ^^^ xors M w xs := by
  unfold toggle
  split
  · exact xors_erase ‹_›
  · rfl

private theorem xors_toggles (M : SmtModel) (w : Nat) (ys : List Node) :
    ∀ xs : List Node, xors M w (xs.foldr toggle ys) = xors M w xs ^^^ xors M w ys
  | [] => by simp [xors]
  | x :: xs => by
    rw [List.foldr_cons, xors_toggle, xors_toggles M w ys xs, ← BitVec.xor_assoc]
    rfl

private theorem negated_eq {n x : Node} (h : negated? n = some x) : n = notNode x := by
  unfold negated? at h
  split at h
  · simpa using (Option.filter_eq_some_iff.1 h).2
  · cases h

private theorem eval_not {M : SmtModel} {x : Node} {w : Nat} {a : BitVec w}
    (h : __smtx_model_eval M x.toSmt = .Binary w a.toNat) :
    __smtx_model_eval M (notNode x).toSmt = .Binary w (~~~a).toNat := by
  have hto : (notNode x).toSmt = .bvnot x.toSmt := by
    unfold notNode Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
    rfl
  rw [hto, __smtx_model_eval.eq_def]
  simp only [h]
  exact evalBvNot a

private theorem leaf_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} {c : Node}
    {s : Sum w} (h : leaf w c = some s) :
    __smtx_model_eval M c.toSmt = .Binary w (total M s).toNat := by
  unfold leaf at h
  split at h
  next hw =>
    split at h
    next j v =>
      obtain rfl := Option.some.inj h
      have hv := eval_val hM hw
      rw [hv]
      have hc : __smtx_model_eval M (Node.const (.bitVector j v)).toSmt = .Binary j v := by
        rw [smt_bin, evalBin]
      have : val M w (Node.const (.bitVector j v)) = BitVec.ofInt w v := by
        unfold val; rw [hc]
      rw [this]
      simp [total, xors]
    next =>
      split at h
      next x hn =>
        split at h
        next hx =>
          obtain rfl := Option.some.inj h
          rw [negated_eq hn, eval_not (eval_val hM hx)]
          simp [total, xors, BitVec.allOnes_xor]
        next => cases h
      next =>
        obtain rfl := Option.some.inj h
        rw [eval_val hM hw]
        simp [total, xors]
  next => cases h

private theorem sum_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} :
    ∀ {cs : List Node} {s : Sum w}, sum w cs = some s →
    __smtx_model_eval M (__eo_to_smt (eoRightAssocNil .bvxor (.Binary w 0) (cs.map Node.toEo))) =
      .Binary w (total M s).toNat
  | [], s, h => by
    obtain rfl := Option.some.inj h
    change __smtx_model_eval M (.Binary w 0) = _
    rw [evalBin]
    simp [total, xors]
  | c :: cs, s, h => by
    unfold sum at h
    split at h
    next k xs l ys hc hcs =>
      obtain rfl := Option.some.inj h
      change __smtx_model_eval M (.bvxor c.toSmt (__eo_to_smt _)) = _
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [leaf_sound hM hc, sum_sound hM hcs, evalBvXor]
      congr 3
      simp only [total, xors_toggles]
      rw [BitVec.xor_assoc, BitVec.xor_assoc, ← BitVec.xor_assoc (xors M w xs),
        BitVec.xor_comm (xors M w xs) l, BitVec.xor_assoc]
    next => cases h

private theorem ofXor_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} {n : Node}
    {s : Sum w} (h : ofXor w n = some s) :
    __smtx_model_eval M n.toSmt = .Binary w (total M s).toNat := by
  unfold ofXor at h
  split at h
  next cs =>
    split at h
    next hs =>
      have hw : width? cs[0] = some w := by
        rcases cs with ⟨l⟩
        cases l with
        | nil => simp at hs
        | cons c l =>
          simp only [sum] at h
          split at h
          next hc _ =>
            unfold leaf at hc
            split at hc
            · assumption
            · cases hc
          next => cases h
      unfold Node.toSmt
      rw [toEo_chain cs hs (op := .bvxor) rfl, Node.typedNil_eq, Node.termTy_toEo, width_type hw]
      exact sum_sound hM h
    next => cases h
  next => exact leaf_sound hM h

private theorem ofNode_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} {n : Node}
    {s : Sum w} (h : ofNode w n = some s) :
    __smtx_model_eval M n.toSmt = .Binary w (total M s).toNat := by
  unfold ofNode at h
  split at h
  next x hn =>
    obtain ⟨⟨k, xs⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [negated_eq hn, eval_not (ofXor_sound hM hx)]
    congr 3
    simp only [total]
    rw [← BitVec.allOnes_xor, ← BitVec.allOnes_xor (x := k), BitVec.xor_assoc]
  next => exact ofXor_sound hM h

theorem equiv [LogosFacts] {n m : Node} (h : Ok n m) (hn : n.WellTyped) : n.Equiv m := by
  unfold Ok check at h
  split at h
  · cases h
  next w hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, h⟩ := h
    refine (Node.equiv_iff _ _).2 ⟨hn, (width_type hw).trans (width_type hm).symm, fun M hM => ?_⟩
    split at h
    next k xs hx =>
      obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
      split at h
      swap
      · cases h
      next l ys =>
      have hy : __smtx_model_eval M m.toSmt = .Binary w (total M (l, ys)).toNat := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with hs | hs
        · exact ofNode_sound hM hs.symm
        · exact leaf_sound hM hs.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨rfl, h⟩ := h
      have hz : xors M w xs ^^^ xors M w ys = 0#w := by rw [← xors_toggles, h]; rfl
      rw [ofNode_sound hM hx, hy]
      simp only [total, BitVec.xor_eq_zero_iff.1 hz]
      exact LogosFacts.value_rel_refl _
    next => cases h

end Telos.XorNorm
