import TelosProofs.Core.Step.Semantic
import TelosProofs.Core.Theory.Bv.Eval
import Telos.Core.Theory.Bv.ExtractConcat

/-! Soundness of `SemProc.bvExtractConcat`: an extract of a concatenation is the
concatenation of the extracts of its children. -/

open Eo Smtm SmtEval

namespace Telos.ExtractConcat

open BvEval

theorem width_type {n : Node} {w : Nat} (h : width? n = some w) : n.smtType = .BitVec w := by
  unfold width? at h
  split at h
  · rename_i w' ht
    obtain rfl := Option.some.inj h
    rwa [Node.smtTypeF_eq] at ht
  · cases h

/-- A well-typed word has a `BitVec` value. -/
theorem evalWord [LogosFacts] {M : SmtModel} (hM : model_wf M) {n : Node} {w : Nat}
    (h : width? n = some w) : ∃ x : BitVec w, __smtx_model_eval M n.toSmt = .Binary w x.toNat := by
  obtain ⟨p, hp, hm⟩ := LogosFacts.eval_bv M _ w hM (width_type h)
  refine ⟨BitVec.ofInt w p, ?_⟩
  rw [hp, BitVec.toNat_ofInt]
  congr 1
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  push_cast
  exact hm

/-- The CPC chain of a concatenation. -/
abbrev chain (cs : List Node) : SmtTerm :=
  __eo_to_smt (eoRightAssocNil .concat (.Binary 0 0) (cs.map Node.toEo))

theorem eval_cons {M : SmtModel} {c : Node} {cs : List Node} {w v : Nat} {x : BitVec w}
    {y : BitVec v} (hx : __smtx_model_eval M c.toSmt = .Binary w x.toNat)
    (hy : __smtx_model_eval M (chain cs) = .Binary v y.toNat) :
    __smtx_model_eval M (chain (c :: cs)) = .Binary (w + v) (x ++ y).toNat := by
  change __smtx_model_eval M (.concat c.toSmt (chain cs)) = _
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hx, hy]
  exact evalBvConcat _ _

theorem binary_eq {a b : Nat} (x : BitVec a) (y : BitVec b) (h : a = b)
    (hb : ∀ i, i < a → x.getLsbD i = y.getLsbD i) :
    SmtValue.Binary a x.toNat = .Binary b y.toNat := by
  subst h
  rw [BitVec.eq_of_getLsbD_eq hb]

theorem eval_extract {M : SmtModel} {c : Node} {v : Nat} {x : BitVec v} (hi lo w : Nat)
    (h : hi + 1 - lo = w) (hlo : lo ≤ hi + 1)
    (hx : __smtx_model_eval M c.toSmt = .Binary v x.toNat) :
    __smtx_model_eval M (extractNode hi lo c).toSmt = .Binary w (x.extractLsb' lo w).toNat := by
  have hto : (extractNode hi lo c).toSmt = .extract (.Numeral hi) (.Numeral lo) c.toSmt := by
    unfold extractNode Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]
    rfl
  rw [hto, __smtx_model_eval.eq_def]
  simp only [__smtx_model_eval, hx]
  have := evalBvExtract x hi lo w (by omega) (by omega)
  simpa using this

/-- The chain of the parts has the bits from `hi` down to `lo`, those that there are. -/
private theorem parts_sound [LogosFacts] {M : SmtModel} (hM : model_wf M) {hi lo : Nat} (hl : lo ≤ hi) :
    ∀ {cs : List Node} {v : Nat} {ps : List Node}, parts hi lo cs = some (v, ps) →
    ∃ x : BitVec v, __smtx_model_eval M (chain cs) = .Binary v x.toNat ∧
      __smtx_model_eval M (chain ps) =
        .Binary (min (hi + 1) v - lo : Nat) (x.extractLsb' lo (min (hi + 1) v - lo)).toNat ∧
      ∀ p, ps = [p] → __smtx_model_eval M p.toSmt =
        .Binary (min (hi + 1) v - lo : Nat) (x.extractLsb' lo (min (hi + 1) v - lo)).toNat
  | [], v, ps, h => by
    simp only [parts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨0#0, evalBin M 0 0, ?_, by simp⟩
    rw [show chain [] = .Binary 0 0 from rfl, evalBin]
    simp [BitVec.toNat_of_zero_length]
  | c :: cs, v, ps, h => by
    unfold parts at h
    split at h
    next v₀ ps₀ w h₀ hw =>
      obtain ⟨y, hy, hps, h1⟩ := parts_sound hM hl h₀
      obtain ⟨x, hx⟩ := evalWord hM hw
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      refine ⟨x ++ y, eval_cons hx hy, ?_⟩
      split at h
      next hskip =>
        subst h
        have he : SmtValue.Binary (min (hi + 1) v₀ - lo : Nat)
              (y.extractLsb' lo (min (hi + 1) v₀ - lo)).toNat =
            .Binary (min (hi + 1) (w + v₀) - lo : Nat)
              ((x ++ y).extractLsb' lo (min (hi + 1) (w + v₀) - lo)).toNat := by
          refine binary_eq _ _ (by omega) fun i hi' => ?_
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
          rw [ite_eq_left (by omega : lo + i < v₀)]
          simp [show i < min (hi + 1) v₀ - lo from hi', show i < min (hi + 1) (w + v₀) - lo by omega]
        exact ⟨hps.trans he, fun p hp => (h1 p hp).trans he⟩
      next hkeep =>
        subst h
        push Not at hkeep
        have hpart := eval_extract (M := M) (min hi (w + v₀ - 1) - v₀) (lo - v₀)
          (min hi (w + v₀ - 1) - v₀ + 1 - (lo - v₀)) rfl (by omega) hx
        have he : SmtValue.Binary
              ((min hi (w + v₀ - 1) - v₀ + 1 - (lo - v₀)) + (min (hi + 1) v₀ - lo) : Nat)
              (x.extractLsb' (lo - v₀) (min hi (w + v₀ - 1) - v₀ + 1 - (lo - v₀)) ++
                y.extractLsb' lo (min (hi + 1) v₀ - lo)).toNat =
            .Binary (min (hi + 1) (w + v₀) - lo : Nat)
              ((x ++ y).extractLsb' lo (min (hi + 1) (w + v₀) - lo)).toNat := by
          refine binary_eq _ _ (by omega) fun i hi' => ?_
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
          have h₁ : i < min (hi + 1) (w + v₀) - lo := by omega
          by_cases hc : i < min (hi + 1) v₀ - lo
          · simp [hc, h₁, show lo + i < v₀ by omega]
          · rw [ite_eq_right hc, ite_eq_right (by omega : ¬ lo + i < v₀)]
            simp [h₁, show i - (min (hi + 1) v₀ - lo) < min hi (w + v₀ - 1) - v₀ + 1 - (lo - v₀) by omega,
              show lo - v₀ + (i - (min (hi + 1) v₀ - lo)) = lo + i - v₀ by omega]
        refine ⟨by simpa using (eval_cons hpart hps).trans (by simpa using he), fun p hp => ?_⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj hp
        have hz : min (hi + 1) v₀ - lo = 0 := by
          have : __smtx_model_eval M (chain []) = .Binary 0 0 := evalBin M 0 0
          rw [this] at hps
          exact_mod_cast (SmtValue.Binary.inj hps).1.symm
        refine hpart.trans ((binary_eq _ _ (by omega) fun i hi' => ?_).trans he)
        simp only [BitVec.getLsbD_append, hz]
        simp
    next => cases h

theorem chain_eq {cs : Array Node} (hs : 2 ≤ cs.size) {w : Nat} (h : width? cs[0] = some w) :
    (Node.app (.kind .BITVECTOR_CONCAT) cs).toSmt = chain cs.toList := by
  unfold Node.toSmt
  rw [toEo_chain cs hs (op := .concat) rfl, Node.typedNil_eq, Node.termTy_toEo, width_type h]
  rfl

theorem equiv [LogosFacts] {hi lo : Int} {cs : Array Node} {n m : Node} (h : Ok hi lo cs n m)
    (hn : n.WellTyped) : n.Equiv m := by
  obtain ⟨rfl, hr, ht⟩ := h
  rw [Node.smtTypeF_eq, Node.smtTypeF_eq] at ht
  refine (Node.equiv_iff _ _).2 ⟨hn, ht, fun M hM => ?_⟩
  unfold rhs? at hr
  split at hr
  next hc =>
    obtain ⟨h0, hle, hs⟩ := hc
    split at hr
    next v ps hp =>
      split at hr
      next hv =>
        obtain ⟨x, hx, hps, h1⟩ := parts_sound hM (Int.toNat_le_toNat hle) hp
        -- the type of the first child gives the nil of the chain
        obtain ⟨w, hw⟩ : ∃ w, width? cs[0] = some w := by
          rcases cs with ⟨l⟩
          cases l with
          | nil => simp at hs
          | cons c l =>
            unfold parts at hp
            split at hp
            next hw => exact ⟨_, hw⟩
            next => cases hp
        have hl := eval_extract (M := M) hi.toNat lo.toNat (min (hi.toNat + 1) v - lo.toNat)
          (by omega) (by omega) (by rw [chain_eq hs hw]; exact hx)
        rw [show extractNode hi.toNat lo.toNat (.app (.kind .BITVECTOR_CONCAT) cs) =
            lhs hi lo cs by
          rw [extractNode, lhs, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (h0.trans hle)]] at hl
        have hm : __smtx_model_eval M m.toSmt = .Binary (min (hi.toNat + 1) v - lo.toNat : Nat)
            (x.extractLsb' lo.toNat (min (hi.toNat + 1) v - lo.toNat)).toNat := by
          unfold join at hr
          split at hr
          · cases hr
          · obtain rfl := Option.some.inj hr
            exact h1 _ rfl
          next p q ps =>
            split at hr
            next hsome =>
              obtain rfl := Option.some.inj hr
              obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
              rw [chain_eq (by simp) (w := u) (by simpa using hu)]
              exact hps
            next => cases hr
        rw [hl, hm]
        exact LogosFacts.value_rel_refl _
      next => cases hr
    next => cases hr
  next => cases hr

end Telos.ExtractConcat
