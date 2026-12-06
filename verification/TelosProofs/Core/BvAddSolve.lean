import TelosProofs.Core.Congruence
import TelosProofs.Core.Template
import Telos.Core.BvAddSolve
import Mathlib.Data.Int.ModEq

/-! Soundness of isolating a summand in a modular equality. -/

namespace Telos.BvAddSolve

open Eo Smtm SmtEval Node Template

private noncomputable def payload (M : SmtModel) (t : Node) : Int :=
  match __smtx_model_eval M t.toSmt with
  | .Binary _ i => i
  | _ => 0

private theorem evalPayload [LogosFacts] (M : SmtModel) (hM : model_wf M)
    {w : Nat} {t : Node} (ht : t.smtType = .BitVec w) :
    __smtx_model_eval M t.toSmt = .Binary w (payload M t) ∧
      payload M t = payload M t % (2 : Int) ^ w := by
  obtain ⟨v, hv, hm⟩ := LogosFacts.eval_bv M t.toSmt w hM ht
  exact ⟨by simp [payload, hv], by simpa [payload, hv] using hm⟩

private theorem evalZero (M : SmtModel) (w : Nat) :
    __smtx_model_eval M (SmtTerm.Binary w 0) = .Binary w 0 := by
  rw [__smtx_model_eval.eq_def]

private theorem evalSumChain [LogosFacts] (w : Nat) (M : SmtModel) (hM : model_wf M) :
    ∀ ts : List Node, (∀ t ∈ ts, t.smtType = .BitVec w) →
      __smtx_model_eval M (__eo_to_smt (eoRightAssocNil .bvadd (.Binary w 0) (ts.map Node.toEo))) =
        .Binary w ((ts.map (payload M)).sum % (2 : Int) ^ w)
  | [], _ => by
    simpa only [List.map_nil, List.sum_nil, Int.zero_emod, eoRightAssocNil, __eo_to_smt] using evalZero M w
  | t :: ts, ht => by
    simp only [List.map_cons, List.sum_cons, eoRightAssocNil]
    change __smtx_model_eval M (.bvadd t.toSmt
      (__eo_to_smt (eoRightAssocNil .bvadd (.Binary w 0) (ts.map Node.toEo)))) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [(evalPayload M hM (ht t (by simp))).1,
      evalSumChain w M hM ts (fun u hu => ht u (by simp [hu]))]
    simp [__smtx_model_eval_bvadd, native_mod_total, native_zplus, native_int_pow2,
      native_zexp_total, show ¬ (w : Int) < 0 by omega]

private theorem evalSum [LogosFacts] (w : Nat) (M : SmtModel) (hM : model_wf M) :
    ∀ ts : List Node, (∀ t ∈ ts, t.smtType = .BitVec w) →
      __smtx_model_eval M (sum w ts).toSmt = .Binary w ((ts.map (payload M)).sum % (2 : Int) ^ w)
  | [], _ => by
    simpa only [sum, Node.toSmt, Node.toEo, Const.toEo, __eo_to_smt,
      List.map_nil, List.sum_nil, Int.zero_emod] using evalZero M w
  | [t], ht => by
    obtain ⟨h, hmod⟩ := evalPayload M hM (ht t (by simp))
    simpa only [sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, ← hmod] using h
  | a :: b :: ts, ht => by
    have ha : __smtx_typeof (__eo_to_smt a.toEo) = .BitVec w := ht a (by simp)
    have h : (sum w (a :: b :: ts)).toEo =
        eoRightAssocNil .bvadd (.Binary w 0) ((a :: b :: ts).map Node.toEo) := by
      change (Node.app (.kind .BITVECTOR_ADD) (a :: b :: ts).toArray).toEo = _
      rw [Node.toEo_app]
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, typedNilOfType, ha]
    unfold Node.toSmt
    rw [h]
    exact evalSumChain w M hM _ ht

private theorem evalSub (M : SmtModel) (x y : Node) (w : Nat) (a b : Int)
    (hx : __smtx_model_eval M x.toSmt = .Binary w a)
    (hy : __smtx_model_eval M y.toSmt = .Binary w b) :
    __smtx_model_eval M (mkNode .BITVECTOR_SUB #[x, y]).toSmt =
      .Binary w ((a - b) % (2 : Int) ^ w) := by
  unfold Node.toSmt
  rw [mkNode, toEo_spine2 (op := .bvsub) rfl]
  change __smtx_model_eval M (.bvsub x.toSmt y.toSmt) = _
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hx, hy]
  simp [__smtx_model_eval_bvsub, __smtx_model_eval_bvadd, __smtx_model_eval_bvneg,
    native_mod_total, native_zplus, native_zneg, native_int_pow2, native_zexp_total,
    show ¬ (w : Int) < 0 by omega, Int.sub_eq_add_neg]

private theorem evalEq (M : SmtModel) (a b : Node) :
    __smtx_model_eval M (eqNode a b).toSmt =
      __smtx_model_eval_eq (__smtx_model_eval M a.toSmt) (__smtx_model_eval M b.toSmt) := by
  unfold Node.toSmt
  rw [toEo_eq]
  exact model_eval_eq_eq M _ _

private theorem isolate {a b s p : Int} (ha : a = a % p) (hb : b = b % p) :
    ((a + s) % p = b) ↔ (a = (b - s) % p) := by
  calc
    _ ↔ a + s ≡ b [ZMOD p] := by unfold Int.ModEq; rw [← hb]
    _ ↔ a ≡ b - s [ZMOD p] :=
      ⟨fun h => by simpa using h.sub (Int.ModEq.refl s),
        fun h => by simpa using h.add (Int.ModEq.refl s)⟩
    _ ↔ _ := by unfold Int.ModEq; rw [← ha]

theorem equiv [LogosFacts] {w : Nat} {before : List Node} {x : Node}
    {after : List Node} {r n m : Node} (h : Ok w before x after r n m) : n.Equiv m := by
  obtain ⟨rfl, rfl, _, ht, hn, hm⟩ := h
  rw [smtTypeF_eq] at hn hm
  refine (Node.equiv_iff _ _).2 ⟨by unfold Node.WellTyped; rw [hn]; simp, hn.trans hm.symm, ?_⟩
  intro M hM
  have ty (t : Node) (h : t ∈ x :: r :: before ++ after) : t.smtType = .BitVec w := by
    rw [← smtTypeF_eq]
    exact ht t h
  have htySum : ∀ t ∈ before ++ x :: after, t.smtType = .BitVec w := by
    intro t h
    apply ty
    simpa only [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm] using
      (Or.inr h : t = r ∨ t ∈ before ++ x :: after)
  have htyRest : ∀ t ∈ before ++ after, t.smtType = .BitVec w := fun t h => ty t (by simp [h])
  obtain ⟨hx, hxm⟩ := evalPayload M hM (ty x (by simp))
  obtain ⟨hr, hrm⟩ := evalPayload M hM (ty r (by simp))
  unfold lhs rhs difference
  rw [evalEq, evalEq, evalSum w M hM _ htySum, hx, hr,
    evalSub M _ _ w _ _ hr (evalSum w M hM _ htyRest)]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    Int.sub_emod_emod, __smtx_model_eval_eq, native_veq, SmtValue.Binary.injEq, true_and]
  rw [show (before.map (payload M)).sum + (payload M x + (after.map (payload M)).sum) =
      payload M x + ((before.map (payload M)).sum + (after.map (payload M)).sum) by omega]
  rw [decide_eq_decide.2 (isolate hxm hrm)]
  exact LogosFacts.value_rel_refl _

end Telos.BvAddSolve
