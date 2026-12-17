import Telos.Core.Theory.Strings.SeqNe
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Strings.StrSplit

/-! Equal sequence values have equal lengths and agree at every position. -/

open Eo Smtm SmtEval

namespace Telos.SeqNe

open Node StrSplitProof

private noncomputable abbrev eval (M : SmtModel) (x : Node) := __smtx_model_eval M x.toSmt

/-- A concatenation tail need not be checked separately. If malformed, it
produces NotValue, which is impossible at the well-typed root. -/
private def Represents (v : SmtValue) (xs : List SmtValue) : Prop :=
  v ≠ .NotValue → ∃ s, v = .Seq s ∧ native_unpack_seq s = xs

private theorem empty (M : SmtModel) (T : Term) :
    Represents (__smtx_model_eval M (__eo_to_smt (.UOp1 .seq_empty T))) [] := by
  rw [__eo_to_smt]
  unfold __eo_to_smt_seq_empty
  split
  · rw [__smtx_model_eval.eq_def]
    exact fun _ => ⟨_, rfl, rfl⟩
  · rw [__smtx_model_eval.eq_def]
    exact fun h => absurd rfl h

private theorem nil (M : SmtModel) (T : SmtType) :
    Represents (__smtx_model_eval M (__eo_to_smt (typedNilOfType .str_concat T))) [] := by
  have stuck : Represents (__smtx_model_eval M (__eo_to_smt .Stuck)) [] := by
    change Represents (__smtx_model_eval M SmtTerm.None) []
    rw [__smtx_model_eval.eq_def]
    exact fun h => absurd rfl h
  cases T <;> try exact stuck
  rename_i E
  by_cases h : E = .Char
  · subst E
    change Represents (__smtx_model_eval M (.String [])) []
    rw [eval_empty]
    exact fun _ => ⟨_, rfl, rfl⟩
  · rw [AciProof.typedNil_seq h]
    exact empty M _

private theorem unit (M : SmtModel) {c x : Node} (hc : element? c = some x) :
    eval M c = .Seq (.cons (eval M x) (.empty (__smtx_typeof_value (eval M x)))) := by
  unfold element? at hc
  split at hc
  · split at hc
    · obtain rfl := Option.some.inj hc
      unfold eval Node.toSmt
      rw [Template.toEo_spine1 (op := .seq_unit) rfl]
      rw [__eo_to_smt, __smtx_model_eval.eq_def]
    · cases hc
  · cases hc

private theorem cons {v : SmtValue} {xs : List SmtValue} (h : Represents v xs) (x : SmtValue) :
    Represents (__smtx_model_eval_str_concat (.Seq (.cons x (.empty (__smtx_typeof_value x)))) v)
      (x :: xs) := by
  intro hn
  obtain ⟨s, rfl, hs⟩ := h (by intro hv; subst v; exact hn rfl)
  rw [__smtx_model_eval_str_concat]
  refine ⟨_, rfl, ?_⟩
  rw [unpack_pack, native_seq_concat, hs]
  rfl

private theorem chain (M : SmtModel) (T : SmtType) {cs xs : List Node}
    (h : cs.mapM element? = some xs) :
    Represents (__smtx_model_eval M (__eo_to_smt (eoRightAssocNil .str_concat
      (typedNilOfType .str_concat T) (cs.map Node.toEo)))) (xs.map (eval M)) := by
  induction cs generalizing xs with
  | nil =>
    simp at h
    subst xs
    exact nil M _
  | cons c cs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, ys, hy, rfl⟩ := h
    rw [List.map_cons, eoRightAssocNil, eoApp2]
    change Represents (__smtx_model_eval M (.str_concat c.toSmt _)) _
    have hu := unit M hx
    unfold eval at hu
    rw [eval_str_concat, hu]
    exact cons (ih hy) _

private theorem elements (M : SmtModel) {a : Node} {xs : List Node}
    (ha : elements? a = some xs) : Represents (eval M a) (xs.map (eval M)) := by
  unfold elements? at ha
  split at ha
  · obtain rfl := Option.some.inj ha
    simp only [eval, Node.toSmt, Node.toEo, Const.toEo]
    exact empty M _
  · rename_i a b cs
    unfold eval Node.toSmt
    rw [Node.toEo_app]
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, typedNil, List.length_map,
      List.length_cons, List.headD, List.map_cons]
    simp only [show 2 ≤ cs.length + 1 + 1 by omega, ↓reduceIte]
    exact chain M _ ha
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [unit M hx]
    exact fun _ => ⟨_, rfl, rfl⟩

private theorem eval_eq (M : SmtModel) (x y : Node) :
    eval M (eqNode x y) = __smtx_model_eval_eq (eval M x) (eval M y) := by
  unfold eval eqNode mkNode
  rw [toSmt_eq2, model_eval_eq_eq]

private theorem agree [LogosFacts] (M : SmtModel) {xs ys : List Node} {p : Node}
    (h : difference? xs ys = some p) (he : xs.map (eval M) = ys.map (eval M)) :
    eval M p = .Boolean true := by
  induction xs generalizing ys with
  | nil => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at he
      rw [difference?] at h
      split at h
      · exact ih h he.2
      · obtain rfl := Option.some.inj h
        rw [eval_eq, he.1]
        exact LogosFacts.value_rel_refl _

private theorem valid [LogosFacts] (M : SmtModel) (hM : model_wf M) {a : Node}
    (h : a.WellTyped) : eval M a ≠ .NotValue := by
  have ht := LogosFacts.eval_typed M a.toSmt hM h
  intro e
  rw [show __smtx_model_eval M a.toSmt = .NotValue from e] at ht
  exact h ht.symm

theorem equiv [LogosFacts] {a b p : Node} (ht : (eqNode a b).smtTypeF = .Bool)
    (ha : a.WellTyped) (hb : b.WellTyped) (h : premise? a b = some p)
    (hp : p.Equiv mkFalse) : (eqNode a b).Equiv mkFalse := by
  have hf : mkFalse.toSmt = SmtTerm.Boolean false := by
    simp [mkFalse, Node.toSmt, Node.toEo, Const.toEo]; rfl
  rw [smtTypeF_eq] at ht
  refine (Node.equiv_iff _ _).2 ⟨by unfold WellTyped; rw [ht]; simp, ?_, fun M hM => ?_⟩
  · rw [hf, show __smtx_typeof (.Boolean false) = .Bool by rw [__smtx_typeof.eq_def]]
    exact ht
  simp only [premise?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hx, ys, hy, hd⟩ := h
  obtain ⟨u, hu, hxs⟩ := elements M hx (valid M hM ha)
  obtain ⟨v, hv, hys⟩ := elements M hy (valid M hM hb)
  have hfalse : __smtx_model_eval M mkFalse.toSmt = .Boolean false := by
    rw [hf, __smtx_model_eval.eq_def]
  have ne : u ≠ v := by
    intro e
    have he := hxs.symm.trans (e ▸ hys : native_unpack_seq u = ys.map (eval M))
    have hl : xs.length = ys.length := by simpa using congrArg List.length he
    simp only [hl, ↓reduceIte] at hd
    have htrue := agree M hd he
    have heq := ((Node.equiv_iff _ _).1 hp).2.2 M hM
    unfold eval at htrue
    rw [htrue, hfalse] at heq
    simp [SmtValueRel, __smtx_model_eval_eq, native_veq] at heq
  change SmtValueRel (eval M (eqNode a b)) _
  rw [eval_eq, hu, hv, hfalse]
  simp [SmtValueRel, __smtx_model_eval_eq, native_veq, ne]

end Telos.SeqNe
