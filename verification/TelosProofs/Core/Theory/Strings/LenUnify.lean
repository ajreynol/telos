import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.LenUnify
import TelosProofs.Core.Theory.Strings.StrSplit
import TelosProofs.Core.Theory.Strings.Entail
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Step.Tri

/-! A length bound transferred across the input equality forces each
marked component to be empty. With those components empty, the masked
concatenation and the original one have the same value. -/

namespace Telos.LenUnify

open Node Eo Smtm SmtEval ArithRedProof StrSplitProof

private noncomputable abbrev val (M : SmtModel) (x : Node) := __smtx_model_eval M x.toSmt
private abbrev Holds (M : SmtModel) (x : Node) := val M x = SmtValue.Boolean true

private theorem holdsEq [LogosFacts] (M : SmtModel) (a b : Node) :
    Holds M (eqNode a b) ↔ SmtValueRel (val M a) (val M b) := by
  unfold Holds val Node.toSmt
  rw [toEo_eqN]
  exact trueIn_mkEq_iff M a.toEo b.toEo

private theorem holdsMain [LogosFacts] (M : SmtModel) (c : LenUnify) (t : Node) :
    Holds M (c.equation t) ↔ SmtValueRel (val M c.x) (val M t) := by
  unfold equation
  split <;> rw [holdsEq]
  · exact ⟨LogosFacts.value_rel_symm _ _, LogosFacts.value_rel_symm _ _⟩

private theorem eqSeq {v : SmtValue} {s : SmtSeq} (h : SmtValueRel v (.Seq s)) :
    v = .Seq s := by
  cases v <;> simp [SmtValueRel, __smtx_model_eval_eq, native_veq] at h ⊢
  exact h

private theorem evalEmpty (M : SmtModel) :
    val M empty = .Seq (native_pack_seq .Char []) := by
  rw [val, empty, toSmt_string, eval_empty]

private theorem evalBound (M : SmtModel) (s t : Node) :
    val M (bound s t) = __smtx_model_eval_geq (val M s) (__smtx_model_eval_str_len (val M t)) := by
  have h : (LenConcat.lenNode t).toEo = .Apply (.UOp .str_len) t.toEo := toEo_k1 rfl t
  unfold val Node.toSmt bound
  rw [toEo_k2 (op := .geq) rfl, h]
  change __smtx_model_eval M (.geq s.toSmt (.str_len t.toSmt)) = _
  rw [EntailProof.eval_geq, EntailProof.eval_len]
  rfl

private theorem evalNotPos (M : SmtModel) (p : Node) :
    val M (notNode (positive p)) = __smtx_model_eval_not
      (__smtx_model_eval_gt (__smtx_model_eval_str_len (val M p)) (.Numeral 0)) := by
  have h : (LenConcat.lenNode p).toEo = .Apply (.UOp .str_len) p.toEo := toEo_k1 rfl p
  unfold val Node.toSmt positive
  rw [toEo_notN, toEo_k2 (op := .gt) rfl, h, EntailProof.toEo_int]
  change __smtx_model_eval M (.not (.gt (.str_len p.toSmt) (.Numeral 0))) = _
  rw [__smtx_model_eval.eq_def]
  change __smtx_model_eval_not (__smtx_model_eval M (.gt (.str_len p.toSmt) (.Numeral 0))) = _
  rw [__smtx_model_eval.eq_def]
  change __smtx_model_eval_not (__smtx_model_eval_gt (__smtx_model_eval M (.str_len p.toSmt))
    (__smtx_model_eval M (.Numeral 0))) = _
  rw [EntailProof.eval_len, EntailProof.eval_numeral]
  rfl

private theorem forceEmpty [LogosFacts] {M : SmtModel} (hM : model_wf M) {x y p s : Node}
    (hp : CompV M p) (hxy : val M x = val M y)
    (g : (bound s x).Equiv mkTrue) (z : (bound s y).Equiv (notNode (positive p))) :
    Holds M (eqNode p empty) := by
  have hg : SmtValueRel (val M (bound s x)) (val M mkTrue) := ((Node.equiv_iff _ _).1 g).2.2 M hM
  have hz : SmtValueRel (val M (bound s y)) (val M (notNode (positive p))) :=
    ((Node.equiv_iff _ _).1 z).2.2 M hM
  rw [evalBound, hxy, ← evalBound] at hg
  have hn := LogosFacts.value_rel_trans _ _ _ (LogosFacts.value_rel_symm _ _ hz) hg
  have ht : val M mkTrue = .Boolean true := by rw [val, toSmt_mkTrue, eval_true]
  obtain ⟨l, he⟩ : ∃ l, val M p = .Seq (native_pack_seq .Char l) := ⟨_, hp⟩
  rw [ht, evalNotPos, he] at hn
  cases l with
  | nil =>
    rw [holdsEq, he, evalEmpty]
    exact LogosFacts.value_rel_refl _
  | cons v vs =>
    simp [SmtValueRel, __smtx_model_eval_eq, native_veq, __smtx_model_eval_not, native_not,
      __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt, __smtx_model_eval_str_len,
      native_seq_len, unpack_pack] at hn


private theorem holdsAnd [LogosFacts] {M : SmtModel} (hM : model_wf M) (ts : List Node)
    (hs : 2 ≤ ts.length) (ht : (mkNode .AND ts.toArray).smtType = .Bool) :
    Holds M (mkNode .AND ts.toArray) ↔ ∀ t ∈ ts, Holds M t := by
  unfold smtType mkNode Node.toSmt at ht
  unfold Holds val mkNode Node.toSmt
  rw [toEo_and ts.toArray (by simpa using hs), List.toList_toArray] at ht ⊢
  rw [eval_andChain M hM _ ((typeof_andChain _).1 ht)]
  simp

private theorem holdsRhs [LogosFacts] {M : SmtModel} (hM : model_wf M) (c : LenUnify)
    (hne : (!c.zeros.isEmpty) = true) (ht : c.rhs.smtType = .Bool) :
    Holds M c.rhs ↔ SmtValueRel (val M c.x) (val M c.kept) ∧
      ∀ z ∈ c.zeros, Holds M (eqNode z.1 empty) := by
  unfold rhs
  rw [holdsAnd hM _ _ ht]
  · simp only [List.mem_cons, forall_eq_or_imp, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Array.mem_toList_iff, holdsMain]
  · have hn : c.zeros.size ≠ 0 := fun he => by
      rw [Array.isEmpty_iff_size_eq_zero.mpr he] at hne
      contradiction
    simp only [List.length_cons, List.length_map, Array.length_toList]
    omega

private theorem maskedEq [LogosFacts] {M : SmtModel} (c : LenUnify)
    (hz : ∀ z ∈ c.zeros, Holds M (eqNode z.1 empty)) :
    els M (c.parts.map Prod.fst) = els M (c.parts.map replace) := by
  unfold els
  rw [List.flatMap_map, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨p, _ | s⟩ hp
  · rfl
  · have hm : (p, s) ∈ c.zeros := by
      simp only [zeros, List.mem_toArray, List.mem_filterMap]
      exact ⟨_, hp, rfl⟩
    have he := (holdsEq M _ _).1 (hz _ hm)
    rw [evalEmpty] at he
    change L (val M p) = L (val M empty)
    rw [eqSeq he, evalEmpty]

private theorem component {M : SmtModel} {c : LenUnify}
    (h : ∀ p ∈ c.parts.map Prod.fst, CompV M p) {z : Node × Node} (hz : z ∈ c.zeros) :
    CompV M z.1 := by
  simp only [zeros, List.mem_toArray, List.mem_filterMap] at hz
  obtain ⟨⟨p, _ | s⟩, hp, he⟩ := hz
  · contradiction
  · obtain rfl := Option.some.inj he
    exact h _ (List.mem_map_of_mem hp)

theorem equiv [LogosFacts] (c : LenUnify) (hc : c.check = true)
    (g : ∀ i (hi : i < c.zeros.size), (bound c.zeros[i].2 c.x).WellTyped →
      (bound c.zeros[i].2 c.x).Equiv mkTrue)
    (z : ∀ i (hi : i < c.zeros.size), (bound c.zeros[i].2 c.y).WellTyped →
      (bound c.zeros[i].2 c.y).Equiv (notNode (positive c.zeros[i].1)))
    (k : c.masked.WellTyped → c.masked.Equiv c.kept) : c.lhs.Equiv c.rhs := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hy⟩, hm⟩, hl⟩, hr⟩, hne⟩, ht⟩ := hc
  have hl := checkedBool_sound hl
  have hr := checkedBool_sound hr
  have hm : c.masked.smtType = .Seq .Char := checkedType_sound hm
  have hy : c.y.smtType = .Seq .Char := checkedType_sound hy
  have hm' : c.masked.WellTyped := by simp [WellTyped, hm]
  have hy' : c.y.WellTyped := by simp [WellTyped, hy]
  refine (Node.equiv_iff _ _).2 ⟨by simp [WellTyped, hl], hl.trans hr.symm, fun M hM => ?_⟩
  obtain ⟨hp, ey⟩ := concat_eval M hM (as := c.parts.map Prod.fst) ha hy'
  have em := (concat_eval M hM (as := c.parts.map replace) hb hm').2
  change val M c.y = _ at ey
  change val M c.masked = _ at em
  have ek : SmtValueRel (val M c.masked) (val M c.kept) :=
    ((Node.equiv_iff _ _).1 (k hm')).2.2 M hM
  have same (hz : ∀ j ∈ c.zeros, Holds M (eqNode j.1 empty)) : val M c.y = val M c.masked := by
    rw [ey, em, maskedEq c hz]
  have iff : Holds M c.lhs ↔ Holds M c.rhs := by
    rw [lhs, holdsMain, holdsRhs hM c hne hr]
    constructor
    · intro he
      have hxy : val M c.x = val M c.y := by rw [ey] at he ⊢; exact eqSeq he
      have hz : ∀ j ∈ c.zeros, Holds M (eqNode j.1 empty) := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hj
        obtain ⟨tx, ty⟩ := ht i hi
        have tx := checkedBool_sound tx
        have ty := checkedBool_sound ty
        exact forceEmpty hM (component hp hj) hxy (g i hi (by simp [WellTyped, tx]))
          (z i hi (by simp [WellTyped, ty]))
      rw [same hz] at he
      exact ⟨LogosFacts.value_rel_trans _ _ _ he ek, hz⟩
    · rintro ⟨he, hz⟩
      rw [same hz]
      exact LogosFacts.value_rel_trans _ _ _ he (LogosFacts.value_rel_symm _ _ ek)
  obtain ⟨u, hu⟩ := LogosFacts.eval_bool M c.lhs.toSmt hM hl
  obtain ⟨v, hv⟩ := LogosFacts.eval_bool M c.rhs.toSmt hM hr
  unfold Holds val at iff
  rw [hu, hv] at iff ⊢
  have he : u = v := Bool.eq_iff_iff.mpr (by simpa using iff)
  rw [he]
  exact LogosFacts.value_rel_refl _

end Telos.LenUnify
