import TelosProofs.Core.Theory.Quantifiers.Miniscope
import TelosProofs.Core.Theory.Quantifiers.Substitute

/-! Logos accepts elimination of a binder by a negated equality. -/

open Eo

namespace Telos.QuantRewrite

open Node AciProof QuantFreeVars QuantBinderProof

private theorem tailEo (vs : List Node) :
    __eo_list_singleton_elim (.UOp .or) (eoRightAssocNil .or (.Boolean false) (vs.map Node.toEo)) =
      (disjunction vs).toEo := by
  change __eo_list_singleton_elim (.UOp .or) (chain .or (.Boolean false) (vs.map Node.toEo)) = _
  rw [AciProof.singleton_elim isOp_or.list]
  rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩
  · simp [form, chain, eoRightAssocNil, disjunction, mkFalse, Node.toEo, Const.toEo]
  · rfl
  · rw [disjunction, orEo _ (by simp)]
    rfl

private theorem runLit {x lit body m : Node} (h : varElimLitOk x lit body m = true) :
    ∃ t, lit.toEo = eoApp1 .not (eqFormula x t) ∧
      x.toEo ≠ .Stuck ∧ m.toEo ≠ .Stuck ∧
      __contains_atomic_term_list_free_rec t.toEo (eoList [x.toEo]) Term.__eo_List_nil = .Boolean false ∧
      __substitute_simul_rec (.Boolean false) body.toEo (eoList [x.toEo]) (eoList [t.toEo])
        Term.__eo_List_nil = m.toEo := by
  unfold varElimLitOk at h
  split at h
  next v t =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hx⟩, ht⟩, hr⟩ := h
    refine ⟨t, ?_, boundNeStuck hx, QuantSubstitute.resultNeStuck ht hr, ?_, QuantSubstitute.sound hx ht hr⟩
    · change (notNode (eqNode x t)).toEo = _
      rw [show (notNode (eqNode x t)).toEo = eoApp1 .not (eqNode x t).toEo from
        Template.toEo_spine1 rfl (eqNode x t), Template.toEo_eq]
    · exact QuantFreeVars.sound ht (binderTargets (by simpa using hx)) []
  next => cases h

private theorem elimLit {x lit m : Node} (h : varElimLitOk x lit mkFalse m = true) :
    __mk_quant_var_elim_eq x.toEo lit.toEo = m.toEo ∧ m.toEo ≠ .Stuck := by
  obtain ⟨t, ht, hx, hm, ha, hr⟩ := runLit h
  refine ⟨?_, hm⟩
  rw [ht, eoApp1, eqFormula, eoApp2, __mk_quant_var_elim_eq.eq_3 _ _ _ hx, eo_eq_self hx, eo_ite_true]
  simp only [mkFalse, Node.toEo, Const.toEo] at hr
  change __eo_requires (__contains_atomic_term_list_free_rec t.toEo (eoList [x.toEo]) Term.__eo_List_nil)
    (.Boolean false) (__substitute_simul_rec (.Boolean false) (.Boolean false) (eoList [x.toEo]) (eoList [t.toEo])
      Term.__eo_List_nil) = _
  rw [ha, requires_self (by simp), hr]

private theorem elimOr {x lit m : Node} {fs : List Node} (h : varElimLitOk x lit (disjunction fs) m = true) :
    __mk_quant_var_elim_eq x.toEo (eoRightAssocNil .or (.Boolean false) ((lit :: fs).map Node.toEo)) = m.toEo ∧
      m.toEo ≠ .Stuck := by
  obtain ⟨t, ht, hx, hm, ha, hr⟩ := runLit h
  refine ⟨?_, hm⟩
  rw [List.map_cons, eoRightAssocNil, ht, eoApp1, eqFormula]
  simp only [eoApp2]
  rw [
    __mk_quant_var_elim_eq.eq_4 _ _ hx (by simp) (by simp),
    __eo_l_1___mk_quant_var_elim_eq.eq_2 _ _ _ _ hx, eo_eq_self hx, requires_true]
  change __eo_requires (__contains_atomic_term_list_free_rec t.toEo (eoList [x.toEo]) Term.__eo_List_nil)
    (.Boolean false) (__substitute_simul_rec (.Boolean false)
      (__eo_list_singleton_elim (.UOp .or) (eoRightAssocNil .or (.Boolean false) (fs.map Node.toEo)))
      (eoList [x.toEo]) (eoList [t.toEo]) Term.__eo_List_nil) = _
  rw [ha, requires_self (by simp), tailEo, hr]

theorem varElimEq_step {n m : Node} (h : varElimEqOk n m = true) :
    __eo_prog_quant_var_elim_eq (eqFormula n m) = eqFormula n m := by
  unfold varElimEqOk at h
  split at h
  next x body rest =>
    obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
    have hr : __mk_quant_var_elim_eq x.toEo body.toEo = m.toEo ∧ m.toEo ≠ .Stuck := by
      split at hp
      next lit f fs =>
        change __mk_quant_var_elim_eq x.toEo (mkNode .OR (lit :: f :: fs).toArray).toEo = _ ∧ _
        rw [orEo _ (by simp)]
        exact elimOr hp
      next => exact elimLit hp
    rw [eqFormula, binderEo (Or.inl rfl) _ _ _ (of_decide_eq_true hl)]
    change __eo_prog_quant_var_elim_eq
      (eoApp2 .eq (eoApp2 .forall (eoList [x.toEo]) body.toEo) m.toEo) = _
    simp only [eoApp2, eoList]
    rw [__eo_prog_quant_var_elim_eq.eq_1, hr.1, requires_self hr.2]
    rfl
  next => cases h

end Telos.QuantRewrite
