import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Step.Lemma

/-! CPC proofs for scaling a bound and comparing with a tangent plane. -/

namespace Telos.ArithMult

open Node ArithRed ArithRedProof Eo Smtm SmtEval

private theorem translated {x : Node} (h : checkedArith x = true) : x.smtType ≠ .None := by
  rw [← smtTypeF_eq]
  rcases checked_cases h with ht | ht <;> simp [ht]

private theorem mulEo (a b : Node) :
    (mul a b).toEo = .Apply (.Apply (.UOp .mult) a.toEo)
      (.Apply (.Apply (.UOp .mult) b.toEo) (typedNil .mult a.toEo)) :=
  toEo_typed2 rfl a b

variable [LogosFacts]

private theorem mkMul {a : Node} (ha : checkedArith a = true) (b : Node) :
    __eo_mk_apply (.Apply (.UOp .mult) a.toEo) (__eo_mk_apply (.Apply (.UOp .mult) b.toEo)
      (__eo_nil (.UOp .mult) (__eo_typeof a.toEo))) = (mul a b).toEo := by
  rw [mulEo, typedNil]
  change _ = Term.Apply _ (.Apply _ (typedNilOfType .mult a.smtType))
  rcases checked_cases ha with ht | ht
  · rw [typeof_int ht, smtType_of ht]; rfl
  · rw [typeof_real ht, smtType_of ht]; rfl

private theorem mkAdd {a b : Node} (ha : checkedArith a = true) (hb : b.toEo ≠ .Stuck) :
    __eo_mk_apply (__eo_mk_apply (.UOp .plus) a.toEo)
      (__eo_mk_apply (__eo_mk_apply (.UOp .plus) b.toEo)
        (__eo_nil (.UOp .plus) (__eo_typeof a.toEo))) = (mkNode .ADD #[a, b]).toEo := by
  rw [mkApp (by simp) (ne_stuck_arith ha), mkApp (by simp) hb,
    toEo_typed2 (k := .ADD) (op := .plus) rfl, typedNil]
  change _ = Term.Apply _ (.Apply _ (typedNilOfType .plus a.smtType))
  rcases checked_cases ha with ht | ht
  · rw [typeof_int ht, smtType_of ht]; rfl
  · rw [typeof_real ht, smtType_of ht]; rfl

theorem tangent_provesEq {x y a b n m : Node} {geq : Bool}
    (h : (StaticProc.arithMultTangent x y a b geq).Ok n m) :
    ProvesEq ((StaticProc.arithMultTangent x y a b geq).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [tangentOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hx, hy⟩, ha⟩, hb⟩, hbx⟩, ht⟩ := hok
  refine Template.provesEq_one ?_ ?_ ?_
  · refine cmdTranslationOk_of_args
      ⟨translated hx, translated hy, translated ha, translated hb, ?_, trivial⟩
    change __smtx_typeof (SmtTerm.Boolean geq) ≠ .None
    rw [__smtx_typeof.eq_def]; simp
  · change __eo_prog_arith_mult_tangent _ _ _ _ _ = _
    rw [__eo_prog_arith_mult_tangent.eq_6 _ _ _ _ _ (ne_stuck_arith hx) (ne_stuck_arith hy)
      (ne_stuck_arith ha) (ne_stuck_arith hb) (by simp)]
    simp only [mkMul hb, mkMul ha, mkMul hx]
    rw [mkAdd hbx (b := mul a y) (by rw [mulEo]; simp)]
    have cmp (r : UserOp) :
        __eo_mk_apply (__eo_mk_apply (.UOp r) y.toEo) b.toEo = .Apply (.Apply (.UOp r) y.toEo) b.toEo := by
      rw [mkApp (by simp) (ne_stuck_arith hy), mkApp (by simp) (ne_stuck_arith hb)]
    cases geq <;> simp only [AciProof.eo_ite_true, AciProof.eo_ite_false, cmp] <;>
      simp only [eqFormula, eoApp2, tangentLhs, tangentRhs, Bool.false_eq_true, ite_false,
        ite_true, andNode, orNode, toEo_and2, ScopedLemma.or2_toEo,
        toEo_k2 (k := .LEQ) (op := .leq) rfl, toEo_k2 (k := .GEQ) (op := .geq) rfl,
        toEo_k2 (k := .SUB) (op := .neg) rfl,
        toEo_typed2 (k := .ADD) (op := .plus) rfl, mulEo, __eo_mk_apply]
  · rw [← Template.toEo_eq]
    exact checkedBool_sound ht

theorem bound_provesEq {pos : Bool} {k : Kind} {u x y n m : Node}
    (h : (StaticProc.arithMultBound pos k u x y).Ok n m) :
    ProvesEq ((StaticProc.arithMultBound pos k u x y).cmds n m) n m := by
  obtain ⟨rfl, rfl, hok⟩ := h
  simp only [boundOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hk, hu⟩, hs⟩, ht⟩ := hok
  have ht := checkedBool_sound ht
  have hs := checkedBool_sound hs
  have hne := ne_stuck_arith hu
  have hz : (zeroOf u).toEo ≠ .Stuck := by
    unfold zeroOf; split <;> simp [toEo_intC, toEo_ratC]
  refine provesEq_lemma ?_ ?_ ht
  · cases pos <;> exact cmdTranslationOk_of_args ⟨translated hu, by
      change (mkNode k #[x, y]).smtType ≠ _
      simp [hs], trivial⟩
  · have hf : (mkNode k #[x, y]).toEo ≠ .Stuck :=
      Template.toEo_ne_stuck (by rw [smtTypeF_eq, hs]; simp)
    cases pos
    · change __eo_prog_arith_mult_neg _ _ = _
      rw [__eo_prog_arith_mult_neg.eq_3 _ _ hne hf]
      rcases hk with (((rfl | rfl) | rfl) | rfl) | rfl <;>
        simp only [bound, scaled, signLit, andNode, Bool.false_eq_true, ite_false, reverseKind,
          toEo_and2, toEo_k2 (k := .IMPLIES) (op := .imp) rfl, toEo_k2 (k := .EQUAL) (op := .eq) rfl,
          toEo_k2 (k := .LT) (op := .lt) rfl, toEo_k2 (k := .GT) (op := .gt) rfl,
          toEo_k2 (k := .LEQ) (op := .leq) rfl,
          toEo_k2 (k := .GEQ) (op := .geq) rfl, __mk_arith_mult_neg.eq_2 _ _ _ _ hne, mkMul hu,
          ← zeroOf_toEo hu, mkApp (f := .Apply (.UOp .lt) u.toEo) (by simp) hz] <;>
        simp only [mulEo, __arith_rel_inv, __eo_mk_apply]
    · change __eo_prog_arith_mult_pos _ _ = _
      rw [__eo_prog_arith_mult_pos.eq_3 _ _ hne hf]
      rcases hk with (((rfl | rfl) | rfl) | rfl) | rfl <;>
        simp only [bound, scaled, signLit, andNode, ite_true, toEo_and2, toEo_k2 (k := .IMPLIES) (op := .imp) rfl,
          toEo_k2 (k := .EQUAL) (op := .eq) rfl, toEo_k2 (k := .LT) (op := .lt) rfl,
          toEo_k2 (k := .GT) (op := .gt) rfl,
          toEo_k2 (k := .LEQ) (op := .leq) rfl, toEo_k2 (k := .GEQ) (op := .geq) rfl,
          __mk_arith_mult_pos.eq_2 _ _ _ hne, __mk_arith_mult_pos.eq_3 _ _ _ hne,
          __mk_arith_mult_pos.eq_4 _ _ _ hne, __mk_arith_mult_pos.eq_5 _ _ _ hne,
          __mk_arith_mult_pos.eq_6 _ _ _ hne, mkMul hu, ← zeroOf_toEo hu,
          mkApp (f := .Apply (.UOp .gt) u.toEo) (by simp) hz] <;>
        simp only [mulEo, __eo_mk_apply]

end Telos.ArithMult
