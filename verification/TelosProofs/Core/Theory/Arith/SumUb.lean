import Telos.Core.Theory.Arith.SumUb
import TelosProofs.Core.Theory.Arith.ArithRed
import TelosProofs.Core.Step.Tri

/-! Adding two certified bounds is the two-premise CPC `arith_sum_ub` step. -/

namespace Telos.ArithSum

open Node ArithRed ArithRedProof Eo Smtm

variable [LogosFacts]

private theorem step {s : ArithSum} (ha : isArith s.a.smtTypeF = true)
    (hb : s.b.smtTypeF = s.a.smtTypeF) :
    __eo_cmd_step_proven (provenState [s.left.toEo, s.right.toEo]) .arith_sum_ub .nil
      (.cons 0 (.cons 1 .nil)) = s.result.toEo := by
  rcases s with ⟨a, b, c, d, strict⟩
  change isArith a.smtTypeF = true at ha
  change b.smtTypeF = a.smtTypeF at hb
  have run (op : UserOp) :
      __eo_cmd_step_proven (provenState [eoApp2 .leq a.toEo b.toEo, eoApp2 op c.toEo d.toEo])
          .arith_sum_ub .nil (.cons 0 (.cons 1 .nil)) =
        let z := __arith_mk_zero (__eo_typeof a.toEo)
        __mk_arith_sum_ub_rec
          (eoApp2 .and (eoApp2 op c.toEo d.toEo)
            (eoApp2 .and (eoApp2 .leq a.toEo b.toEo) (.Boolean true)))
          (__eo_mk_apply (__eo_mk_apply (.UOp .eq) z) z) := by rfl
  unfold eoApp2 at run
  cases strict <;>
    simp only [left, right, result, kind, Bool.false_eq_true, ite_false, ite_true,
      toEo_k2 (k := .LEQ) (op := .leq) rfl, toEo_k2 (k := .LT) (op := .lt) rfl,
      toEo_typed2 (k := .ADD) (op := .plus) rfl, typedNil] <;>
    rw [run] <;>
    rcases arith_cases ha with ht | ht
  all_goals
    first | rw [typeof_int ht] | rw [typeof_real ht]
    have ta := smtType_of ht
    have tb := smtType_of (hb.trans ht)
    unfold smtType Node.toSmt at ta tb
    rw [ta, tb]
    rfl

private theorem valid {x : Node} (h : x.Equiv mkTrue) : Valid x.toEo := by
  obtain ⟨-, ht, hv⟩ := (Node.equiv_iff _ _).1 h
  rw [toSmt_mkTrue, typeof_true] at ht
  refine ⟨ht, fun M hM => ?_⟩
  obtain ⟨b, hb⟩ := LogosFacts.eval_bool M _ hM ht
  have he := hv M hM
  rw [toSmt_mkTrue, eval_true, hb] at he
  exact hb.trans (congrArg SmtValue.Boolean (valueRel_bool he))

theorem equiv {s : ArithSum} (h : s.check = true)
    (hl : s.left.Equiv mkTrue) (hr : s.right.Equiv mkTrue) :
    s.result.Equiv mkTrue := by
  simp only [check, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, allCheckedBool_eq,
    List.all_cons, List.all_nil, Bool.and_true] at h
  obtain ⟨⟨t, ha, hn, hb⟩, -, -, ht⟩ := h
  have ht := checkedBool_sound ht
  have he := step (s := s) (by rw [checked_smtTypeF ha]; exact numeric_sound hn)
    ((checked_smtTypeF hb).trans (checked_smtTypeF ha).symm)
  have hp : ∀ p ∈ [s.left.toEo, s.right.toEo], Valid p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · exact valid hl
    · exact valid hr
  have hv : Valid s.result.toEo := by
    rw [← he]
    exact LogosFacts.step_sound _ _ _ _ hp rfl (by rw [he]; exact ht)
  refine (Node.equiv_iff _ _).2 ⟨?_, ?_, fun M hM => ?_⟩
  · change s.result.smtType ≠ .None
    simp [ht]
  · rw [toSmt_mkTrue, typeof_true]
    exact ht
  · have hh : __smtx_model_eval M s.result.toSmt = .Boolean true := hv.2 M hM
    rw [hh, toSmt_mkTrue, eval_true]
    exact LogosFacts.value_rel_refl _

end Telos.ArithSum
