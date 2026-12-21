import ReaderCheck.Native.ArithmeticGen

/-! Equivalence of the executable copies in `ArithmeticGen` (arithmetic, the
evaluator's operators, closedness, bit-vector
polynomials, and quantifier checks) and the CPC specification. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeArithmetic

private theorem native_ite_same : @native_ite = @SmtEval.native_ite := by
  funext T c t e
  rfl
private theorem __eo_ite_same : @__eo_ite = @Eo.__eo_ite := by
  funext x y z
  rfl
private theorem __eo_mk_apply_same : @__eo_mk_apply = @Eo.__eo_mk_apply := by
  funext x y
  rfl
private theorem __eo_requires_same : @__eo_requires = @Eo.__eo_requires := by
  funext x y z
  rfl
private theorem __eo_not_same : @__eo_not = @Eo.__eo_not := by
  funext x
  rfl
private theorem __eo_and_same : @__eo_and = @Eo.__eo_and := by
  funext x y
  rfl
private theorem __eo_or_same : @__eo_or = @Eo.__eo_or := by
  funext x y
  rfl
private theorem __eo_add_same : @__eo_add = @Eo.__eo_add := by
  funext x y
  rfl
private theorem __eo_mul_same : @__eo_mul = @Eo.__eo_mul := by
  funext x y
  rfl
private theorem __eo_qdiv_same : @__eo_qdiv = @Eo.__eo_qdiv := by
  funext x y
  rfl
private theorem __eo_is_neg_same : @__eo_is_neg = @Eo.__eo_is_neg := by
  funext x
  rfl
private theorem __eo_neg_same : @__eo_neg = @Eo.__eo_neg := by
  funext x
  rfl
private theorem __eo_to_q_same : @__eo_to_q = @Eo.__eo_to_q := by
  funext x
  rfl
private theorem __eo_eq_same : @__eo_eq = @Eo.__eo_eq := by
  funext x y
  rfl
private theorem __eo_is_eq_same : @__eo_is_eq = @Eo.__eo_is_eq := by
  funext x y
  rfl
private theorem __eo_is_q_internal_same : @__eo_is_q_internal = @Eo.__eo_is_q_internal := by
  funext x
  rfl
private theorem __eo_is_q_same : @__eo_is_q = @Eo.__eo_is_q := by
  funext x
  rfl
private theorem __eo_l_1___is_eq_maybe_to_real_same : @__eo_l_1___is_eq_maybe_to_real = @Eo.__eo_l_1___is_eq_maybe_to_real := by
  funext x y
  rfl
private theorem __is_poly_norm_rel_consts_rel_same : @__is_poly_norm_rel_consts_rel = @Eo.__is_poly_norm_rel_consts_rel := by
  funext x
  rfl
private theorem __is_eq_maybe_to_real_same : @__is_eq_maybe_to_real = @Eo.__is_eq_maybe_to_real := by
  funext x y
  rfl
private theorem __is_poly_norm_rel_consts_same : @__is_poly_norm_rel_consts = @Eo.__is_poly_norm_rel_consts := by
  funext x
  rfl

attribute [local simp]
  native_ite_same __eo_ite_same __eo_mk_apply_same
  __eo_requires_same __eo_not_same __eo_and_same
  __eo_or_same __eo_add_same __eo_mul_same
  __eo_qdiv_same __eo_is_neg_same __eo_neg_same
  __eo_to_q_same __eo_eq_same __eo_is_eq_same
  __eo_is_q_internal_same __eo_is_q_same __eo_l_1___is_eq_maybe_to_real_same
  __is_poly_norm_rel_consts_rel_same __is_eq_maybe_to_real_same __is_poly_norm_rel_consts_same

private theorem cmp_eq (a b : Term) : __eo_cmp a b = Eo.__eo_cmp a b := by
  rw [__eo_cmp.eq_def, Eo.__eo_cmp.eq_def]
  (try split) <;> (try split) <;> simp_all [native_tcmp, Eo.native_tcmp, termCmp_eq] <;> rfl

theorem polyNeg_eq (a : Term) : __poly_neg a = Eo.__poly_neg a := by
  fun_induction Eo.__poly_neg a <;> rw [__poly_neg.eq_def] <;>
    (try split) <;> (try split) <;> simp_all <;> rfl

theorem polyAdd_eq (a b : Term) : __poly_add a b = Eo.__poly_add a b := by
  fun_induction Eo.__poly_add a b <;> rw [__poly_add.eq_def] <;>
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [cmp_eq] <;>
    first
    | rfl
    | rename_i h
      exact (h _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).elim

private theorem varsMul_eq (a b : Term) : __mvar_mul_mvar a b = Eo.__mvar_mul_mvar a b := by
  fun_induction Eo.__mvar_mul_mvar a b <;> rw [__mvar_mul_mvar.eq_def] <;>
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [cmp_eq] <;>
    first | rfl | (exfalso; solve_by_elim)

private theorem monMul_eq (a b : Term) : __mon_mul_mon a b = Eo.__mon_mul_mon a b := by
  rw [__mon_mul_mon.eq_def, Eo.__mon_mul_mon.eq_def]
  (try split) <;> (try split) <;> simp_all [varsMul_eq] <;>
    first | rfl | (exfalso; solve_by_elim)

private theorem mergePairs_eq (p : Term) : __poly_merge_pairs p = Eo.__poly_merge_pairs p := by
  fun_induction Eo.__poly_merge_pairs p <;> rw [__poly_merge_pairs.eq_def] <;>
    (try split) <;> (try split) <;> simp_all [polyAdd_eq] <;> rfl

private theorem polySumRec_eq (f ps : Term) : __poly_sum_rec f ps = Eo.__poly_sum_rec f ps := by
  fun_induction Eo.__poly_sum_rec f ps <;> rw [__poly_sum_rec.eq_def] <;>
    (try split) <;> (try split) <;> simp_all [mergePairs_eq] <;> rfl

theorem polySum_eq (ps : Term) : __poly_sum ps = Eo.__poly_sum ps := by
  rw [__poly_sum.eq_def, Eo.__poly_sum.eq_def]
  (try split) <;> (try split) <;> simp_all [polySumRec_eq] <;> rfl

private theorem runsCons_eq (m ps : Term) : __poly_runs_cons m ps = Eo.__poly_runs_cons m ps := by
  rw [__poly_runs_cons.eq_def, Eo.__poly_runs_cons.eq_def]
  (try split) <;> (try split) <;> simp_all [cmp_eq] <;>
    first | rfl | (exfalso; solve_by_elim)

private theorem mulMonRuns_eq (m p : Term) : __poly_mul_mon_runs m p = Eo.__poly_mul_mon_runs m p := by
  fun_induction Eo.__poly_mul_mon_runs m p <;> rw [__poly_mul_mon_runs.eq_def] <;>
    (try split) <;> (try split) <;> simp_all [monMul_eq, runsCons_eq] <;> rfl

private theorem mulList_eq (a b : Term) : __poly_mul_list a b = Eo.__poly_mul_list a b := by
  fun_induction Eo.__poly_mul_list a b <;> rw [__poly_mul_list.eq_def] <;>
    (try split) <;> (try split) <;> simp_all [polySum_eq, mulMonRuns_eq] <;> rfl

theorem polyMul_eq (a b : Term) : __poly_mul a b = Eo.__poly_mul a b := by
  rw [__poly_mul.eq_def, Eo.__poly_mul.eq_def]
  (try split) <;> (try split) <;> simp_all [polySum_eq, mulMonRuns_eq, mulList_eq] <;> rfl

private theorem normalForm_eq (t : Term) : __get_arith_poly_norm t = Eo.__get_arith_poly_norm t := by
  induction t using Eo.__get_arith_poly_norm.induct
    (motive1 := fun u => __get_arith_poly_norm_summands u = Eo.__get_arith_poly_norm_summands u) <;>
    first
    | rw [__get_arith_poly_norm.eq_def, Eo.__get_arith_poly_norm.eq_def]
    | rw [__get_arith_poly_norm_summands.eq_def, Eo.__get_arith_poly_norm_summands.eq_def]
  all_goals (try split) <;> (try split) <;> simp_all [polyNeg_eq, polySum_eq, polyAdd_eq, polyMul_eq, mulMonRuns_eq] <;> rfl

theorem polyNorm_eq (t : Term) : __eo_prog_arith_poly_norm t = Eo.__eo_prog_arith_poly_norm t := by
  rw [__eo_prog_arith_poly_norm.eq_def, Eo.__eo_prog_arith_poly_norm.eq_def]
  (try split) <;> (try split) <;> simp_all [normalForm_eq] <;> rfl

theorem polyNormRel_eq (t : Term) (p : Proof) :
    __eo_prog_arith_poly_norm_rel t p = Eo.__eo_prog_arith_poly_norm_rel t p := by
  rw [__eo_prog_arith_poly_norm_rel.eq_def, Eo.__eo_prog_arith_poly_norm_rel.eq_def]
  split <;> (try split) <;> simp_all <;>
    first
    | rfl
    | rename_i h
      exact (h _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).elim

@[csimp] theorem relConsts_csimp : @Eo.__is_poly_norm_rel_consts = @__is_poly_norm_rel_consts := by
  exact __is_poly_norm_rel_consts_same.symm

@[csimp] theorem toRat_csimp : @Eo.__eo_to_q = @__eo_to_q := by
  exact __eo_to_q_same.symm

private theorem simpleRec_eq (p : Term) :
    __str_arith_entail_simple_rec p = Eo.__str_arith_entail_simple_rec p := by
  fun_induction Eo.__str_arith_entail_simple_rec p <;>
    rw [__str_arith_entail_simple_rec.eq_def] <;>
    (try split) <;> (try split) <;> simp_all <;>
    first | rfl | (exfalso; solve_by_elim)

@[csimp] theorem normalForm_csimp : @Eo.__get_arith_poly_norm = @__get_arith_poly_norm :=
  funext fun t => (normalForm_eq t).symm

@[csimp] theorem simpleRec_csimp : @Eo.__str_arith_entail_simple_rec = @__str_arith_entail_simple_rec :=
  funext fun p => (simpleRec_eq p).symm

private theorem simplePred_eq (p : Term) :
    __str_arith_entail_simple_pred p = Eo.__str_arith_entail_simple_pred p := by
  rw [__str_arith_entail_simple_pred.eq_def, Eo.__str_arith_entail_simple_pred.eq_def]
  (try split) <;> (try split) <;> simp_all [normalForm_eq, simpleRec_eq] <;> rfl

private theorem approxLen_eq (s n flag : Term) :
    __str_arith_entail_is_approx_len s n flag = Eo.__str_arith_entail_is_approx_len s n flag := by
  rw [__str_arith_entail_is_approx_len.eq_def, Eo.__str_arith_entail_is_approx_len.eq_def]
  (try split) <;> (try split) <;> simp_all [normalForm_eq, simpleRec_eq, simplePred_eq] <;> rfl

private theorem approx_eq (a b flag : Term) :
    __str_arith_entail_is_approx a b flag = Eo.__str_arith_entail_is_approx a b flag := by
  induction a, b, flag using Eo.__str_arith_entail_is_approx.induct
    (motive1 := fun x y f => __eo_l_1___str_arith_entail_is_approx x y f = Eo.__eo_l_1___str_arith_entail_is_approx x y f) <;>
    first
    | rw [__str_arith_entail_is_approx.eq_def, Eo.__str_arith_entail_is_approx.eq_def]
    | rw [__eo_l_1___str_arith_entail_is_approx.eq_def, Eo.__eo_l_1___str_arith_entail_is_approx.eq_def]
  all_goals (try split) <;> (try split) <;> simp_all [approxLen_eq, simplePred_eq] <;>
    first | rfl | (exfalso; solve_by_elim)

theorem safeApprox_eq (t : Term) :
    __eo_prog_arith_string_pred_safe_approx t = Eo.__eo_prog_arith_string_pred_safe_approx t := by
  rw [__eo_prog_arith_string_pred_safe_approx.eq_def, Eo.__eo_prog_arith_string_pred_safe_approx.eq_def]
  (try split) <;> (try split) <;> simp_all [approx_eq, simplePred_eq] <;> rfl

/-! ## List checks -/

theorem __eo_is_list_nil__at__at_TypedList_cons_same : @__eo_is_list_nil__at__at_TypedList_cons = @Eo.__eo_is_list_nil__at__at_TypedList_cons := by
  funext a0
  rfl

theorem __eo_is_list_nil_bvadd_same : @__eo_is_list_nil_bvadd = @Eo.__eo_is_list_nil_bvadd := by
  funext a0
  rfl

theorem __eo_is_list_nil_bvand_same : @__eo_is_list_nil_bvand = @Eo.__eo_is_list_nil_bvand := by
  funext a0
  rfl

theorem __eo_is_list_nil_bvmul_same : @__eo_is_list_nil_bvmul = @Eo.__eo_is_list_nil_bvmul := by
  funext a0
  rfl

theorem __eo_is_list_nil_bvor_same : @__eo_is_list_nil_bvor = @Eo.__eo_is_list_nil_bvor := by
  funext a0
  rfl

theorem __eo_is_list_nil_bvxor_same : @__eo_is_list_nil_bvxor = @Eo.__eo_is_list_nil_bvxor := by
  funext a0
  rfl

theorem __eo_is_list_nil_mult_same : @__eo_is_list_nil_mult = @Eo.__eo_is_list_nil_mult := by
  funext a0
  rfl

theorem __eo_is_list_nil_plus_same : @__eo_is_list_nil_plus = @Eo.__eo_is_list_nil_plus := by
  funext a0
  rfl

theorem __eo_is_list_nil_str_concat_same : @__eo_is_list_nil_str_concat = @Eo.__eo_is_list_nil_str_concat := by
  funext a0
  rfl

theorem __eo_is_list_nil_same : @__eo_is_list_nil = @Eo.__eo_is_list_nil := by
  funext a0 a1
  rfl

theorem __eo_get_nil_rec_same : @__eo_get_nil_rec = @Eo.__eo_get_nil_rec := by
  funext a0 a1
  fun_induction Eo.__eo_get_nil_rec a0 a1 <;> rw [__eo_get_nil_rec.eq_def] <;> (try split) <;> (try split) <;>
    simp_all [__eo_is_list_nil_same] <;> first | rfl | (exfalso; solve_by_elim)

theorem __eo_is_ok_same : @__eo_is_ok = @Eo.__eo_is_ok := by
  funext a0
  rfl

theorem __eo_is_list_same : @__eo_is_list = @Eo.__eo_is_list := by
  funext a0 a1
  unfold __eo_is_list Eo.__eo_is_list
  rw [__eo_get_nil_rec_same] <;> rfl

/-! ## Closedness, bit-vector polynomials, and quantifier checks

The programs that `Check/Closed.lean`, `Check/BvPolyNorm.lean` and
`Native/Quantifiers.lean` compute on shared terms, with their helpers, equal
to Logos's. -/

@[local simp] theorem __eo_list_concat_rec_same (a0 : Term) (a1 : Term) :
    __eo_list_concat_rec a0 a1 = Eo.__eo_list_concat_rec a0 a1 := by
  fun_induction Eo.__eo_list_concat_rec a0 a1 <;> rw [__eo_list_concat_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_concat_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_concat a0 a1 a2 = Eo.__eo_list_concat a0 a1 a2 := by
  first
  | rfl
  | rw [__eo_list_concat.eq_def, Eo.__eo_list_concat.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [__eo_get_nil_rec_same] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_find_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_find_rec a0 a1 a2 = Eo.__eo_list_find_rec a0 a1 a2 := by
  fun_induction Eo.__eo_list_find_rec a0 a1 a2 <;> rw [__eo_list_find_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_find_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_find a0 a1 a2 = Eo.__eo_list_find a0 a1 a2 := by
  first
  | rfl
  | rw [__eo_list_find.eq_def, Eo.__eo_list_find.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [__eo_is_list_same] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __is_closed_rec_same (a0 : Term) (a1 : Term) :
    __is_closed_rec a0 a1 = Eo.__is_closed_rec a0 a1 := by
  fun_induction Eo.__is_closed_rec a0 a1 <;> rw [__is_closed_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __contains_atomic_term_list_free_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __contains_atomic_term_list_free_rec a0 a1 a2 = Eo.__contains_atomic_term_list_free_rec a0 a1 a2 := by
  fun_induction Eo.__contains_atomic_term_list_free_rec a0 a1 a2 <;> rw [__contains_atomic_term_list_free_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_get_elements_rec_same (a0 : Term) :
    __eo_get_elements_rec a0 = Eo.__eo_get_elements_rec a0 := by
  fun_induction Eo.__eo_get_elements_rec a0 <;> rw [__eo_get_elements_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_is_closed_rec_same (a0 : Term) (a1 : Term) :
    __eo_is_closed_rec a0 a1 = Eo.__eo_is_closed_rec a0 a1 := by
  fun_induction Eo.__eo_is_closed_rec a0 a1 <;> rw [__eo_is_closed_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_is_closed_same (a0 : Term) :
    __eo_is_closed a0 = Eo.__eo_is_closed a0 := by
  first
  | rfl
  | rw [__eo_is_closed.eq_def, Eo.__eo_is_closed.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_prepend_if_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) :
    __eo_prepend_if a0 a1 a2 a3 = Eo.__eo_prepend_if a0 a1 a2 a3 := by
  first
  | rfl
  | rw [__eo_prepend_if.eq_def, Eo.__eo_prepend_if.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_erase_all_rec_same (a0 : Term) (a1 : Term) :
    __eo_list_erase_all_rec a0 a1 = Eo.__eo_list_erase_all_rec a0 a1 := by
  fun_induction Eo.__eo_list_erase_all_rec a0 a1 <;> rw [__eo_list_erase_all_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_setof_rec_same (a0 : Term) :
    __eo_list_setof_rec a0 = Eo.__eo_list_setof_rec a0 := by
  fun_induction Eo.__eo_list_setof_rec a0 <;> rw [__eo_list_setof_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_setof_same (a0 : Term) (a1 : Term) :
    __eo_list_setof a0 a1 = Eo.__eo_list_setof a0 a1 := by
  first
  | rfl
  | rw [__eo_list_setof.eq_def, Eo.__eo_list_setof.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [__eo_is_list_same] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_l_1___get_unused_vars_same (a0 : Term) (a1 : Term) :
    __eo_l_1___get_unused_vars a0 a1 = Eo.__eo_l_1___get_unused_vars a0 a1 := by
  first
  | rfl
  | rw [__eo_l_1___get_unused_vars.eq_def, Eo.__eo_l_1___get_unused_vars.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_l_3___is_quant_miniscope_or_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_3___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_3___is_quant_miniscope_or a0 a1 a2 := by
  first
  | rfl
  | rw [__eo_l_3___is_quant_miniscope_or.eq_def, Eo.__eo_l_3___is_quant_miniscope_or.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_l_2___is_quant_miniscope_or_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_2___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_2___is_quant_miniscope_or a0 a1 a2 := by
  apply Eo.__eo_l_2___is_quant_miniscope_or.induct (fun a0 a1 a2 => __eo_l_2___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_2___is_quant_miniscope_or a0 a1 a2) (fun a0 a1 a2 => __is_quant_miniscope_or a0 a1 a2 = Eo.__is_quant_miniscope_or a0 a1 a2) (fun a0 a1 a2 => __eo_l_1___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_1___is_quant_miniscope_or a0 a1 a2) <;> intros <;> (first | rw [__eo_l_2___is_quant_miniscope_or.eq_def, Eo.__eo_l_2___is_quant_miniscope_or.eq_def] | rw [__is_quant_miniscope_or.eq_def, Eo.__is_quant_miniscope_or.eq_def] | rw [__eo_l_1___is_quant_miniscope_or.eq_def, Eo.__eo_l_1___is_quant_miniscope_or.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __is_quant_miniscope_or_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __is_quant_miniscope_or a0 a1 a2 = Eo.__is_quant_miniscope_or a0 a1 a2 := by
  apply Eo.__is_quant_miniscope_or.induct (fun a0 a1 a2 => __eo_l_2___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_2___is_quant_miniscope_or a0 a1 a2) (fun a0 a1 a2 => __is_quant_miniscope_or a0 a1 a2 = Eo.__is_quant_miniscope_or a0 a1 a2) (fun a0 a1 a2 => __eo_l_1___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_1___is_quant_miniscope_or a0 a1 a2) <;> intros <;> (first | rw [__eo_l_2___is_quant_miniscope_or.eq_def, Eo.__eo_l_2___is_quant_miniscope_or.eq_def] | rw [__is_quant_miniscope_or.eq_def, Eo.__is_quant_miniscope_or.eq_def] | rw [__eo_l_1___is_quant_miniscope_or.eq_def, Eo.__eo_l_1___is_quant_miniscope_or.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_l_1___is_quant_miniscope_or_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_1___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_1___is_quant_miniscope_or a0 a1 a2 := by
  apply Eo.__eo_l_1___is_quant_miniscope_or.induct (fun a0 a1 a2 => __eo_l_2___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_2___is_quant_miniscope_or a0 a1 a2) (fun a0 a1 a2 => __is_quant_miniscope_or a0 a1 a2 = Eo.__is_quant_miniscope_or a0 a1 a2) (fun a0 a1 a2 => __eo_l_1___is_quant_miniscope_or a0 a1 a2 = Eo.__eo_l_1___is_quant_miniscope_or a0 a1 a2) <;> intros <;> (first | rw [__eo_l_2___is_quant_miniscope_or.eq_def, Eo.__eo_l_2___is_quant_miniscope_or.eq_def] | rw [__is_quant_miniscope_or.eq_def, Eo.__is_quant_miniscope_or.eq_def] | rw [__eo_l_1___is_quant_miniscope_or.eq_def, Eo.__eo_l_1___is_quant_miniscope_or.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_erase_rec_same (a0 : Term) (a1 : Term) :
    __eo_list_erase_rec a0 a1 = Eo.__eo_list_erase_rec a0 a1 := by
  fun_induction Eo.__eo_list_erase_rec a0 a1 <;> rw [__eo_list_erase_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_diff_rec_same (a0 : Term) (a1 : Term) :
    __eo_list_diff_rec a0 a1 = Eo.__eo_list_diff_rec a0 a1 := by
  fun_induction Eo.__eo_list_diff_rec a0 a1 <;> rw [__eo_list_diff_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_diff_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_diff a0 a1 a2 = Eo.__eo_list_diff a0 a1 a2 := by
  first
  | rfl
  | rw [__eo_list_diff.eq_def, Eo.__eo_list_diff.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [__eo_get_nil_rec_same] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_minclude_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_minclude_rec a0 a1 a2 = Eo.__eo_list_minclude_rec a0 a1 a2 := by
  fun_induction Eo.__eo_list_minclude_rec a0 a1 a2 <;> rw [__eo_list_minclude_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_list_minclude_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_minclude a0 a1 a2 = Eo.__eo_list_minclude a0 a1 a2 := by
  first
  | rfl
  | rw [__eo_list_minclude.eq_def, Eo.__eo_list_minclude.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [__eo_get_nil_rec_same, __eo_is_list_same] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_prog_quant_miniscope_or_same (a0 : Term) :
    __eo_prog_quant_miniscope_or a0 = Eo.__eo_prog_quant_miniscope_or a0 := by
  first
  | rfl
  | rw [__eo_prog_quant_miniscope_or.eq_def, Eo.__eo_prog_quant_miniscope_or.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __get_unused_vars_same (a0 : Term) (a1 : Term) :
    __get_unused_vars a0 a1 = Eo.__get_unused_vars a0 a1 := by
  first
  | rfl
  | rw [__get_unused_vars.eq_def, Eo.__get_unused_vars.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __eo_prog_quant_unused_vars_same (a0 : Term) :
    __eo_prog_quant_unused_vars a0 = Eo.__eo_prog_quant_unused_vars a0 := by
  first
  | rfl
  | rw [__eo_prog_quant_unused_vars.eq_def, Eo.__eo_prog_quant_unused_vars.eq_def]
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __get_bv_poly_norm_summands_same (a0 : Term) :
    __get_bv_poly_norm_summands a0 = Eo.__get_bv_poly_norm_summands a0 := by
  apply Eo.__get_bv_poly_norm_summands.induct (fun a0 => __get_bv_poly_norm_summands a0 = Eo.__get_bv_poly_norm_summands a0) (fun a0 => __get_bv_poly_norm_rec a0 = Eo.__get_bv_poly_norm_rec a0) <;> intros <;> (first | rw [__get_bv_poly_norm_summands.eq_def, Eo.__get_bv_poly_norm_summands.eq_def] | rw [__get_bv_poly_norm_rec.eq_def, Eo.__get_bv_poly_norm_rec.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [polyAdd_eq, polyMul_eq, polyNeg_eq, polySum_eq] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __get_bv_poly_norm_rec_same (a0 : Term) :
    __get_bv_poly_norm_rec a0 = Eo.__get_bv_poly_norm_rec a0 := by
  apply Eo.__get_bv_poly_norm_rec.induct (fun a0 => __get_bv_poly_norm_summands a0 = Eo.__get_bv_poly_norm_summands a0) (fun a0 => __get_bv_poly_norm_rec a0 = Eo.__get_bv_poly_norm_rec a0) <;> intros <;> (first | rw [__get_bv_poly_norm_summands.eq_def, Eo.__get_bv_poly_norm_summands.eq_def] | rw [__get_bv_poly_norm_rec.eq_def, Eo.__get_bv_poly_norm_rec.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) [polyAdd_eq, polyMul_eq, polyNeg_eq, polySum_eq] <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[local simp] theorem __poly_mod_coeffs_same (a0 : Term) (a1 : Term) :
    __poly_mod_coeffs a0 a1 = Eo.__poly_mod_coeffs a0 a1 := by
  fun_induction Eo.__poly_mod_coeffs a0 a1 <;> rw [__poly_mod_coeffs.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

end Telos.NativeArithmetic
