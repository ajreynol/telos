import Telos.Core.Native.ArithmeticGen

/-! Equivalence of the executable copies in `ArithmeticGen` (arithmetic, the
evaluator's operators, the checker's typing rules, closedness, bit-vector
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

/-! ## Typing rules

The typing rules that `CheckType` applies to the cached types of the
arguments, with their helpers, equal to Logos's. -/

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

theorem __eo_list_len_rec_same : @__eo_list_len_rec = @Eo.__eo_list_len_rec := by
  funext a0
  fun_induction Eo.__eo_list_len_rec a0 <;> rw [__eo_list_len_rec.eq_def] <;> (try split) <;> simp_all <;> rfl

theorem __eo_list_len_same : @__eo_list_len = @Eo.__eo_list_len := by
  funext a0 a1
  unfold __eo_list_len Eo.__eo_list_len
  rw [__eo_is_list_same, __eo_list_len_rec_same] <;> rfl

theorem __eo_typeof_BitVec_same : @__eo_typeof_BitVec = @Eo.__eo_typeof_BitVec := by
  funext a0
  rfl

theorem __eo_typeof_Seq_same : @__eo_typeof_Seq = @Eo.__eo_typeof_Seq := by
  funext a0
  rfl

theorem __eo_typeof__at__at_Pair_same : @__eo_typeof__at__at_Pair = @Eo.__eo_typeof__at__at_Pair := by
  funext a0 a1
  rfl

theorem __eo_typeof__at__at_TypedList_cons_same : @__eo_typeof__at__at_TypedList_cons = @Eo.__eo_typeof__at__at_TypedList_cons := by
  funext a0 a1
  rfl

theorem __eo_typeof__at__at_aci_sorted_same : @__eo_typeof__at__at_aci_sorted = @Eo.__eo_typeof__at__at_aci_sorted := by
  funext a0 a1
  rfl

theorem __eo_typeof__at__at_mon_same : @__eo_typeof__at__at_mon = @Eo.__eo_typeof__at__at_mon := by
  funext a0 a1
  rfl

theorem __eo_typeof__at__at_pair_same : @__eo_typeof__at__at_pair = @Eo.__eo_typeof__at__at_pair := by
  funext a0 a1
  rfl

theorem __eo_typeof__at__at_poly_same : @__eo_typeof__at__at_poly = @Eo.__eo_typeof__at__at_poly := by
  funext a0 a1
  rfl

theorem __eo_typeof__at_array_deq_diff_same : @__eo_typeof__at_array_deq_diff = @Eo.__eo_typeof__at_array_deq_diff := by
  funext a0 a1
  rfl

theorem __eo_typeof__at_bvsize_same : @__eo_typeof__at_bvsize = @Eo.__eo_typeof__at_bvsize := by
  funext a0
  rfl

theorem __eo_typeof__at_div_by_zero_same : @__eo_typeof__at_div_by_zero = @Eo.__eo_typeof__at_div_by_zero := by
  funext a0
  rfl

theorem __eo_typeof__at_from_bools_same : @__eo_typeof__at_from_bools = @Eo.__eo_typeof__at_from_bools := by
  funext a0 a1
  rfl

theorem __eo_typeof__at_purify_same : @__eo_typeof__at_purify = @Eo.__eo_typeof__at_purify := by
  funext a0
  rfl

theorem __eo_typeof__at_sets_deq_diff_same : @__eo_typeof__at_sets_deq_diff = @Eo.__eo_typeof__at_sets_deq_diff := by
  funext a0 a1
  rfl

theorem __eo_typeof__at_strings_deq_diff_same : @__eo_typeof__at_strings_deq_diff = @Eo.__eo_typeof__at_strings_deq_diff := by
  funext a0 a1
  rfl

theorem __eo_typeof__at_strings_num_occur_re_same : @__eo_typeof__at_strings_num_occur_re = @Eo.__eo_typeof__at_strings_num_occur_re := by
  funext a0 a1
  rfl

theorem __eo_typeof__at_strings_stoi_result_same : @__eo_typeof__at_strings_stoi_result = @Eo.__eo_typeof__at_strings_stoi_result := by
  funext a0 a1
  rfl

theorem __is_arith_type_same : @__is_arith_type = @Eo.__is_arith_type := by
  funext a0
  rfl

theorem __eo_typeof_abs_same : @__eo_typeof_abs = @Eo.__eo_typeof_abs := by
  funext a0
  rfl

theorem __eo_typeof_apply_same : @__eo_typeof_apply = @Eo.__eo_typeof_apply := by
  funext a0 a1
  rfl

theorem __eo_typeof_bvand_same : @__eo_typeof_bvand = @Eo.__eo_typeof_bvand := by
  funext a0 a1
  rfl

theorem __eo_typeof_bvcomp_same : @__eo_typeof_bvcomp = @Eo.__eo_typeof_bvcomp := by
  funext a0 a1
  rfl

theorem __eo_typeof_bvite_same : @__eo_typeof_bvite = @Eo.__eo_typeof_bvite := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_bvnego_same : @__eo_typeof_bvnego = @Eo.__eo_typeof_bvnego := by
  funext a0
  rfl

theorem __eo_typeof_bvnot_same : @__eo_typeof_bvnot = @Eo.__eo_typeof_bvnot := by
  funext a0
  rfl

theorem __eo_typeof_bvredand_same : @__eo_typeof_bvredand = @Eo.__eo_typeof_bvredand := by
  funext a0
  rfl

theorem __eo_typeof_bvult_same : @__eo_typeof_bvult = @Eo.__eo_typeof_bvult := by
  funext a0 a1
  rfl

theorem __eo_typeof_concat_same : @__eo_typeof_concat = @Eo.__eo_typeof_concat := by
  funext a0 a1
  rfl

theorem __eo_typeof_distinct_same : @__eo_typeof_distinct = @Eo.__eo_typeof_distinct := by
  funext a0
  rfl

theorem __eo_typeof_div_same : @__eo_typeof_div = @Eo.__eo_typeof_div := by
  funext a0 a1
  rfl

theorem __eo_typeof_divisible_same : @__eo_typeof_divisible = @Eo.__eo_typeof_divisible := by
  funext a0 a1
  rfl

theorem __eo_typeof_eq_same : @__eo_typeof_eq = @Eo.__eo_typeof_eq := by
  funext a0 a1
  rfl

theorem __eo_typeof_extract_same : @__eo_typeof_extract = @Eo.__eo_typeof_extract := by
  funext a0 a1 a2 a3 a4
  rfl

theorem __eo_typeof_forall_same : @__eo_typeof_forall = @Eo.__eo_typeof_forall := by
  funext a0 a1
  rfl

theorem __eo_typeof_int_ispow2_same : @__eo_typeof_int_ispow2 = @Eo.__eo_typeof_int_ispow2 := by
  funext a0
  rfl

theorem __eo_typeof_int_pow2_same : @__eo_typeof_int_pow2 = @Eo.__eo_typeof_int_pow2 := by
  funext a0
  rfl

theorem __eo_typeof_int_to_bv_same : @__eo_typeof_int_to_bv = @Eo.__eo_typeof_int_to_bv := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_is_same : @__eo_typeof_is = @Eo.__eo_typeof_is := by
  funext a0 a1
  rfl

theorem __eo_typeof_is_int_same : @__eo_typeof_is_int = @Eo.__eo_typeof_is_int := by
  funext a0
  rfl

theorem __eo_typeof_ite_same : @__eo_typeof_ite = @Eo.__eo_typeof_ite := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_lt_same : @__eo_typeof_lt = @Eo.__eo_typeof_lt := by
  funext a0 a1
  rfl

theorem __eo_typeof_not_same : @__eo_typeof_not = @Eo.__eo_typeof_not := by
  funext a0
  rfl

theorem __eo_typeof_or_same : @__eo_typeof_or = @Eo.__eo_typeof_or := by
  funext a0 a1
  rfl

theorem __eo_typeof_plus_same : @__eo_typeof_plus = @Eo.__eo_typeof_plus := by
  funext a0 a1
  rfl

theorem __eo_typeof_qdiv_same : @__eo_typeof_qdiv = @Eo.__eo_typeof_qdiv := by
  funext a0 a1
  rfl

theorem __eo_typeof_re_concat_same : @__eo_typeof_re_concat = @Eo.__eo_typeof_re_concat := by
  funext a0 a1
  rfl

theorem __eo_typeof_re_exp_same : @__eo_typeof_re_exp = @Eo.__eo_typeof_re_exp := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_re_loop_same : @__eo_typeof_re_loop = @Eo.__eo_typeof_re_loop := by
  funext a0 a1 a2 a3 a4
  rfl

theorem __eo_typeof_re_mult_same : @__eo_typeof_re_mult = @Eo.__eo_typeof_re_mult := by
  funext a0
  rfl

theorem __eo_typeof_re_range_same : @__eo_typeof_re_range = @Eo.__eo_typeof_re_range := by
  funext a0 a1
  rfl

theorem __eo_typeof_repeat_same : @__eo_typeof_repeat = @Eo.__eo_typeof_repeat := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_rotate_left_same : @__eo_typeof_rotate_left = @Eo.__eo_typeof_rotate_left := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_select_same : @__eo_typeof_select = @Eo.__eo_typeof_select := by
  funext a0 a1
  rfl

theorem __eo_typeof_seq_nth_same : @__eo_typeof_seq_nth = @Eo.__eo_typeof_seq_nth := by
  funext a0 a1
  rfl

theorem __eo_typeof_seq_unit_same : @__eo_typeof_seq_unit = @Eo.__eo_typeof_seq_unit := by
  funext a0
  rfl

theorem __eo_typeof_set_choose_same : @__eo_typeof_set_choose = @Eo.__eo_typeof_set_choose := by
  funext a0
  rfl

theorem __eo_typeof_set_insert_same : @__eo_typeof_set_insert = @Eo.__eo_typeof_set_insert := by
  funext a0 a1
  rfl

theorem __eo_typeof_set_is_empty_same : @__eo_typeof_set_is_empty = @Eo.__eo_typeof_set_is_empty := by
  funext a0
  rfl

theorem __eo_typeof_set_member_same : @__eo_typeof_set_member = @Eo.__eo_typeof_set_member := by
  funext a0 a1
  rfl

theorem __eo_typeof_set_singleton_same : @__eo_typeof_set_singleton = @Eo.__eo_typeof_set_singleton := by
  funext a0
  rfl

theorem __eo_typeof_set_subset_same : @__eo_typeof_set_subset = @Eo.__eo_typeof_set_subset := by
  funext a0 a1
  rfl

theorem __eo_typeof_set_union_same : @__eo_typeof_set_union = @Eo.__eo_typeof_set_union := by
  funext a0 a1
  rfl

theorem __eo_typeof_store_same : @__eo_typeof_store = @Eo.__eo_typeof_store := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_str_at_same : @__eo_typeof_str_at = @Eo.__eo_typeof_str_at := by
  funext a0 a1
  rfl

theorem __eo_typeof_str_concat_same : @__eo_typeof_str_concat = @Eo.__eo_typeof_str_concat := by
  funext a0 a1
  rfl

theorem __eo_typeof_str_contains_same : @__eo_typeof_str_contains = @Eo.__eo_typeof_str_contains := by
  funext a0 a1
  rfl

theorem __eo_typeof_str_from_code_same : @__eo_typeof_str_from_code = @Eo.__eo_typeof_str_from_code := by
  funext a0
  rfl

theorem __eo_typeof_str_in_re_same : @__eo_typeof_str_in_re = @Eo.__eo_typeof_str_in_re := by
  funext a0 a1
  rfl

theorem __eo_typeof_str_indexof_same : @__eo_typeof_str_indexof = @Eo.__eo_typeof_str_indexof := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_str_indexof_re_same : @__eo_typeof_str_indexof_re = @Eo.__eo_typeof_str_indexof_re := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_str_is_digit_same : @__eo_typeof_str_is_digit = @Eo.__eo_typeof_str_is_digit := by
  funext a0
  rfl

theorem __eo_typeof_str_len_same : @__eo_typeof_str_len = @Eo.__eo_typeof_str_len := by
  funext a0
  rfl

theorem __eo_typeof_str_lt_same : @__eo_typeof_str_lt = @Eo.__eo_typeof_str_lt := by
  funext a0 a1
  rfl

theorem __eo_typeof_str_replace_same : @__eo_typeof_str_replace = @Eo.__eo_typeof_str_replace := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_str_replace_re_same : @__eo_typeof_str_replace_re = @Eo.__eo_typeof_str_replace_re := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_str_rev_same : @__eo_typeof_str_rev = @Eo.__eo_typeof_str_rev := by
  funext a0
  rfl

theorem __eo_typeof_str_substr_same : @__eo_typeof_str_substr = @Eo.__eo_typeof_str_substr := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_str_to_code_same : @__eo_typeof_str_to_code = @Eo.__eo_typeof_str_to_code := by
  funext a0
  rfl

theorem __eo_typeof_str_to_lower_same : @__eo_typeof_str_to_lower = @Eo.__eo_typeof_str_to_lower := by
  funext a0
  rfl

theorem __eo_typeof_str_to_re_same : @__eo_typeof_str_to_re = @Eo.__eo_typeof_str_to_re := by
  funext a0
  rfl

theorem __eo_typeof_str_update_same : @__eo_typeof_str_update = @Eo.__eo_typeof_str_update := by
  funext a0 a1 a2
  rfl

theorem __eo_typeof_to_int_same : @__eo_typeof_to_int = @Eo.__eo_typeof_to_int := by
  funext a0
  rfl

theorem __eo_typeof_to_real_same : @__eo_typeof_to_real = @Eo.__eo_typeof_to_real := by
  funext a0
  rfl

theorem __eo_typeof_tuple_same : @__eo_typeof_tuple = @Eo.__eo_typeof_tuple := by
  funext a0 a1
  unfold __eo_typeof_tuple Eo.__eo_typeof_tuple
  rw [__eo_list_len_same] <;> rfl

theorem __eo_typeof_zero_extend_same : @__eo_typeof_zero_extend = @Eo.__eo_typeof_zero_extend := by
  funext a0 a1 a2
  rfl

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
