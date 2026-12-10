import Telos.Core.Native.Strings

/-! Equivalence of the executable programs of regular expressions and sequence
evaluation (`$str_re_consume`, `$seq_eval`, `$str_fixed_len_re` and their
rules, `StringsGen.lean`) and the CPC specification. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

@[scoped simp] theorem __eo_to_z_same (a0 : Term) :
    __eo_to_z a0 = Eo.__eo_to_z a0 := by
  rw [__eo_to_z.eq_def, Eo.__eo_to_z.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_4___re_ac_merge_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_4___re_ac_merge a0 a1 a2 = Eo.__eo_l_4___re_ac_merge a0 a1 a2 := by
  rw [__eo_l_4___re_ac_merge.eq_def, Eo.__eo_l_4___re_ac_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_list_find_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_find_rec a0 a1 a2 = Eo.__eo_list_find_rec a0 a1 a2 := by
  fun_induction Eo.__eo_list_find_rec a0 a1 a2 <;> rw [__eo_list_find_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_list_find_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_find a0 a1 a2 = Eo.__eo_list_find a0 a1 a2 := by
  rw [__eo_list_find.eq_def, Eo.__eo_list_find.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_3___re_ac_merge_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_3___re_ac_merge a0 a1 a2 = Eo.__eo_l_3___re_ac_merge a0 a1 a2 := by
  rw [__eo_l_3___re_ac_merge.eq_def, Eo.__eo_l_3___re_ac_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_2___re_ac_merge_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_2___re_ac_merge a0 a1 a2 = Eo.__eo_l_2___re_ac_merge a0 a1 a2 := by
  rw [__eo_l_2___re_ac_merge.eq_def, Eo.__eo_l_2___re_ac_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_list_diff_rec_same (a0 : Term) (a1 : Term) :
    __eo_list_diff_rec a0 a1 = Eo.__eo_list_diff_rec a0 a1 := by
  fun_induction Eo.__eo_list_diff_rec a0 a1 <;> rw [__eo_list_diff_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_list_diff_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_diff a0 a1 a2 = Eo.__eo_list_diff a0 a1 a2 := by
  rw [__eo_list_diff.eq_def, Eo.__eo_list_diff.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_1___re_ac_merge_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_1___re_ac_merge a0 a1 a2 = Eo.__eo_l_1___re_ac_merge a0 a1 a2 := by
  rw [__eo_l_1___re_ac_merge.eq_def, Eo.__eo_l_1___re_ac_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_ac_merge_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __re_ac_merge a0 a1 a2 = Eo.__re_ac_merge a0 a1 a2 := by
  rw [__re_ac_merge.eq_def, Eo.__re_ac_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_concat_merge_same (a0 : Term) (a1 : Term) :
    __re_concat_merge a0 a1 = Eo.__re_concat_merge a0 a1 := by
  rw [__re_concat_merge.eq_def, Eo.__re_concat_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_nullable_same (a0 : Term) :
    __re_nullable a0 = Eo.__re_nullable a0 := by
  fun_induction Eo.__re_nullable a0 <;> rw [__re_nullable.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __derivative_same (a0 : Term) (a1 : Term) :
    __derivative a0 a1 = Eo.__derivative a0 a1 := by
  fun_induction Eo.__derivative a0 a1 <;> rw [__derivative.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_concat_same (a0 : Term) (a1 : Term) :
    __eo_concat a0 a1 = Eo.__eo_concat a0 a1 := by
  rw [__eo_concat.eq_def, Eo.__eo_concat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_cons_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_cons a0 a1 a2 = Eo.__eo_cons a0 a1 a2 := by
  rw [__eo_cons.eq_def, Eo.__eo_cons.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_2___seq_is_prefix_same (a0 : Term) (a1 : Term) :
    __eo_l_2___seq_is_prefix a0 a1 = Eo.__eo_l_2___seq_is_prefix a0 a1 := by
  rw [__eo_l_2___seq_is_prefix.eq_def, Eo.__eo_l_2___seq_is_prefix.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_1___seq_is_prefix_same (a0 : Term) (a1 : Term) :
    __eo_l_1___seq_is_prefix a0 a1 = Eo.__eo_l_1___seq_is_prefix a0 a1 := by
  apply Eo.__eo_l_1___seq_is_prefix.induct (fun a0 a1 => __eo_l_1___seq_is_prefix a0 a1 = Eo.__eo_l_1___seq_is_prefix a0 a1) (fun a0 a1 => __seq_is_prefix a0 a1 = Eo.__seq_is_prefix a0 a1) <;> intros <;> (first | rw [__eo_l_1___seq_is_prefix.eq_def, Eo.__eo_l_1___seq_is_prefix.eq_def] | rw [__seq_is_prefix.eq_def, Eo.__seq_is_prefix.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_is_prefix_same (a0 : Term) (a1 : Term) :
    __seq_is_prefix a0 a1 = Eo.__seq_is_prefix a0 a1 := by
  apply Eo.__seq_is_prefix.induct (fun a0 a1 => __eo_l_1___seq_is_prefix a0 a1 = Eo.__eo_l_1___seq_is_prefix a0 a1) (fun a0 a1 => __seq_is_prefix a0 a1 = Eo.__seq_is_prefix a0 a1) <;> intros <;> (first | rw [__eo_l_1___seq_is_prefix.eq_def, Eo.__eo_l_1___seq_is_prefix.eq_def] | rw [__seq_is_prefix.eq_def, Eo.__seq_is_prefix.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_1___seq_find_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_1___seq_find a0 a1 a2 = Eo.__eo_l_1___seq_find a0 a1 a2 := by
  apply Eo.__eo_l_1___seq_find.induct (fun a0 a1 a2 => __eo_l_1___seq_find a0 a1 a2 = Eo.__eo_l_1___seq_find a0 a1 a2) (fun a0 a1 a2 => __seq_find a0 a1 a2 = Eo.__seq_find a0 a1 a2) <;> intros <;> (first | rw [__eo_l_1___seq_find.eq_def, Eo.__eo_l_1___seq_find.eq_def] | rw [__seq_find.eq_def, Eo.__seq_find.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_find_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __seq_find a0 a1 a2 = Eo.__seq_find a0 a1 a2 := by
  apply Eo.__seq_find.induct (fun a0 a1 a2 => __eo_l_1___seq_find a0 a1 a2 = Eo.__eo_l_1___seq_find a0 a1 a2) (fun a0 a1 a2 => __seq_find a0 a1 a2 = Eo.__seq_find a0 a1 a2) <;> intros <;> (first | rw [__eo_l_1___seq_find.eq_def, Eo.__eo_l_1___seq_find.eq_def] | rw [__seq_find.eq_def, Eo.__seq_find.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_list_nth_rec_same (a0 : Term) (a1 : Term) :
    __eo_list_nth_rec a0 a1 = Eo.__eo_list_nth_rec a0 a1 := by
  fun_induction Eo.__eo_list_nth_rec a0 a1 <;> rw [__eo_list_nth_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_list_nth_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_list_nth a0 a1 a2 = Eo.__eo_list_nth a0 a1 a2 := by
  rw [__eo_list_nth.eq_def, Eo.__eo_list_nth.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_element_of_unit_same (a0 : Term) :
    __seq_element_of_unit a0 = Eo.__seq_element_of_unit a0 := by
  rw [__seq_element_of_unit.eq_def, Eo.__seq_element_of_unit.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_eval_replace_all_rec_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) (a4 : Term) :
    __seq_eval_replace_all_rec a0 a1 a2 a3 a4 = Eo.__seq_eval_replace_all_rec a0 a1 a2 a3 a4 := by
  fun_induction Eo.__seq_eval_replace_all_rec a0 a1 a2 a3 a4 <;> rw [__seq_eval_replace_all_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_subsequence_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __seq_subsequence_rec a0 a1 a2 = Eo.__seq_subsequence_rec a0 a1 a2 := by
  fun_induction Eo.__seq_subsequence_rec a0 a1 a2 <;> rw [__seq_subsequence_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_eval_same (a0 : Term) :
    __seq_eval a0 = Eo.__seq_eval a0 := by
  fun_induction Eo.__seq_eval a0 <;> rw [__seq_eval.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_seq_eval_op_same (a0 : Term) :
    __eo_prog_seq_eval_op a0 = Eo.__eo_prog_seq_eval_op a0 := by
  rw [__eo_prog_seq_eval_op.eq_def, Eo.__eo_prog_seq_eval_op.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_fixed_len_re_same (a0 : Term) :
    __str_fixed_len_re a0 = Eo.__str_fixed_len_re a0 := by
  fun_induction Eo.__str_fixed_len_re a0 <;> rw [__str_fixed_len_re.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_mk_str_in_re_concat_star_char_same (a0 : Term) (a1 : Term) :
    __str_mk_str_in_re_concat_star_char a0 a1 = Eo.__str_mk_str_in_re_concat_star_char a0 a1 := by
  fun_induction Eo.__str_mk_str_in_re_concat_star_char a0 a1 <;> rw [__str_mk_str_in_re_concat_star_char.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_str_in_re_concat_star_char_same (a0 : Term) :
    __eo_prog_str_in_re_concat_star_char a0 = Eo.__eo_prog_str_in_re_concat_star_char a0 := by
  rw [__eo_prog_str_in_re_concat_star_char.eq_def, Eo.__eo_prog_str_in_re_concat_star_char.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_split_str_to_re_same (a0 : Term) (a1 : Term) :
    __re_split_str_to_re a0 a1 = Eo.__re_split_str_to_re a0 a1 := by
  fun_induction Eo.__re_split_str_to_re a0 a1 <;> rw [__re_split_str_to_re.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_flatten_same (a0 : Term) (a1 : Term) :
    __re_flatten a0 a1 = Eo.__re_flatten a0 a1 := by
  fun_induction Eo.__re_flatten a0 a1 <;> rw [__re_flatten.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_rev_map_rev_same (a0 : Term) (a1 : Term) :
    __re_rev_map_rev a0 a1 = Eo.__re_rev_map_rev a0 a1 := by
  apply Eo.__re_rev_map_rev.induct (fun a0 a1 => __re_rev_map_rev a0 a1 = Eo.__re_rev_map_rev a0 a1) (fun a0 => __re_rev_comp a0 = Eo.__re_rev_comp a0) <;> intros <;> (first | rw [__re_rev_map_rev.eq_def, Eo.__re_rev_map_rev.eq_def] | rw [__re_rev_comp.eq_def, Eo.__re_rev_comp.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_rev_comp_same (a0 : Term) :
    __re_rev_comp a0 = Eo.__re_rev_comp a0 := by
  apply Eo.__re_rev_comp.induct (fun a0 a1 => __re_rev_map_rev a0 a1 = Eo.__re_rev_map_rev a0 a1) (fun a0 => __re_rev_comp a0 = Eo.__re_rev_comp a0) <;> intros <;> (first | rw [__re_rev_map_rev.eq_def, Eo.__re_rev_map_rev.eq_def] | rw [__re_rev_comp.eq_def, Eo.__re_rev_comp.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_collect_merge_same (a0 : Term) (a1 : Term) :
    __str_collect_merge a0 a1 = Eo.__str_collect_merge a0 a1 := by
  rw [__str_collect_merge.eq_def, Eo.__str_collect_merge.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_collect_same (a0 : Term) :
    __str_collect a0 = Eo.__str_collect a0 := by
  fun_induction Eo.__str_collect a0 <;> rw [__str_collect.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_unflatten_same (a0 : Term) (a1 : Term) :
    __re_unflatten a0 a1 = Eo.__re_unflatten a0 a1 := by
  apply Eo.__re_unflatten.induct (fun a0 a1 => __re_unflatten a0 a1 = Eo.__re_unflatten a0 a1) (fun a0 a1 => __re_unflatten_str a0 a1 = Eo.__re_unflatten_str a0 a1) <;> intros <;> (first | rw [__re_unflatten.eq_def, Eo.__re_unflatten.eq_def] | rw [__re_unflatten_str.eq_def, Eo.__re_unflatten_str.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_unflatten_str_same (a0 : Term) (a1 : Term) :
    __re_unflatten_str a0 a1 = Eo.__re_unflatten_str a0 a1 := by
  apply Eo.__re_unflatten_str.induct (fun a0 a1 => __re_unflatten a0 a1 = Eo.__re_unflatten a0 a1) (fun a0 a1 => __re_unflatten_str a0 a1 = Eo.__re_unflatten_str a0 a1) <;> intros <;> (first | rw [__re_unflatten.eq_def, Eo.__re_unflatten.eq_def] | rw [__re_unflatten_str.eq_def, Eo.__re_unflatten_str.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_membership_re_same (a0 : Term) :
    __str_membership_re a0 = Eo.__str_membership_re a0 := by
  rw [__str_membership_re.eq_def, Eo.__str_membership_re.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_membership_str_same (a0 : Term) :
    __str_membership_str a0 = Eo.__str_membership_str a0 := by
  rw [__str_membership_str.eq_def, Eo.__str_membership_str.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_eval_str_in_re_rec_same (a0 : Term) (a1 : Term) :
    __str_eval_str_in_re_rec a0 a1 = Eo.__str_eval_str_in_re_rec a0 a1 := by
  fun_induction Eo.__str_eval_str_in_re_rec a0 a1 <;> rw [__str_eval_str_in_re_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_re_consume_inter_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __str_re_consume_inter a0 a1 a2 = Eo.__str_re_consume_inter a0 a1 a2 := by
  apply Eo.__str_re_consume_inter.induct
    (fun a0 a1 a2 => __str_re_consume_inter a0 a1 a2 = Eo.__str_re_consume_inter a0 a1 a2)
    (fun a0 a1 a2 => __str_re_consume_rec a0 a1 a2 = Eo.__str_re_consume_rec a0 a1 a2)
    (fun a0 a1 a2 => __str_re_consume_union a0 a1 a2 = Eo.__str_re_consume_union a0 a1 a2) <;>
  intros <;>
  simp only [__str_re_consume_inter, __str_re_consume_rec, __str_re_consume_union,
    Eo.__str_re_consume_inter, Eo.__str_re_consume_rec, Eo.__str_re_consume_union] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_consume_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __str_re_consume_rec a0 a1 a2 = Eo.__str_re_consume_rec a0 a1 a2 := by
  apply Eo.__str_re_consume_rec.induct
    (fun a0 a1 a2 => __str_re_consume_inter a0 a1 a2 = Eo.__str_re_consume_inter a0 a1 a2)
    (fun a0 a1 a2 => __str_re_consume_rec a0 a1 a2 = Eo.__str_re_consume_rec a0 a1 a2)
    (fun a0 a1 a2 => __str_re_consume_union a0 a1 a2 = Eo.__str_re_consume_union a0 a1 a2) <;>
  intros <;>
  simp only [__str_re_consume_inter, __str_re_consume_rec, __str_re_consume_union,
    Eo.__str_re_consume_inter, Eo.__str_re_consume_rec, Eo.__str_re_consume_union] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_consume_union_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __str_re_consume_union a0 a1 a2 = Eo.__str_re_consume_union a0 a1 a2 := by
  apply Eo.__str_re_consume_union.induct
    (fun a0 a1 a2 => __str_re_consume_inter a0 a1 a2 = Eo.__str_re_consume_inter a0 a1 a2)
    (fun a0 a1 a2 => __str_re_consume_rec a0 a1 a2 = Eo.__str_re_consume_rec a0 a1 a2)
    (fun a0 a1 a2 => __str_re_consume_union a0 a1 a2 = Eo.__str_re_consume_union a0 a1 a2) <;>
  intros <;>
  simp only [__str_re_consume_inter, __str_re_consume_rec, __str_re_consume_union,
    Eo.__str_re_consume_inter, Eo.__str_re_consume_rec, Eo.__str_re_consume_union] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_consume_same (a0 : Term) (a1 : Term) :
    __str_re_consume a0 a1 = Eo.__str_re_consume a0 a1 := by
  rw [__str_re_consume.eq_def, Eo.__str_re_consume.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_str_in_re_consume_same (a0 : Term) :
    __eo_prog_str_in_re_consume a0 = Eo.__eo_prog_str_in_re_consume a0 := by
  rw [__eo_prog_str_in_re_consume.eq_def, Eo.__eo_prog_str_in_re_consume.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)


theorem strReConsume_eq (s r : Term) : __str_re_consume s r = Eo.__str_re_consume s r :=
  __str_re_consume_same s r

theorem seqEval_eq (t : Term) : __seq_eval t = Eo.__seq_eval t := __seq_eval_same t

theorem strFixedLenRe_eq (t : Term) : __str_fixed_len_re t = Eo.__str_fixed_len_re t :=
  __str_fixed_len_re_same t

theorem strInReConsume_eq (a : Term) :
    __eo_prog_str_in_re_consume a = Eo.__eo_prog_str_in_re_consume a :=
  __eo_prog_str_in_re_consume_same a

theorem strInReConcatStarChar_eq (a : Term) :
    __eo_prog_str_in_re_concat_star_char a = Eo.__eo_prog_str_in_re_concat_star_char a :=
  __eo_prog_str_in_re_concat_star_char_same a

theorem seqEvalOp_eq (a : Term) : __eo_prog_seq_eval_op a = Eo.__eo_prog_seq_eval_op a :=
  __eo_prog_seq_eval_op_same a

end Telos.NativeStrings
