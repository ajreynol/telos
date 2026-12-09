import Telos.Core.Native.StringsGen

/-! Equivalence of the executable string, ACI, and clause rules and the CPC specification. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

@[local simp] private theorem typeof_eq (t : Term) : __eo_typeof t = Eo.__eo_typeof t :=
  (CheckType.inferType t).2

@[local simp] private theorem __eo_mk_apply_same (a b : Term) :
    __eo_mk_apply a b = Eo.__eo_mk_apply a b := rfl

@[local simp] private theorem __eo_mk_binary_same :
    __eo_mk_binary = Eo.__eo_mk_binary := rfl

@[local simp] private theorem __eo_is_ok_same (a : Term) :
    __eo_is_ok a = Eo.__eo_is_ok a := rfl

@[local simp] private theorem __eo_requires_same (a b c : Term) :
    __eo_requires a b c = Eo.__eo_requires a b c := rfl

@[local simp] private theorem __eo_is_neg_same (a : Term) :
    __eo_is_neg a = Eo.__eo_is_neg a := rfl

@[local simp] private theorem __eo_len_same (a : Term) :
    __eo_len a = Eo.__eo_len a := rfl

@[local simp] private theorem __eo_eq_same (a b : Term) :
    __eo_eq a b = Eo.__eo_eq a b := rfl

@[local simp] private theorem __eo_is_eq_same (a b : Term) :
    __eo_is_eq a b = Eo.__eo_is_eq a b := rfl

@[local simp] private theorem __eo_is_z_internal_same (a : Term) :
    __eo_is_z_internal a = Eo.__eo_is_z_internal a := rfl

@[local simp] private theorem __eo_is_str_internal_same (a : Term) :
    __eo_is_str_internal a = Eo.__eo_is_str_internal a := rfl

@[local simp] private theorem __eo_list_rev_rec_same (a b : Term) :
    __eo_list_rev_rec a b = Eo.__eo_list_rev_rec a b := by
  fun_induction Eo.__eo_list_rev_rec a b <;> rw [__eo_list_rev_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __seq_empty_same (a : Term) :
    __seq_empty a = Eo.__seq_empty a := rfl

@[local simp] private theorem __str_is_empty_same (a : Term) :
    __str_is_empty a = Eo.__str_is_empty a := rfl

@[local simp] private theorem __is_seq_const_rec_same (a : Term) :
    __is_seq_const_rec a = Eo.__is_seq_const_rec a := by
  fun_induction Eo.__is_seq_const_rec a <;> rw [__is_seq_const_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_and_same (a b : Term) :
    __eo_and a b = Eo.__eo_and a b := rfl

@[local simp] private theorem __eo_or_same (a b : Term) :
    __eo_or a b = Eo.__eo_or a b := rfl

@[local simp] private theorem __eo_add_same (a b : Term) :
    __eo_add a b = Eo.__eo_add a b := rfl

@[local simp] private theorem __eo_extract_same (a b c : Term) :
    __eo_extract a b c = Eo.__eo_extract a b c := rfl

@[local simp] private theorem __eo_is_z_same (a : Term) :
    __eo_is_z a = Eo.__eo_is_z a := rfl

@[local simp] private theorem __eo_is_str_same (a : Term) :
    __eo_is_str a = Eo.__eo_is_str a := rfl

@[local simp] private theorem __eo_gt_same (a b : Term) :
    __eo_gt a b = Eo.__eo_gt a b := rfl

@[local simp] private theorem __eo_get_nil_rec_same (a b : Term) :
    __eo_get_nil_rec a b = Eo.__eo_get_nil_rec a b := by
  fun_induction Eo.__eo_get_nil_rec a b <;> rw [__eo_get_nil_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_concat_rec_same (a b : Term) :
    __eo_list_concat_rec a b = Eo.__eo_list_concat_rec a b := by
  fun_induction Eo.__eo_list_concat_rec a b <;> rw [__eo_list_concat_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_erase_rec_same (a b : Term) :
    __eo_list_erase_rec a b = Eo.__eo_list_erase_rec a b := by
  fun_induction Eo.__eo_list_erase_rec a b <;> rw [__eo_list_erase_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_repeat_rec_same (a b : Term) (c : native_Nat) :
    __eo_list_repeat_rec a b c = Eo.__eo_list_repeat_rec a b c := by
  fun_induction Eo.__eo_list_repeat_rec a b c <;> rw [__eo_list_repeat_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __are_distinct_terms_list_rec_same (a b c : Term) :
    __are_distinct_terms_list_rec a b c = Eo.__are_distinct_terms_list_rec a b c := by
  fun_induction Eo.__are_distinct_terms_list_rec a b c <;> rw [__are_distinct_terms_list_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __is_seq_const_same (a : Term) :
    __is_seq_const a = Eo.__is_seq_const a := by
  rw [__is_seq_const.eq_def, Eo.__is_seq_const.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_multiset_overapprox_word_same (a : Term) :
    __str_multiset_overapprox_word a = Eo.__str_multiset_overapprox_word a := by
  fun_induction Eo.__str_multiset_overapprox_word a <;> rw [__str_multiset_overapprox_word.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_is_list_same (a b : Term) :
    __eo_is_list a b = Eo.__eo_is_list a b := by
  rw [__eo_is_list.eq_def, Eo.__eo_is_list.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_len_rec_same (a : Term) :
    __eo_list_len_rec a = Eo.__eo_list_len_rec a := by
  fun_induction Eo.__eo_list_len_rec a <;> rw [__eo_list_len_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_concat_same (a b c : Term) :
    __eo_list_concat a b c = Eo.__eo_list_concat a b c := by
  rw [__eo_list_concat.eq_def, Eo.__eo_list_concat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_repeat_same (a b c : Term) :
    __eo_list_repeat a b c = Eo.__eo_list_repeat a b c := by
  rw [__eo_list_repeat.eq_def, Eo.__eo_list_repeat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __iota_rec_same (a b : Term) :
    __iota_rec a b = Eo.__iota_rec a b := by
  fun_induction Eo.__iota_rec a b <;> rw [__iota_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_flatten_word_rec_same (a b : Term) :
    __str_flatten_word_rec a b = Eo.__str_flatten_word_rec a b := by
  fun_induction Eo.__str_flatten_word_rec a b <;> rw [__str_flatten_word_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_l_1___str_is_compatible_same (a b : Term) :
    __eo_l_1___str_is_compatible a b = Eo.__eo_l_1___str_is_compatible a b := by
  rw [__eo_l_1___str_is_compatible.eq_def, Eo.__eo_l_1___str_is_compatible.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_len_same (a b : Term) :
    __eo_list_len a b = Eo.__eo_list_len a b := by
  rw [__eo_list_len.eq_def, Eo.__eo_list_len.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_rev_same (a b : Term) :
    __eo_list_rev a b = Eo.__eo_list_rev a b := by
  rw [__eo_list_rev.eq_def, Eo.__eo_list_rev.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_erase_same (a b c : Term) :
    __eo_list_erase a b c = Eo.__eo_list_erase a b c := by
  rw [__eo_list_erase.eq_def, Eo.__eo_list_erase.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_list_singleton_intro_same (a b : Term) :
    __eo_list_singleton_intro a b = Eo.__eo_list_singleton_intro a b := by
  rw [__eo_list_singleton_intro.eq_def, Eo.__eo_list_singleton_intro.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_flatten_same (a : Term) :
    __str_flatten a = Eo.__str_flatten a := by
  fun_induction Eo.__str_flatten a <;> rw [__str_flatten.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; grind)

@[local simp] private theorem __str_is_compatible_same (a b : Term) :
    __str_is_compatible a b = Eo.__str_is_compatible a b := by
  fun_induction Eo.__str_is_compatible a b <;> rw [__str_is_compatible.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_value_len_same (a : Term) :
    __str_value_len a = Eo.__str_value_len a := by
  rw [__str_value_len.eq_def, Eo.__str_value_len.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_overlap_rec_same (a b : Term) :
    __str_overlap_rec a b = Eo.__str_overlap_rec a b := by
  fun_induction Eo.__str_overlap_rec a b <;> rw [__str_overlap_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_multiset_overapprox_same (a : Term) :
    __str_multiset_overapprox a = Eo.__str_multiset_overapprox a := by
  fun_induction Eo.__str_multiset_overapprox a <;> rw [__str_multiset_overapprox.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __str_is_multiset_subset_strict_done_same (a b : Term) :
    __str_is_multiset_subset_strict_done a b = Eo.__str_is_multiset_subset_strict_done a b := by
  fun_induction Eo.__str_is_multiset_subset_strict_done a b <;> rw [__str_is_multiset_subset_strict_done.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

theorem overlapEndpointsCtn_eq (a : Term) :
    __eo_prog_str_overlap_endpoints_ctn a = Eo.__eo_prog_str_overlap_endpoints_ctn a := by
  rw [__eo_prog_str_overlap_endpoints_ctn.eq_def, Eo.__eo_prog_str_overlap_endpoints_ctn.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __str_is_multiset_subset_strict_same (a b c : Term) :
    __str_is_multiset_subset_strict a b c = Eo.__str_is_multiset_subset_strict a b c := by
  fun_induction Eo.__str_is_multiset_subset_strict a b c <;> rw [__str_is_multiset_subset_strict.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

theorem ctnMultisetSubset_eq (a : Term) :
    __eo_prog_str_ctn_multiset_subset a = Eo.__eo_prog_str_ctn_multiset_subset a := by
  rw [__eo_prog_str_ctn_multiset_subset.eq_def, Eo.__eo_prog_str_ctn_multiset_subset.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[local simp] private theorem __eo_not_same (a : Term) :
    __eo_not a = Eo.__eo_not a := rfl

@[local simp] private theorem __eo_get_elements_rec_same (a : Term) :
    __eo_get_elements_rec a = Eo.__eo_get_elements_rec a := by
  fun_induction Eo.__eo_get_elements_rec a <;> rw [__eo_get_elements_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_list_singleton_elim_2_same (a : Term) :
    __eo_list_singleton_elim_2 a = Eo.__eo_list_singleton_elim_2 a := rfl

theorem overlapSplitCtn_eq (a : Term) :
    __eo_prog_str_overlap_split_ctn a = Eo.__eo_prog_str_overlap_split_ctn a := by
  rw [__eo_prog_str_overlap_split_ctn.eq_def, Eo.__eo_prog_str_overlap_split_ctn.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

theorem overlapEndpointsReplace_eq (a : Term) :
    __eo_prog_str_overlap_endpoints_replace a = Eo.__eo_prog_str_overlap_endpoints_replace a := by
  rw [__eo_prog_str_overlap_endpoints_replace.eq_def, Eo.__eo_prog_str_overlap_endpoints_replace.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_l_2___get_ai_norm_rec_same (a b c : Term) :
    __eo_l_2___get_ai_norm_rec a b c = Eo.__eo_l_2___get_ai_norm_rec a b c := rfl

@[local simp] private theorem __eo_l_2___get_a_norm_rec_same (a b c : Term) :
    __eo_l_2___get_a_norm_rec a b c = Eo.__eo_l_2___get_a_norm_rec a b c := rfl

@[local simp] private theorem __eo_l_3___aci_norm_eq_same (a b : Term) :
    __eo_l_3___aci_norm_eq a b = Eo.__eo_l_3___aci_norm_eq a b := rfl

@[local simp] private theorem __eo_list_erase_all_rec_same (a b : Term) :
    __eo_list_erase_all_rec a b = Eo.__eo_list_erase_all_rec a b := by
  fun_induction Eo.__eo_list_erase_all_rec a b <;> rw [__eo_list_erase_all_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_list_minclude_rec_same (a b c : Term) :
    __eo_list_minclude_rec a b c = Eo.__eo_list_minclude_rec a b c := by
  fun_induction Eo.__eo_list_minclude_rec a b c <;> rw [__eo_list_minclude_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_list_singleton_elim_same (a b : Term) :
    __eo_list_singleton_elim a b = Eo.__eo_list_singleton_elim a b := by
  rw [__eo_list_singleton_elim.eq_def, Eo.__eo_list_singleton_elim.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_l_1___get_ai_norm_rec_same (a b c : Term) :
    __eo_l_1___get_ai_norm_rec a b c = Eo.__eo_l_1___get_ai_norm_rec a b c := rfl

@[local simp] private theorem __eo_l_1___get_a_norm_rec_same (a b c : Term) :
    __eo_l_1___get_a_norm_rec a b c = Eo.__eo_l_1___get_a_norm_rec a b c := rfl

@[local simp] private theorem __eo_list_setof_rec_same (a : Term) :
    __eo_list_setof_rec a = Eo.__eo_list_setof_rec a := by
  fun_induction Eo.__eo_list_setof_rec a <;> rw [__eo_list_setof_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_list_meq_same (a b c : Term) :
    __eo_list_meq a b c = Eo.__eo_list_meq a b c := by
  rw [__eo_list_meq.eq_def, Eo.__eo_list_meq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __get_a_norm_rec_same (a b c : Term) :
    __get_a_norm_rec a b c = Eo.__get_a_norm_rec a b c := by
  fun_induction Eo.__get_a_norm_rec a b c <;> rw [__get_a_norm_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_list_setof_same (a b : Term) :
    __eo_list_setof a b = Eo.__eo_list_setof a b := by
  rw [__eo_list_setof.eq_def, Eo.__eo_list_setof.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __get_a_norm_same (a : Term) :
    __get_a_norm a = Eo.__get_a_norm a := by
  rw [__get_a_norm.eq_def, Eo.__get_a_norm.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_l_2___aci_norm_eq_same (a b : Term) :
    __eo_l_2___aci_norm_eq a b = Eo.__eo_l_2___aci_norm_eq a b := by
  rw [__eo_l_2___aci_norm_eq.eq_def, Eo.__eo_l_2___aci_norm_eq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __get_ai_norm_rec_same (a b c : Term) :
    __get_ai_norm_rec a b c = Eo.__get_ai_norm_rec a b c := by
  fun_induction Eo.__get_ai_norm_rec a b c <;> rw [__get_ai_norm_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __eo_l_1___aci_norm_eq_same (a b : Term) :
    __eo_l_1___aci_norm_eq a b = Eo.__eo_l_1___aci_norm_eq a b := by
  rw [__eo_l_1___aci_norm_eq.eq_def, Eo.__eo_l_1___aci_norm_eq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __get_ai_norm_same (a : Term) :
    __get_ai_norm a = Eo.__get_ai_norm a := by
  rw [__get_ai_norm.eq_def, Eo.__get_ai_norm.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __aci_norm_eq_same (a b : Term) :
    __aci_norm_eq a b = Eo.__aci_norm_eq a b := by
  rw [__aci_norm_eq.eq_def, Eo.__aci_norm_eq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem __get_aci_normal_form_same (a : Term) :
    __get_aci_normal_form a = Eo.__get_aci_normal_form a := by
  rw [__get_aci_normal_form.eq_def, Eo.__get_aci_normal_form.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

theorem aciNorm_eq (a : Term) :
    __eo_prog_aci_norm a = Eo.__eo_prog_aci_norm a := by
  rw [__eo_prog_aci_norm.eq_def, Eo.__eo_prog_aci_norm.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[local simp] private theorem toClause_eq (t : Term) : __to_clause t = Eo.__to_clause t := rfl

@[local simp] private theorem __eo_ite_same (c t e : Term) :
    __eo_ite c t e = Eo.__eo_ite c t e := rfl

@[local simp] private theorem fromClause_eq (t : Term) : __from_clause t = Eo.__from_clause t := by
  rw [__from_clause.eq_def, Eo.__from_clause.eq_def]
  split <;> split <;> simp_all

theorem resolution_eq (pol pivot : Term) (p q : Proof) :
    __eo_prog_resolution pol pivot p q = Eo.__eo_prog_resolution pol pivot p q := by
  rw [__eo_prog_resolution.eq_def, Eo.__eo_prog_resolution.eq_def]
  split <;> split <;> simp_all (config := { zetaDelta := true })

theorem factoring_eq (p : Proof) : __eo_prog_factoring p = Eo.__eo_prog_factoring p := by
  cases p <;> simp [__eo_prog_factoring, Eo.__eo_prog_factoring]

theorem indexofContainsConcatPre_eq (a b c d : Term) :
    __eo_prog_str_indexof_contains_concat_pre a b c d =
      Eo.__eo_prog_str_indexof_contains_concat_pre a b c d := by
  rw [__eo_prog_str_indexof_contains_concat_pre.eq_def, Eo.__eo_prog_str_indexof_contains_concat_pre.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true })

theorem substrLenInclude_eq (a b c d : Term) (p : Proof) :
    __eo_prog_str_substr_len_include a b c d p = Eo.__eo_prog_str_substr_len_include a b c d p := by
  rw [__eo_prog_str_substr_len_include.eq_def, Eo.__eo_prog_str_substr_len_include.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | (exfalso; rename_i h; apply h <;> rfl)

end Telos.NativeStrings
