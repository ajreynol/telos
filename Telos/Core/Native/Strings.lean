import Telos.Core.Native.StringsGen

/-! Equivalence of the executable string, ACI, and clause rules and the CPC specification. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

@[scoped simp] theorem typeof_eq (t : Term) : __eo_typeof t = Eo.__eo_typeof t :=
  (CheckType.inferType t).2

@[scoped simp] theorem __eo_mk_apply_same (a b : Term) :
    __eo_mk_apply a b = Eo.__eo_mk_apply a b := rfl

@[scoped simp] theorem __eo_mk_binary_same :
    __eo_mk_binary = Eo.__eo_mk_binary := rfl

@[scoped simp] theorem __eo_mk_uop1_same :
    __eo_mk_uop1 = Eo.__eo_mk_uop1 := rfl

@[scoped simp] theorem __eo_mk_uop2_same :
    __eo_mk_uop2 = Eo.__eo_mk_uop2 := rfl

@[scoped simp] theorem __eo_is_ok_same (a : Term) :
    __eo_is_ok a = Eo.__eo_is_ok a := rfl

@[scoped simp] theorem __eo_requires_same (a b c : Term) :
    __eo_requires a b c = Eo.__eo_requires a b c := rfl

@[scoped simp] theorem __eo_is_neg_same (a : Term) :
    __eo_is_neg a = Eo.__eo_is_neg a := rfl

@[scoped simp] theorem __eo_len_same (a : Term) :
    __eo_len a = Eo.__eo_len a := rfl

@[scoped simp] theorem __eo_eq_same (a b : Term) :
    __eo_eq a b = Eo.__eo_eq a b := rfl

@[scoped simp] theorem __eo_is_eq_same (a b : Term) :
    __eo_is_eq a b = Eo.__eo_is_eq a b := rfl

@[scoped simp] theorem __eo_is_z_internal_same (a : Term) :
    __eo_is_z_internal a = Eo.__eo_is_z_internal a := rfl

@[scoped simp] theorem __eo_is_str_internal_same (a : Term) :
    __eo_is_str_internal a = Eo.__eo_is_str_internal a := rfl

@[scoped simp] theorem __eo_list_rev_rec_same (a b : Term) :
    __eo_list_rev_rec a b = Eo.__eo_list_rev_rec a b := by
  fun_induction Eo.__eo_list_rev_rec a b <;> rw [__eo_list_rev_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __seq_empty_same (a : Term) :
    __seq_empty a = Eo.__seq_empty a := rfl

@[scoped simp] theorem __str_is_empty_same (a : Term) :
    __str_is_empty a = Eo.__str_is_empty a := rfl

@[scoped simp] theorem __is_seq_const_rec_same (a : Term) :
    __is_seq_const_rec a = Eo.__is_seq_const_rec a := by
  fun_induction Eo.__is_seq_const_rec a <;> rw [__is_seq_const_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_and_same (a b : Term) :
    __eo_and a b = Eo.__eo_and a b := rfl

@[scoped simp] theorem __eo_or_same (a b : Term) :
    __eo_or a b = Eo.__eo_or a b := rfl

@[scoped simp] theorem __eo_add_same (a b : Term) :
    __eo_add a b = Eo.__eo_add a b := rfl

@[scoped simp] theorem __eo_extract_same (a b c : Term) :
    __eo_extract a b c = Eo.__eo_extract a b c := rfl

@[scoped simp] theorem __eo_is_z_same (a : Term) :
    __eo_is_z a = Eo.__eo_is_z a := rfl

@[scoped simp] theorem __eo_is_str_same (a : Term) :
    __eo_is_str a = Eo.__eo_is_str a := rfl

@[scoped simp] theorem __eo_gt_same (a b : Term) :
    __eo_gt a b = Eo.__eo_gt a b := rfl

@[scoped simp] theorem __eo_not_same (a : Term) :
    __eo_not a = Eo.__eo_not a := rfl

@[scoped simp] theorem __eo_ite_same (c t e : Term) :
    __eo_ite c t e = Eo.__eo_ite c t e := rfl

@[scoped simp] theorem __eo_to_z_same (a0 : Term) :
    __eo_to_z a0 = Eo.__eo_to_z a0 := by
  rw [__eo_to_z.eq_def, Eo.__eo_to_z.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_bin_internal_same (a0 : Term) :
    __eo_is_bin_internal a0 = Eo.__eo_is_bin_internal a0 := by
  rw [__eo_is_bin_internal.eq_def, Eo.__eo_is_bin_internal.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_bin_same (a0 : Term) :
    __eo_is_bin a0 = Eo.__eo_is_bin a0 := by
  rw [__eo_is_bin.eq_def, Eo.__eo_is_bin.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __arith_mk_zero_same (a0 : Term) :
    __arith_mk_zero a0 = Eo.__arith_mk_zero a0 := by
  rw [__arith_mk_zero.eq_def, Eo.__arith_mk_zero.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dd_lookup_same (s : native_String) (a0 : DatatypeDecl) :
    __eo_dd_lookup s a0 = Eo.__eo_dd_lookup s a0 := by
  fun_induction Eo.__eo_dd_lookup s a0 <;> rw [__eo_dd_lookup.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_datatype_cons_selectors_rec_same (s : native_String) (dd : DatatypeDecl) (n : native_Nat) (a0 : Datatype) (a1 : native_Nat) (a2 : native_Nat) :
    __eo_datatype_cons_selectors_rec s dd n a0 a1 a2 = Eo.__eo_datatype_cons_selectors_rec s dd n a0 a1 a2 := by
  fun_induction Eo.__eo_datatype_cons_selectors_rec s dd n a0 a1 a2 <;> rw [__eo_datatype_cons_selectors_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dtc_resolve_same (a0 : DatatypeCons) (a1 : DatatypeDecl) :
    __eo_dtc_resolve a0 a1 = Eo.__eo_dtc_resolve a0 a1 := by
  fun_induction Eo.__eo_dtc_resolve a0 a1 <;> rw [__eo_dtc_resolve.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dt_resolve_same (a0 : Datatype) (a1 : DatatypeDecl) :
    __eo_dt_resolve a0 a1 = Eo.__eo_dt_resolve a0 a1 := by
  fun_induction Eo.__eo_dt_resolve a0 a1 <;> rw [__eo_dt_resolve.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dd_resolve_same (s : native_String) (dd : DatatypeDecl) :
    __eo_dd_resolve s dd = Eo.__eo_dd_resolve s dd := by
  rw [__eo_dd_resolve.eq_def, Eo.__eo_dd_resolve.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dt_selectors_main_same (a0 : Term) :
    __eo_dt_selectors_main a0 = Eo.__eo_dt_selectors_main a0 := by
  rw [__eo_dt_selectors_main.eq_def, Eo.__eo_dt_selectors_main.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dt_selectors_same (a0 : Term) :
    __eo_dt_selectors a0 = Eo.__eo_dt_selectors a0 := by
  rw [__eo_dt_selectors.eq_def, Eo.__eo_dt_selectors.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_bool_internal_same (a0 : Term) :
    __eo_is_bool_internal a0 = Eo.__eo_is_bool_internal a0 := by
  rw [__eo_is_bool_internal.eq_def, Eo.__eo_is_bool_internal.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_bool_same (a0 : Term) :
    __eo_is_bool a0 = Eo.__eo_is_bool a0 := by
  rw [__eo_is_bool.eq_def, Eo.__eo_is_bool.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_q_internal_same (a0 : Term) :
    __eo_is_q_internal a0 = Eo.__eo_is_q_internal a0 := by
  rw [__eo_is_q_internal.eq_def, Eo.__eo_is_q_internal.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_q_same (a0 : Term) :
    __eo_is_q a0 = Eo.__eo_is_q a0 := by
  rw [__eo_is_q.eq_def, Eo.__eo_is_q.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_is_non_empty_same (a0 : Term) :
    __seq_is_non_empty a0 = Eo.__seq_is_non_empty a0 := by
  rw [__seq_is_non_empty.eq_def, Eo.__seq_is_non_empty.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __set_is_not_subset_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __set_is_not_subset a0 a1 a2 = Eo.__set_is_not_subset a0 a1 a2 := by
  apply Eo.__set_is_not_subset.induct (fun a0 a1 a2 => __set_is_not_subset a0 a1 a2 = Eo.__set_is_not_subset a0 a1 a2) (fun a0 a1 a2 => __are_distinct_terms_type a0 a1 a2 = Eo.__are_distinct_terms_type a0 a1 a2) (fun a0 a1 => __dt_distinct_terms a0 a1 = Eo.__dt_distinct_terms a0 a1) (fun a0 a1 a2 => __seq_distinct_terms a0 a1 a2 = Eo.__seq_distinct_terms a0 a1 a2) <;> intros <;> (first | rw [__set_is_not_subset.eq_def, Eo.__set_is_not_subset.eq_def] | rw [__are_distinct_terms_type.eq_def, Eo.__are_distinct_terms_type.eq_def] | rw [__dt_distinct_terms.eq_def, Eo.__dt_distinct_terms.eq_def] | rw [__seq_distinct_terms.eq_def, Eo.__seq_distinct_terms.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __are_distinct_terms_type_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __are_distinct_terms_type a0 a1 a2 = Eo.__are_distinct_terms_type a0 a1 a2 := by
  apply Eo.__are_distinct_terms_type.induct (fun a0 a1 a2 => __set_is_not_subset a0 a1 a2 = Eo.__set_is_not_subset a0 a1 a2) (fun a0 a1 a2 => __are_distinct_terms_type a0 a1 a2 = Eo.__are_distinct_terms_type a0 a1 a2) (fun a0 a1 => __dt_distinct_terms a0 a1 = Eo.__dt_distinct_terms a0 a1) (fun a0 a1 a2 => __seq_distinct_terms a0 a1 a2 = Eo.__seq_distinct_terms a0 a1 a2) <;> intros <;> (first | rw [__set_is_not_subset.eq_def, Eo.__set_is_not_subset.eq_def] | rw [__are_distinct_terms_type.eq_def, Eo.__are_distinct_terms_type.eq_def] | rw [__dt_distinct_terms.eq_def, Eo.__dt_distinct_terms.eq_def] | rw [__seq_distinct_terms.eq_def, Eo.__seq_distinct_terms.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __dt_distinct_terms_same (a0 : Term) (a1 : Term) :
    __dt_distinct_terms a0 a1 = Eo.__dt_distinct_terms a0 a1 := by
  apply Eo.__dt_distinct_terms.induct (fun a0 a1 a2 => __set_is_not_subset a0 a1 a2 = Eo.__set_is_not_subset a0 a1 a2) (fun a0 a1 a2 => __are_distinct_terms_type a0 a1 a2 = Eo.__are_distinct_terms_type a0 a1 a2) (fun a0 a1 => __dt_distinct_terms a0 a1 = Eo.__dt_distinct_terms a0 a1) (fun a0 a1 a2 => __seq_distinct_terms a0 a1 a2 = Eo.__seq_distinct_terms a0 a1 a2) <;> intros <;> (first | rw [__set_is_not_subset.eq_def, Eo.__set_is_not_subset.eq_def] | rw [__are_distinct_terms_type.eq_def, Eo.__are_distinct_terms_type.eq_def] | rw [__dt_distinct_terms.eq_def, Eo.__dt_distinct_terms.eq_def] | rw [__seq_distinct_terms.eq_def, Eo.__seq_distinct_terms.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __seq_distinct_terms_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __seq_distinct_terms a0 a1 a2 = Eo.__seq_distinct_terms a0 a1 a2 := by
  apply Eo.__seq_distinct_terms.induct (fun a0 a1 a2 => __set_is_not_subset a0 a1 a2 = Eo.__set_is_not_subset a0 a1 a2) (fun a0 a1 a2 => __are_distinct_terms_type a0 a1 a2 = Eo.__are_distinct_terms_type a0 a1 a2) (fun a0 a1 => __dt_distinct_terms a0 a1 = Eo.__dt_distinct_terms a0 a1) (fun a0 a1 a2 => __seq_distinct_terms a0 a1 a2 = Eo.__seq_distinct_terms a0 a1 a2) <;> intros <;> (first | rw [__set_is_not_subset.eq_def, Eo.__set_is_not_subset.eq_def] | rw [__are_distinct_terms_type.eq_def, Eo.__are_distinct_terms_type.eq_def] | rw [__dt_distinct_terms.eq_def, Eo.__dt_distinct_terms.eq_def] | rw [__seq_distinct_terms.eq_def, Eo.__seq_distinct_terms.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __arith_mk_one_same (a0 : Term) :
    __arith_mk_one a0 = Eo.__arith_mk_one a0 := by
  rw [__arith_mk_one.eq_def, Eo.__arith_mk_one.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil__at__at_TypedList_cons_same (a0 : Term) :
    __eo_nil__at__at_TypedList_cons a0 = Eo.__eo_nil__at__at_TypedList_cons a0 := by
  rw [__eo_nil__at__at_TypedList_cons.eq_def, Eo.__eo_nil__at__at_TypedList_cons.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_bvadd_same (a0 : Term) :
    __eo_nil_bvadd a0 = Eo.__eo_nil_bvadd a0 := by
  rw [__eo_nil_bvadd.eq_def, Eo.__eo_nil_bvadd.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_bvand_same (a0 : Term) :
    __eo_nil_bvand a0 = Eo.__eo_nil_bvand a0 := by
  rw [__eo_nil_bvand.eq_def, Eo.__eo_nil_bvand.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_bvmul_same (a0 : Term) :
    __eo_nil_bvmul a0 = Eo.__eo_nil_bvmul a0 := by
  rw [__eo_nil_bvmul.eq_def, Eo.__eo_nil_bvmul.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_bvor_same (a0 : Term) :
    __eo_nil_bvor a0 = Eo.__eo_nil_bvor a0 := by
  rw [__eo_nil_bvor.eq_def, Eo.__eo_nil_bvor.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_bvxor_same (a0 : Term) :
    __eo_nil_bvxor a0 = Eo.__eo_nil_bvxor a0 := by
  rw [__eo_nil_bvxor.eq_def, Eo.__eo_nil_bvxor.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_mult_same (a0 : Term) :
    __eo_nil_mult a0 = Eo.__eo_nil_mult a0 := by
  rw [__eo_nil_mult.eq_def, Eo.__eo_nil_mult.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_plus_same (a0 : Term) :
    __eo_nil_plus a0 = Eo.__eo_nil_plus a0 := by
  rw [__eo_nil_plus.eq_def, Eo.__eo_nil_plus.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_str_concat_same (a0 : Term) :
    __eo_nil_str_concat a0 = Eo.__eo_nil_str_concat a0 := by
  rw [__eo_nil_str_concat.eq_def, Eo.__eo_nil_str_concat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_nil_same (a0 : Term) (a1 : Term) :
    __eo_nil a0 a1 = Eo.__eo_nil a0 a1 := by
  rw [__eo_nil.eq_def, Eo.__eo_nil.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil__at__at_TypedList_cons_same (a0 : Term) :
    __eo_is_list_nil__at__at_TypedList_cons a0 = Eo.__eo_is_list_nil__at__at_TypedList_cons a0 := by
  rw [__eo_is_list_nil__at__at_TypedList_cons.eq_def, Eo.__eo_is_list_nil__at__at_TypedList_cons.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_bvadd_same (a0 : Term) :
    __eo_is_list_nil_bvadd a0 = Eo.__eo_is_list_nil_bvadd a0 := by
  rw [__eo_is_list_nil_bvadd.eq_def, Eo.__eo_is_list_nil_bvadd.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_bvand_same (a0 : Term) :
    __eo_is_list_nil_bvand a0 = Eo.__eo_is_list_nil_bvand a0 := by
  rw [__eo_is_list_nil_bvand.eq_def, Eo.__eo_is_list_nil_bvand.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_bvmul_same (a0 : Term) :
    __eo_is_list_nil_bvmul a0 = Eo.__eo_is_list_nil_bvmul a0 := by
  rw [__eo_is_list_nil_bvmul.eq_def, Eo.__eo_is_list_nil_bvmul.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_bvor_same (a0 : Term) :
    __eo_is_list_nil_bvor a0 = Eo.__eo_is_list_nil_bvor a0 := by
  rw [__eo_is_list_nil_bvor.eq_def, Eo.__eo_is_list_nil_bvor.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_bvxor_same (a0 : Term) :
    __eo_is_list_nil_bvxor a0 = Eo.__eo_is_list_nil_bvxor a0 := by
  rw [__eo_is_list_nil_bvxor.eq_def, Eo.__eo_is_list_nil_bvxor.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_to_q_same (a0 : Term) :
    __eo_to_q a0 = Eo.__eo_to_q a0 := by
  rw [__eo_to_q.eq_def, Eo.__eo_to_q.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_mult_same (a0 : Term) :
    __eo_is_list_nil_mult a0 = Eo.__eo_is_list_nil_mult a0 := by
  rw [__eo_is_list_nil_mult.eq_def, Eo.__eo_is_list_nil_mult.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_plus_same (a0 : Term) :
    __eo_is_list_nil_plus a0 = Eo.__eo_is_list_nil_plus a0 := by
  rw [__eo_is_list_nil_plus.eq_def, Eo.__eo_is_list_nil_plus.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_str_concat_same (a0 : Term) :
    __eo_is_list_nil_str_concat a0 = Eo.__eo_is_list_nil_str_concat a0 := by
  rw [__eo_is_list_nil_str_concat.eq_def, Eo.__eo_is_list_nil_str_concat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_is_list_nil_same (a0 : Term) (a1 : Term) :
    __eo_is_list_nil a0 a1 = Eo.__eo_is_list_nil a0 a1 := by
  rw [__eo_is_list_nil.eq_def, Eo.__eo_is_list_nil.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_prepend_if_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) :
    __eo_prepend_if a0 a1 a2 a3 = Eo.__eo_prepend_if a0 a1 a2 a3 := by
  rw [__eo_prepend_if.eq_def, Eo.__eo_prepend_if.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_get_nil_rec_same (a b : Term) :
    __eo_get_nil_rec a b = Eo.__eo_get_nil_rec a b := by
  fun_induction Eo.__eo_get_nil_rec a b <;> rw [__eo_get_nil_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_concat_rec_same (a b : Term) :
    __eo_list_concat_rec a b = Eo.__eo_list_concat_rec a b := by
  fun_induction Eo.__eo_list_concat_rec a b <;> rw [__eo_list_concat_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_erase_rec_same (a b : Term) :
    __eo_list_erase_rec a b = Eo.__eo_list_erase_rec a b := by
  fun_induction Eo.__eo_list_erase_rec a b <;> rw [__eo_list_erase_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_repeat_rec_same (a b : Term) (c : native_Nat) :
    __eo_list_repeat_rec a b c = Eo.__eo_list_repeat_rec a b c := by
  fun_induction Eo.__eo_list_repeat_rec a b c <;> rw [__eo_list_repeat_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __are_distinct_terms_list_rec_same (a b c : Term) :
    __are_distinct_terms_list_rec a b c = Eo.__are_distinct_terms_list_rec a b c := by
  fun_induction Eo.__are_distinct_terms_list_rec a b c <;> rw [__are_distinct_terms_list_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __is_seq_const_same (a : Term) :
    __is_seq_const a = Eo.__is_seq_const a := by
  rw [__is_seq_const.eq_def, Eo.__is_seq_const.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_multiset_overapprox_word_same (a : Term) :
    __str_multiset_overapprox_word a = Eo.__str_multiset_overapprox_word a := by
  fun_induction Eo.__str_multiset_overapprox_word a <;> rw [__str_multiset_overapprox_word.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_is_list_same (a b : Term) :
    __eo_is_list a b = Eo.__eo_is_list a b := by
  rw [__eo_is_list.eq_def, Eo.__eo_is_list.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_len_rec_same (a : Term) :
    __eo_list_len_rec a = Eo.__eo_list_len_rec a := by
  fun_induction Eo.__eo_list_len_rec a <;> rw [__eo_list_len_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_concat_same (a b c : Term) :
    __eo_list_concat a b c = Eo.__eo_list_concat a b c := by
  rw [__eo_list_concat.eq_def, Eo.__eo_list_concat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_repeat_same (a b c : Term) :
    __eo_list_repeat a b c = Eo.__eo_list_repeat a b c := by
  rw [__eo_list_repeat.eq_def, Eo.__eo_list_repeat.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __iota_rec_same (a b : Term) :
    __iota_rec a b = Eo.__iota_rec a b := by
  fun_induction Eo.__iota_rec a b <;> rw [__iota_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_flatten_word_rec_same (a b : Term) :
    __str_flatten_word_rec a b = Eo.__str_flatten_word_rec a b := by
  fun_induction Eo.__str_flatten_word_rec a b <;> rw [__str_flatten_word_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_l_1___str_is_compatible_same (a b : Term) :
    __eo_l_1___str_is_compatible a b = Eo.__eo_l_1___str_is_compatible a b := by
  rw [__eo_l_1___str_is_compatible.eq_def, Eo.__eo_l_1___str_is_compatible.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_len_same (a b : Term) :
    __eo_list_len a b = Eo.__eo_list_len a b := by
  rw [__eo_list_len.eq_def, Eo.__eo_list_len.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_rev_same (a b : Term) :
    __eo_list_rev a b = Eo.__eo_list_rev a b := by
  rw [__eo_list_rev.eq_def, Eo.__eo_list_rev.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_erase_same (a b c : Term) :
    __eo_list_erase a b c = Eo.__eo_list_erase a b c := by
  rw [__eo_list_erase.eq_def, Eo.__eo_list_erase.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_list_singleton_intro_same (a b : Term) :
    __eo_list_singleton_intro a b = Eo.__eo_list_singleton_intro a b := by
  rw [__eo_list_singleton_intro.eq_def, Eo.__eo_list_singleton_intro.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_flatten_same (a : Term) :
    __str_flatten a = Eo.__str_flatten a := by
  fun_induction Eo.__str_flatten a <;> rw [__str_flatten.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; grind)

@[scoped simp] theorem __str_is_compatible_same (a b : Term) :
    __str_is_compatible a b = Eo.__str_is_compatible a b := by
  fun_induction Eo.__str_is_compatible a b <;> rw [__str_is_compatible.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_value_len_same (a : Term) :
    __str_value_len a = Eo.__str_value_len a := by
  rw [__str_value_len.eq_def, Eo.__str_value_len.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_overlap_rec_same (a b : Term) :
    __str_overlap_rec a b = Eo.__str_overlap_rec a b := by
  fun_induction Eo.__str_overlap_rec a b <;> rw [__str_overlap_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_multiset_overapprox_same (a : Term) :
    __str_multiset_overapprox a = Eo.__str_multiset_overapprox a := by
  fun_induction Eo.__str_multiset_overapprox a <;> rw [__str_multiset_overapprox.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __str_is_multiset_subset_strict_done_same (a b : Term) :
    __str_is_multiset_subset_strict_done a b = Eo.__str_is_multiset_subset_strict_done a b := by
  fun_induction Eo.__str_is_multiset_subset_strict_done a b <;> rw [__str_is_multiset_subset_strict_done.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

theorem overlapEndpointsCtn_eq (a : Term) :
    __eo_prog_str_overlap_endpoints_ctn a = Eo.__eo_prog_str_overlap_endpoints_ctn a := by
  rw [__eo_prog_str_overlap_endpoints_ctn.eq_def, Eo.__eo_prog_str_overlap_endpoints_ctn.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __str_is_multiset_subset_strict_same (a b c : Term) :
    __str_is_multiset_subset_strict a b c = Eo.__str_is_multiset_subset_strict a b c := by
  fun_induction Eo.__str_is_multiset_subset_strict a b c <;> rw [__str_is_multiset_subset_strict.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

theorem ctnMultisetSubset_eq (a : Term) :
    __eo_prog_str_ctn_multiset_subset a = Eo.__eo_prog_str_ctn_multiset_subset a := by
  rw [__eo_prog_str_ctn_multiset_subset.eq_def, Eo.__eo_prog_str_ctn_multiset_subset.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim)

@[scoped simp] theorem __eo_get_elements_rec_same (a : Term) :
    __eo_get_elements_rec a = Eo.__eo_get_elements_rec a := by
  fun_induction Eo.__eo_get_elements_rec a <;> rw [__eo_get_elements_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_list_singleton_elim_2_same (a : Term) :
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

@[scoped simp] theorem __eo_l_2___get_ai_norm_rec_same (a b c : Term) :
    __eo_l_2___get_ai_norm_rec a b c = Eo.__eo_l_2___get_ai_norm_rec a b c := rfl

@[scoped simp] theorem __eo_l_2___get_a_norm_rec_same (a b c : Term) :
    __eo_l_2___get_a_norm_rec a b c = Eo.__eo_l_2___get_a_norm_rec a b c := rfl

@[scoped simp] theorem __eo_l_3___aci_norm_eq_same (a b : Term) :
    __eo_l_3___aci_norm_eq a b = Eo.__eo_l_3___aci_norm_eq a b := rfl

@[scoped simp] theorem __eo_list_erase_all_rec_same (a b : Term) :
    __eo_list_erase_all_rec a b = Eo.__eo_list_erase_all_rec a b := by
  fun_induction Eo.__eo_list_erase_all_rec a b <;> rw [__eo_list_erase_all_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_list_minclude_rec_same (a b c : Term) :
    __eo_list_minclude_rec a b c = Eo.__eo_list_minclude_rec a b c := by
  fun_induction Eo.__eo_list_minclude_rec a b c <;> rw [__eo_list_minclude_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_list_singleton_elim_same (a b : Term) :
    __eo_list_singleton_elim a b = Eo.__eo_list_singleton_elim a b := by
  rw [__eo_list_singleton_elim.eq_def, Eo.__eo_list_singleton_elim.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_l_1___get_ai_norm_rec_same (a b c : Term) :
    __eo_l_1___get_ai_norm_rec a b c = Eo.__eo_l_1___get_ai_norm_rec a b c := rfl

@[scoped simp] theorem __eo_l_1___get_a_norm_rec_same (a b c : Term) :
    __eo_l_1___get_a_norm_rec a b c = Eo.__eo_l_1___get_a_norm_rec a b c := rfl

@[scoped simp] theorem __eo_list_setof_rec_same (a : Term) :
    __eo_list_setof_rec a = Eo.__eo_list_setof_rec a := by
  fun_induction Eo.__eo_list_setof_rec a <;> rw [__eo_list_setof_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_list_meq_same (a b c : Term) :
    __eo_list_meq a b c = Eo.__eo_list_meq a b c := by
  rw [__eo_list_meq.eq_def, Eo.__eo_list_meq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __get_a_norm_rec_same (a b c : Term) :
    __get_a_norm_rec a b c = Eo.__get_a_norm_rec a b c := by
  fun_induction Eo.__get_a_norm_rec a b c <;> rw [__get_a_norm_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_list_setof_same (a b : Term) :
    __eo_list_setof a b = Eo.__eo_list_setof a b := by
  rw [__eo_list_setof.eq_def, Eo.__eo_list_setof.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __get_a_norm_same (a : Term) :
    __get_a_norm a = Eo.__get_a_norm a := by
  rw [__get_a_norm.eq_def, Eo.__get_a_norm.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_l_2___aci_norm_eq_same (a b : Term) :
    __eo_l_2___aci_norm_eq a b = Eo.__eo_l_2___aci_norm_eq a b := by
  rw [__eo_l_2___aci_norm_eq.eq_def, Eo.__eo_l_2___aci_norm_eq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __get_ai_norm_rec_same (a b c : Term) :
    __get_ai_norm_rec a b c = Eo.__get_ai_norm_rec a b c := by
  fun_induction Eo.__get_ai_norm_rec a b c <;> rw [__get_ai_norm_rec.eq_def] <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __eo_l_1___aci_norm_eq_same (a b : Term) :
    __eo_l_1___aci_norm_eq a b = Eo.__eo_l_1___aci_norm_eq a b := by
  rw [__eo_l_1___aci_norm_eq.eq_def, Eo.__eo_l_1___aci_norm_eq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __get_ai_norm_same (a : Term) :
    __get_ai_norm a = Eo.__get_ai_norm a := by
  rw [__get_ai_norm.eq_def, Eo.__get_ai_norm.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __aci_norm_eq_same (a b : Term) :
    __aci_norm_eq a b = Eo.__aci_norm_eq a b := by
  rw [__aci_norm_eq.eq_def, Eo.__aci_norm_eq.eq_def]
  (try split) <;>
  (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl)

@[scoped simp] theorem __get_aci_normal_form_same (a : Term) :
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

@[scoped simp] theorem toClause_eq (t : Term) : __to_clause t = Eo.__to_clause t := rfl

@[scoped simp] theorem fromClause_eq (t : Term) : __from_clause t = Eo.__from_clause t := by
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
