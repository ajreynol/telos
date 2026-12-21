import TelosTests.Native.StringsRe

/-! Equivalence of the executable programs of the core rules of the strings
solver (`concat_eq`, `concat_split`, `re_unfold_pos`, …, `StringsGen.lean`)
and the CPC specification. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

@[scoped simp] theorem __eo_l_1___str_strip_prefix_same (a0 : Term) (a1 : Term) :
    __eo_l_1___str_strip_prefix a0 a1 = Eo.__eo_l_1___str_strip_prefix a0 a1 := by
  rw [__eo_l_1___str_strip_prefix.eq_def, Eo.__eo_l_1___str_strip_prefix.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_neg_same (a0 : Term) :
    __eo_neg a0 = Eo.__eo_neg a0 := by
  rw [__eo_neg.eq_def, Eo.__eo_neg.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_concat_cprop_same (a0 : Term) (a1 : Proof) (a2 : Proof) :
    __eo_prog_concat_cprop a0 a1 a2 = Eo.__eo_prog_concat_cprop a0 a1 a2 := by
  rw [__eo_prog_concat_cprop.eq_def, Eo.__eo_prog_concat_cprop.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_concat_csplit_same (a0 : Term) (a1 : Proof) (a2 : Proof) :
    __eo_prog_concat_csplit a0 a1 a2 = Eo.__eo_prog_concat_csplit a0 a1 a2 := by
  rw [__eo_prog_concat_csplit.eq_def, Eo.__eo_prog_concat_csplit.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __pair_first_same (a0 : Term) :
    __pair_first a0 = Eo.__pair_first a0 := by
  rw [__pair_first.eq_def, Eo.__pair_first.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __pair_second_same (a0 : Term) :
    __pair_second a0 = Eo.__pair_second a0 := by
  rw [__pair_second.eq_def, Eo.__pair_second.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_strip_prefix_same (a0 : Term) (a1 : Term) :
    __str_strip_prefix a0 a1 = Eo.__str_strip_prefix a0 a1 := by
  fun_induction Eo.__str_strip_prefix a0 a1 <;> rw [__str_strip_prefix.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_concat_eq_same (a0 : Term) (a1 : Proof) :
    __eo_prog_concat_eq a0 a1 = Eo.__eo_prog_concat_eq a0 a1 := by
  rw [__eo_prog_concat_eq.eq_def, Eo.__eo_prog_concat_eq.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_unify_split_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __str_unify_split a0 a1 a2 = Eo.__str_unify_split a0 a1 a2 := by
  rw [__str_unify_split.eq_def, Eo.__str_unify_split.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_concat_lprop_same (a0 : Term) (a1 : Proof) (a2 : Proof) :
    __eo_prog_concat_lprop a0 a1 a2 = Eo.__eo_prog_concat_lprop a0 a1 a2 := by
  rw [__eo_prog_concat_lprop.eq_def, Eo.__eo_prog_concat_lprop.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_concat_split_same (a0 : Term) (a1 : Proof) (a2 : Proof) :
    __eo_prog_concat_split a0 a1 a2 = Eo.__eo_prog_concat_split a0 a1 a2 := by
  rw [__eo_prog_concat_split.eq_def, Eo.__eo_prog_concat_split.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_concat_unify_same (a0 : Term) (a1 : Proof) (a2 : Proof) :
    __eo_prog_concat_unify a0 a1 a2 = Eo.__eo_prog_concat_unify a0 a1 a2 := by
  rw [__eo_prog_concat_unify.eq_def, Eo.__eo_prog_concat_unify.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __is_closed_rec_same (a0 : Term) (a1 : Term) :
    __is_closed_rec a0 a1 = Eo.__is_closed_rec a0 a1 := by
  fun_induction Eo.__is_closed_rec a0 a1 <;> rw [__is_closed_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_eq_elim_same (a0 : Term) :
    __eo_prog_re_eq_elim a0 = Eo.__eo_prog_re_eq_elim a0 := by
  rw [__eo_prog_re_eq_elim.eq_def, Eo.__eo_prog_re_eq_elim.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_inter_same (a0 : Proof) (a1 : Proof) :
    __eo_prog_re_inter a0 a1 = Eo.__eo_prog_re_inter a0 a1 := by
  rw [__eo_prog_re_inter.eq_def, Eo.__eo_prog_re_inter.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_is_unbound_wildcard_same (a0 : Term) :
    __re_is_unbound_wildcard a0 = Eo.__re_is_unbound_wildcard a0 := by
  fun_induction Eo.__re_is_unbound_wildcard a0 <;> rw [__re_is_unbound_wildcard.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_re_includes_lhs_union_same (a0 : Term) (a1 : Term) :
    __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1 := by
  apply Eo.__str_re_includes_lhs_union.induct
    (fun a0 a1 => __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1) (fun a0 a1 => __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1) (fun a0 a1 a2 a3 => __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3) (fun a0 a1 => __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1) (fun a0 a1 => __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1) (fun a0 a1 => __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1) <;>
  intros <;>
  simp only [__str_re_includes_lhs_union, __str_re_includes_rec, __str_re_includes_concat, __str_re_includes_base_rec, __str_re_includes_lhs_star, __str_re_includes_rhs_inter,
    Eo.__str_re_includes_lhs_union, Eo.__str_re_includes_rec, Eo.__str_re_includes_concat, Eo.__str_re_includes_base_rec, Eo.__str_re_includes_lhs_star, Eo.__str_re_includes_rhs_inter] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_includes_rec_same (a0 : Term) (a1 : Term) :
    __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1 := by
  apply Eo.__str_re_includes_rec.induct
    (fun a0 a1 => __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1) (fun a0 a1 => __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1) (fun a0 a1 a2 a3 => __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3) (fun a0 a1 => __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1) (fun a0 a1 => __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1) (fun a0 a1 => __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1) <;>
  intros <;>
  simp only [__str_re_includes_lhs_union, __str_re_includes_rec, __str_re_includes_concat, __str_re_includes_base_rec, __str_re_includes_lhs_star, __str_re_includes_rhs_inter,
    Eo.__str_re_includes_lhs_union, Eo.__str_re_includes_rec, Eo.__str_re_includes_concat, Eo.__str_re_includes_base_rec, Eo.__str_re_includes_lhs_star, Eo.__str_re_includes_rhs_inter] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_includes_concat_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) :
    __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3 := by
  apply Eo.__str_re_includes_concat.induct
    (fun a0 a1 => __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1) (fun a0 a1 => __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1) (fun a0 a1 a2 a3 => __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3) (fun a0 a1 => __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1) (fun a0 a1 => __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1) (fun a0 a1 => __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1) <;>
  intros <;>
  simp only [__str_re_includes_lhs_union, __str_re_includes_rec, __str_re_includes_concat, __str_re_includes_base_rec, __str_re_includes_lhs_star, __str_re_includes_rhs_inter,
    Eo.__str_re_includes_lhs_union, Eo.__str_re_includes_rec, Eo.__str_re_includes_concat, Eo.__str_re_includes_base_rec, Eo.__str_re_includes_lhs_star, Eo.__str_re_includes_rhs_inter] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_includes_base_rec_same (a0 : Term) (a1 : Term) :
    __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1 := by
  apply Eo.__str_re_includes_base_rec.induct
    (fun a0 a1 => __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1) (fun a0 a1 => __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1) (fun a0 a1 a2 a3 => __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3) (fun a0 a1 => __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1) (fun a0 a1 => __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1) (fun a0 a1 => __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1) <;>
  intros <;>
  simp only [__str_re_includes_lhs_union, __str_re_includes_rec, __str_re_includes_concat, __str_re_includes_base_rec, __str_re_includes_lhs_star, __str_re_includes_rhs_inter,
    Eo.__str_re_includes_lhs_union, Eo.__str_re_includes_rec, Eo.__str_re_includes_concat, Eo.__str_re_includes_base_rec, Eo.__str_re_includes_lhs_star, Eo.__str_re_includes_rhs_inter] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_includes_lhs_star_same (a0 : Term) (a1 : Term) :
    __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1 := by
  apply Eo.__str_re_includes_lhs_star.induct
    (fun a0 a1 => __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1) (fun a0 a1 => __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1) (fun a0 a1 a2 a3 => __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3) (fun a0 a1 => __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1) (fun a0 a1 => __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1) (fun a0 a1 => __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1) <;>
  intros <;>
  simp only [__str_re_includes_lhs_union, __str_re_includes_rec, __str_re_includes_concat, __str_re_includes_base_rec, __str_re_includes_lhs_star, __str_re_includes_rhs_inter,
    Eo.__str_re_includes_lhs_union, Eo.__str_re_includes_rec, Eo.__str_re_includes_concat, Eo.__str_re_includes_base_rec, Eo.__str_re_includes_lhs_star, Eo.__str_re_includes_rhs_inter] <;>
  simp_all (config := { zetaDelta := true })

@[scoped simp] theorem __str_re_includes_rhs_inter_same (a0 : Term) (a1 : Term) :
    __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1 := by
  apply Eo.__str_re_includes_rhs_inter.induct
    (fun a0 a1 => __str_re_includes_lhs_union a0 a1 = Eo.__str_re_includes_lhs_union a0 a1) (fun a0 a1 => __str_re_includes_rec a0 a1 = Eo.__str_re_includes_rec a0 a1) (fun a0 a1 a2 a3 => __str_re_includes_concat a0 a1 a2 a3 = Eo.__str_re_includes_concat a0 a1 a2 a3) (fun a0 a1 => __str_re_includes_base_rec a0 a1 = Eo.__str_re_includes_base_rec a0 a1) (fun a0 a1 => __str_re_includes_lhs_star a0 a1 = Eo.__str_re_includes_lhs_star a0 a1) (fun a0 a1 => __str_re_includes_rhs_inter a0 a1 = Eo.__str_re_includes_rhs_inter a0 a1) <;>
  intros <;>
  simp only [__str_re_includes_lhs_union, __str_re_includes_rec, __str_re_includes_concat, __str_re_includes_base_rec, __str_re_includes_lhs_star, __str_re_includes_rhs_inter,
    Eo.__str_re_includes_lhs_union, Eo.__str_re_includes_rec, Eo.__str_re_includes_concat, Eo.__str_re_includes_base_rec, Eo.__str_re_includes_lhs_star, Eo.__str_re_includes_rhs_inter] <;>
  simp_all (config := { zetaDelta := true })

theorem __eo_prog_re_inter_inclusion_same (a0 : Term) :
    __eo_prog_re_inter_inclusion a0 = Eo.__eo_prog_re_inter_inclusion a0 := by
  rw [__eo_prog_re_inter_inclusion.eq_def, Eo.__eo_prog_re_inter_inclusion.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __str_mk_re_loop_elim_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __str_mk_re_loop_elim_rec a0 a1 a2 = Eo.__str_mk_re_loop_elim_rec a0 a1 a2 := by
  fun_induction Eo.__str_mk_re_loop_elim_rec a0 a1 a2 <;> rw [__str_mk_re_loop_elim_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_loop_elim_same (a0 : Term) :
    __eo_prog_re_loop_elim a0 = Eo.__eo_prog_re_loop_elim a0 := by
  rw [__eo_prog_re_loop_elim.eq_def, Eo.__eo_prog_re_loop_elim.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_re_unfold_neg_same (a0 : Term) (a1 : Term) :
    __mk_re_unfold_neg a0 a1 = Eo.__mk_re_unfold_neg a0 a1 := by
  rw [__mk_re_unfold_neg.eq_def, Eo.__mk_re_unfold_neg.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_unfold_neg_same (a0 : Proof) :
    __eo_prog_re_unfold_neg a0 = Eo.__eo_prog_re_unfold_neg a0 := by
  rw [__eo_prog_re_unfold_neg.eq_def, Eo.__eo_prog_re_unfold_neg.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_re_unfold_neg_concat_fixed_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __mk_re_unfold_neg_concat_fixed a0 a1 a2 = Eo.__mk_re_unfold_neg_concat_fixed a0 a1 a2 := by
  rw [__mk_re_unfold_neg_concat_fixed.eq_def, Eo.__mk_re_unfold_neg_concat_fixed.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_unfold_neg_concat_fixed_same (a0 : Term) (a1 : Proof) :
    __eo_prog_re_unfold_neg_concat_fixed a0 a1 = Eo.__eo_prog_re_unfold_neg_concat_fixed a0 a1 := by
  rw [__eo_prog_re_unfold_neg_concat_fixed.eq_def, Eo.__eo_prog_re_unfold_neg_concat_fixed.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_re_unfold_pos_star_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __mk_re_unfold_pos_star a0 a1 a2 = Eo.__mk_re_unfold_pos_star a0 a1 a2 := by
  rw [__mk_re_unfold_pos_star.eq_def, Eo.__mk_re_unfold_pos_star.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __re_unfold_pos_concat_rec_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) :
    __re_unfold_pos_concat_rec a0 a1 a2 a3 = Eo.__re_unfold_pos_concat_rec a0 a1 a2 a3 := by
  fun_induction Eo.__re_unfold_pos_concat_rec a0 a1 a2 a3 <;> rw [__re_unfold_pos_concat_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_re_unfold_pos_same (a0 : Term) (a1 : Term) :
    __mk_re_unfold_pos a0 a1 = Eo.__mk_re_unfold_pos a0 a1 := by
  rw [__mk_re_unfold_pos.eq_def, Eo.__mk_re_unfold_pos.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_unfold_pos_same (a0 : Proof) :
    __eo_prog_re_unfold_pos a0 = Eo.__eo_prog_re_unfold_pos a0 := by
  rw [__eo_prog_re_unfold_pos.eq_def, Eo.__eo_prog_re_unfold_pos.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_re_union_inclusion_same (a0 : Term) :
    __eo_prog_re_union_inclusion a0 = Eo.__eo_prog_re_union_inclusion a0 := by
  rw [__eo_prog_re_union_inclusion.eq_def, Eo.__eo_prog_re_union_inclusion.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_str_in_re_eval_same (a0 : Term) :
    __eo_prog_str_in_re_eval a0 = Eo.__eo_prog_str_in_re_eval a0 := by
  rw [__eo_prog_str_in_re_eval.eq_def, Eo.__eo_prog_str_in_re_eval.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_code_inj_same (a0 : Term) (a1 : Term) :
    __eo_prog_string_code_inj a0 a1 = Eo.__eo_prog_string_code_inj a0 a1 := by
  rw [__eo_prog_string_code_inj.eq_def, Eo.__eo_prog_string_code_inj.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_decompose_same (a0 : Term) (a1 : Proof) (a2 : Proof) :
    __eo_prog_string_decompose a0 a1 a2 = Eo.__eo_prog_string_decompose a0 a1 a2 := by
  rw [__eo_prog_string_decompose.eq_def, Eo.__eo_prog_string_decompose.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_str_eager_reduction_same (a0 : Term) :
    __mk_str_eager_reduction a0 = Eo.__mk_str_eager_reduction a0 := by
  rw [__mk_str_eager_reduction.eq_def, Eo.__mk_str_eager_reduction.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_eager_reduction_same (a0 : Term) :
    __eo_prog_string_eager_reduction a0 = Eo.__eo_prog_string_eager_reduction a0 := by
  rw [__eo_prog_string_eager_reduction.eq_def, Eo.__eo_prog_string_eager_reduction.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem strReductionPred_eq : __str_reduction_pred = Eo.__str_reduction_pred := by
  have typeEq : __eo_typeof = Eo.__eo_typeof := funext typeof_eq
  have nilEq : __eo_nil = Eo.__eo_nil := funext fun op => funext (__eo_nil_same op)
  have lenEq : __str_value_len = Eo.__str_value_len := funext __str_value_len_same
  unfold __str_reduction_pred Eo.__str_reduction_pred
  rw [typeEq, nilEq, lenEq] <;> rfl

@[scoped simp] theorem __str_mk_ext_deq_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) :
    __str_mk_ext_deq a0 a1 a2 a3 = Eo.__str_mk_ext_deq a0 a1 a2 a3 := by
  rw [__str_mk_ext_deq.eq_def, Eo.__str_mk_ext_deq.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_ext_same (a0 : Proof) :
    __eo_prog_string_ext a0 = Eo.__eo_prog_string_ext a0 := by
  rw [__eo_prog_string_ext.eq_def, Eo.__eo_prog_string_ext.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_length_non_empty_same (a0 : Proof) :
    __eo_prog_string_length_non_empty a0 = Eo.__eo_prog_string_length_non_empty a0 := by
  rw [__eo_prog_string_length_non_empty.eq_def, Eo.__eo_prog_string_length_non_empty.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_length_pos_same (a0 : Term) :
    __eo_prog_string_length_pos a0 = Eo.__eo_prog_string_length_pos a0 := by
  rw [__eo_prog_string_length_pos.eq_def, Eo.__eo_prog_string_length_pos.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_string_seq_unit_inj_same (a0 : Proof) :
    __eo_prog_string_seq_unit_inj a0 = Eo.__eo_prog_string_seq_unit_inj a0 := by
  rw [__eo_prog_string_seq_unit_inj.eq_def, Eo.__eo_prog_string_seq_unit_inj.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)


end Telos.NativeStrings
