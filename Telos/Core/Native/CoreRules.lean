import Telos.Core.Native.BvPrograms

/-! Equivalence of the executable programs of rules whose side conditions
compare large shared terms (`eq_resolve`, `and_intro`, `arith_sum_ub`,
`instantiate`, `skolemize`, `dt-cons-eq`, `dt-collapse-selector`, `dt_inst`,
`bv-sub-eliminate`, `bv_poly_norm_eq`, `absorb`; `StringsGen.lean`) and the CPC
specification. Logos compares terms as trees. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

@[scoped simp] theorem __arith_mk_zero_same (a0 : Term) :
    __arith_mk_zero a0 = Eo.__arith_mk_zero a0 := by
  rw [__arith_mk_zero.eq_def, Eo.__arith_mk_zero.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __arith_rel_sum_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) :
    __arith_rel_sum a0 a1 a2 a3 = Eo.__arith_rel_sum a0 a1 a2 a3 := by
  rw [__arith_rel_sum.eq_def, Eo.__arith_rel_sum.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_l_1___assoc_nil_nth_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __eo_l_1___assoc_nil_nth a0 a1 a2 = Eo.__eo_l_1___assoc_nil_nth a0 a1 a2 := by
  apply Eo.__eo_l_1___assoc_nil_nth.induct (fun a0 a1 a2 => __eo_l_1___assoc_nil_nth a0 a1 a2 = Eo.__eo_l_1___assoc_nil_nth a0 a1 a2) (fun a0 a1 a2 => __assoc_nil_nth a0 a1 a2 = Eo.__assoc_nil_nth a0 a1 a2) <;> intros <;> (first | rw [__eo_l_1___assoc_nil_nth.eq_def, Eo.__eo_l_1___assoc_nil_nth.eq_def] | rw [__assoc_nil_nth.eq_def, Eo.__assoc_nil_nth.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __assoc_nil_nth_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __assoc_nil_nth a0 a1 a2 = Eo.__assoc_nil_nth a0 a1 a2 := by
  apply Eo.__assoc_nil_nth.induct (fun a0 a1 a2 => __eo_l_1___assoc_nil_nth a0 a1 a2 = Eo.__eo_l_1___assoc_nil_nth a0 a1 a2) (fun a0 a1 a2 => __assoc_nil_nth a0 a1 a2 = Eo.__assoc_nil_nth a0 a1 a2) <;> intros <;> (first | rw [__eo_l_1___assoc_nil_nth.eq_def, Eo.__eo_l_1___assoc_nil_nth.eq_def] | rw [__assoc_nil_nth.eq_def, Eo.__assoc_nil_nth.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __contains_atomic_term_list_free_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __contains_atomic_term_list_free_rec a0 a1 a2 = Eo.__contains_atomic_term_list_free_rec a0 a1 a2 := by
  fun_induction Eo.__contains_atomic_term_list_free_rec a0 a1 a2 <;> rw [__contains_atomic_term_list_free_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __get_arg_list_rec_same (a0 : Term) (a1 : Term) :
    __get_arg_list_rec a0 a1 = Eo.__get_arg_list_rec a0 a1 := by
  fun_induction Eo.__get_arg_list_rec a0 a1 <;> rw [__get_arg_list_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __tuple_arg_list_same (a0 : Term) :
    __tuple_arg_list a0 = Eo.__tuple_arg_list a0 := by
  fun_induction Eo.__tuple_arg_list a0 <;> rw [__tuple_arg_list.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __dt_arg_list_same (a0 : Term) :
    __dt_arg_list a0 = Eo.__dt_arg_list a0 := by
  rw [__dt_arg_list.eq_def, Eo.__dt_arg_list.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_datatype_constructors_rec_same (s : native_String) (dd : DatatypeDecl) (a0 : Datatype) (a1 : native_Nat) :
    __eo_datatype_constructors_rec s dd a0 a1 = Eo.__eo_datatype_constructors_rec s dd a0 a1 := by
  fun_induction Eo.__eo_datatype_constructors_rec s dd a0 a1 <;> rw [__eo_datatype_constructors_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dd_lookup_same (s : native_String) (a0 : DatatypeDecl) :
    __eo_dd_lookup s a0 = Eo.__eo_dd_lookup s a0 := by
  fun_induction Eo.__eo_dd_lookup s a0 <;> rw [__eo_dd_lookup.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dt_constructors_main_same (a0 : Term) :
    __eo_dt_constructors_main a0 = Eo.__eo_dt_constructors_main a0 := by
  rw [__eo_dt_constructors_main.eq_def, Eo.__eo_dt_constructors_main.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_dt_constructors_same (a0 : Term) :
    __eo_dt_constructors a0 = Eo.__eo_dt_constructors a0 := by
  rw [__eo_dt_constructors.eq_def, Eo.__eo_dt_constructors.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __dt_get_constructors_same (a0 : Term) :
    __dt_get_constructors a0 = Eo.__dt_get_constructors a0 := by
  fun_induction Eo.__dt_get_constructors a0 <;> rw [__dt_get_constructors.eq_def] <;>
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

@[scoped simp] theorem __tuple_get_selectors_rec_same (a0 : Term) (a1 : Term) :
    __tuple_get_selectors_rec a0 a1 = Eo.__tuple_get_selectors_rec a0 a1 := by
  fun_induction Eo.__tuple_get_selectors_rec a0 a1 <;> rw [__tuple_get_selectors_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __dt_get_selectors_same (a0 : Term) (a1 : Term) :
    __dt_get_selectors a0 a1 = Eo.__dt_get_selectors a0 a1 := by
  rw [__dt_get_selectors.eq_def, Eo.__dt_get_selectors.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __dt_get_selectors_of_app_same (a0 : Term) (a1 : Term) :
    __dt_get_selectors_of_app a0 a1 = Eo.__dt_get_selectors_of_app a0 a1 := by
  fun_induction Eo.__dt_get_selectors_of_app a0 a1 <;> rw [__dt_get_selectors_of_app.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_and_intro_same (a0 : Proof) :
    __eo_prog_and_intro a0 = Eo.__eo_prog_and_intro a0 := by
  rw [__eo_prog_and_intro.eq_def, Eo.__eo_prog_and_intro.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_arith_sum_ub_rec_same (a0 : Term) (a1 : Term) :
    __mk_arith_sum_ub_rec a0 a1 = Eo.__mk_arith_sum_ub_rec a0 a1 := by
  fun_induction Eo.__mk_arith_sum_ub_rec a0 a1 <;> rw [__mk_arith_sum_ub_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_arith_sum_ub_same (a0 : Term) :
    __mk_arith_sum_ub a0 = Eo.__mk_arith_sum_ub a0 := by
  rw [__mk_arith_sum_ub.eq_def, Eo.__mk_arith_sum_ub.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_arith_sum_ub_same (a0 : Proof) :
    __eo_prog_arith_sum_ub a0 = Eo.__eo_prog_arith_sum_ub a0 := by
  rw [__eo_prog_arith_sum_ub.eq_def, Eo.__eo_prog_arith_sum_ub.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __eo_zmod_same (a0 : Term) (a1 : Term) :
    __eo_zmod a0 a1 = Eo.__eo_zmod a0 a1 := by
  rw [__eo_zmod.eq_def, Eo.__eo_zmod.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_bv_poly_norm_eq_same (a0 : Term) (a1 : Proof) :
    __eo_prog_bv_poly_norm_eq a0 a1 = Eo.__eo_prog_bv_poly_norm_eq a0 a1 := by
  rw [__eo_prog_bv_poly_norm_eq.eq_def, Eo.__eo_prog_bv_poly_norm_eq.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_bv_sub_eliminate_same (a0 : Term) (a1 : Term) :
    __eo_prog_bv_sub_eliminate a0 a1 = Eo.__eo_prog_bv_sub_eliminate a0 a1 := by
  rw [__eo_prog_bv_sub_eliminate.eq_def, Eo.__eo_prog_bv_sub_eliminate.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_dt_collapse_selector_same (a0 : Term) :
    __eo_prog_dt_collapse_selector a0 = Eo.__eo_prog_dt_collapse_selector a0 := by
  rw [__eo_prog_dt_collapse_selector.eq_def, Eo.__eo_prog_dt_collapse_selector.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_dt_cons_eq_same (a0 : Term) (a1 : Term) :
    __mk_dt_cons_eq a0 a1 = Eo.__mk_dt_cons_eq a0 a1 := by
  fun_induction Eo.__mk_dt_cons_eq a0 a1 <;> rw [__mk_dt_cons_eq.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_dt_cons_eq_same (a0 : Term) :
    __eo_prog_dt_cons_eq a0 = Eo.__eo_prog_dt_cons_eq a0 := by
  rw [__eo_prog_dt_cons_eq.eq_def, Eo.__eo_prog_dt_cons_eq.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_dt_inst_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __mk_dt_inst_rec a0 a1 a2 = Eo.__mk_dt_inst_rec a0 a1 a2 := by
  fun_induction Eo.__mk_dt_inst_rec a0 a1 a2 <;> rw [__mk_dt_inst_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_dt_inst_tuple_rec_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __mk_dt_inst_tuple_rec a0 a1 a2 = Eo.__mk_dt_inst_tuple_rec a0 a1 a2 := by
  fun_induction Eo.__mk_dt_inst_tuple_rec a0 a1 a2 <;> rw [__mk_dt_inst_tuple_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_dt_inst_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __mk_dt_inst a0 a1 a2 = Eo.__mk_dt_inst a0 a1 a2 := by
  rw [__mk_dt_inst.eq_def, Eo.__mk_dt_inst.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_dt_inst_tuple_same (a0 : Term) (a1 : Term) :
    __mk_dt_inst_tuple a0 a1 = Eo.__mk_dt_inst_tuple a0 a1 := by
  rw [__mk_dt_inst_tuple.eq_def, Eo.__mk_dt_inst_tuple.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_dt_inst_prem_same (a0 : Term) (a1 : Term) :
    __mk_dt_inst_prem a0 a1 = Eo.__mk_dt_inst_prem a0 a1 := by
  rw [__mk_dt_inst_prem.eq_def, Eo.__mk_dt_inst_prem.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_dt_inst_same (a0 : Term) :
    __eo_prog_dt_inst a0 = Eo.__eo_prog_dt_inst a0 := by
  rw [__eo_prog_dt_inst.eq_def, Eo.__eo_prog_dt_inst.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_eq_resolve_same (a0 : Proof) (a1 : Proof) :
    __eo_prog_eq_resolve a0 a1 = Eo.__eo_prog_eq_resolve a0 a1 := by
  rw [__eo_prog_eq_resolve.eq_def, Eo.__eo_prog_eq_resolve.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __is_instantiation_same (a0 : Term) (a1 : Term) :
    __is_instantiation a0 a1 = Eo.__is_instantiation a0 a1 := by
  fun_induction Eo.__is_instantiation a0 a1 <;> rw [__is_instantiation.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __substitute_simul_rec_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) (a4 : Term) :
    __substitute_simul_rec a0 a1 a2 a3 a4 = Eo.__substitute_simul_rec a0 a1 a2 a3 a4 := by
  fun_induction Eo.__substitute_simul_rec a0 a1 a2 a3 a4 <;> rw [__substitute_simul_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_instantiate_same (a0 : Term) (a1 : Proof) :
    __eo_prog_instantiate a0 a1 = Eo.__eo_prog_instantiate a0 a1 := by
  rw [__eo_prog_instantiate.eq_def, Eo.__eo_prog_instantiate.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __mk_skolems_same (a0 : Term) (a1 : Term) (a2 : Term) :
    __mk_skolems a0 a1 a2 = Eo.__mk_skolems a0 a1 a2 := by
  fun_induction Eo.__mk_skolems a0 a1 a2 <;> rw [__mk_skolems.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_skolemize_same (a0 : Proof) :
    __eo_prog_skolemize a0 = Eo.__eo_prog_skolemize a0 := by
  rw [__eo_prog_skolemize.eq_def, Eo.__eo_prog_skolemize.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

/-! ### `absorb` -/

theorem is_absorb_same :
    (∀ f b zero, __eo_l_1___is_absorb_rec f b zero = Eo.__eo_l_1___is_absorb_rec f b zero) ∧
    (∀ f b zero, __is_absorb_rec f b zero = Eo.__is_absorb_rec f b zero) := by
  apply Eo.__eo_l_1___is_absorb_rec.mutual_induct
    (fun f b zero => __eo_l_1___is_absorb_rec f b zero = Eo.__eo_l_1___is_absorb_rec f b zero)
    (fun f b zero => __is_absorb_rec f b zero = Eo.__is_absorb_rec f b zero) <;> intros <;>
  (first
    | rw [__eo_l_1___is_absorb_rec.eq_def, Eo.__eo_l_1___is_absorb_rec.eq_def]
    | rw [__is_absorb_rec.eq_def, Eo.__is_absorb_rec.eq_def]) <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __is_absorb_rec_same (a0 a1 a2 : Term) :
    __is_absorb_rec a0 a1 a2 = Eo.__is_absorb_rec a0 a1 a2 := is_absorb_same.2 a0 a1 a2

@[scoped simp] theorem __is_absorb_same (a0 a1 : Term) :
    __is_absorb a0 a1 = Eo.__is_absorb a0 a1 := by
  rw [__is_absorb.eq_def, Eo.__is_absorb.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __get_zero_same (a0 : Term) : __get_zero a0 = Eo.__get_zero a0 := by
  rw [__get_zero.eq_def, Eo.__get_zero.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_absorb_same (a0 : Term) : __eo_prog_absorb a0 = Eo.__eo_prog_absorb a0 := by
  rw [__eo_prog_absorb.eq_def, Eo.__eo_prog_absorb.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

end Telos.NativeStrings
