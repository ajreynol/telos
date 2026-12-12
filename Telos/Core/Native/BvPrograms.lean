import Telos.Core.Native.StringsCore

/-! Equivalence of the executable programs of the bit-vector rules computed by
programs (`bv_bitwise_slicing`, `bv_repeat_elim`, `bv_smulo_elim`, `StringsGen.lean`) and
the CPC specification. -/

open Eo SmtEval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Telos.NativeStrings

@[scoped simp] theorem __bv_bitwidth_same (a0 : Term) :
    __bv_bitwidth a0 = Eo.__bv_bitwidth a0 := by
  rw [__bv_bitwidth.eq_def, Eo.__bv_bitwidth.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __bv_const_to_bitlist_rec_same (a0 : Term) (a1 : Term) :
    __bv_const_to_bitlist_rec a0 a1 = Eo.__bv_const_to_bitlist_rec a0 a1 := by
  fun_induction Eo.__bv_const_to_bitlist_rec a0 a1 <;> rw [__bv_const_to_bitlist_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __bv_get_first_const_child_same (a0 : Term) :
    __bv_get_first_const_child a0 = Eo.__bv_get_first_const_child a0 := by
  fun_induction Eo.__bv_get_first_const_child a0 <;> rw [__bv_get_first_const_child.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __bv_mk_bitwise_slicing_rec_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) (a4 : Term) (a5 : Term) (a6 : Term) :
    __bv_mk_bitwise_slicing_rec a0 a1 a2 a3 a4 a5 a6 = Eo.__bv_mk_bitwise_slicing_rec a0 a1 a2 a3 a4 a5 a6 := by
  fun_induction Eo.__bv_mk_bitwise_slicing_rec a0 a1 a2 a3 a4 a5 a6 <;> rw [__bv_mk_bitwise_slicing_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __bv_mk_bitwise_slicing_same (a0 : Term) :
    __bv_mk_bitwise_slicing a0 = Eo.__bv_mk_bitwise_slicing a0 := by
  rw [__bv_mk_bitwise_slicing.eq_def, Eo.__bv_mk_bitwise_slicing.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

@[scoped simp] theorem __bv_smulo_elim_rec_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) (a4 : Term) (a5 : Term) :
    __bv_smulo_elim_rec a0 a1 a2 a3 a4 a5 = Eo.__bv_smulo_elim_rec a0 a1 a2 a3 a4 a5 := by
  fun_induction Eo.__bv_smulo_elim_rec a0 a1 a2 a3 a4 a5 <;> rw [__bv_smulo_elim_rec.eq_def] <;>
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_bv_bitwise_slicing_same (a0 : Term) :
    __eo_prog_bv_bitwise_slicing a0 = Eo.__eo_prog_bv_bitwise_slicing a0 := by
  rw [__eo_prog_bv_bitwise_slicing.eq_def, Eo.__eo_prog_bv_bitwise_slicing.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_bv_repeat_elim_same (a0 : Term) :
    __eo_prog_bv_repeat_elim a0 = Eo.__eo_prog_bv_repeat_elim a0 := by
  rw [__eo_prog_bv_repeat_elim.eq_def, Eo.__eo_prog_bv_repeat_elim.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_bv_smulo_elim_same (a0 : Term) :
    __eo_prog_bv_smulo_elim a0 = Eo.__eo_prog_bv_smulo_elim a0 := by
  rw [__eo_prog_bv_smulo_elim.eq_def, Eo.__eo_prog_bv_smulo_elim.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)


/-- The recursive case does not follow the generic tactic: its split of the
copy's match leaves the cons's fields unsubstituted, so it unfolds the copy by
its equations instead. -/
@[scoped simp] theorem __bv_umulo_elim_rec_same (a0 : Term) (a1 : Term) (a2 : Term) (a3 : Term) (a4 : Term) (a5 : Term) :
    __bv_umulo_elim_rec a0 a1 a2 a3 a4 a5 = Eo.__bv_umulo_elim_rec a0 a1 a2 a3 a4 a5 := by
  fun_induction Eo.__bv_umulo_elim_rec a0 a1 a2 a3 a4 a5
  case case7 => simp_all (config := { zetaDelta := true }) [__bv_umulo_elim_rec]
  all_goals rw [__bv_umulo_elim_rec.eq_def] <;>
    (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
    first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

theorem __eo_prog_bv_umulo_elim_same (a0 : Term) :
    __eo_prog_bv_umulo_elim a0 = Eo.__eo_prog_bv_umulo_elim a0 := by
  rw [__eo_prog_bv_umulo_elim.eq_def, Eo.__eo_prog_bv_umulo_elim.eq_def]
  (try split) <;> (try split) <;> simp_all (config := { zetaDelta := true }) <;>
  first | rfl | assumption | (exfalso; solve_by_elim) | (exfalso; rename_i h; apply h <;> rfl) | (exfalso; grind)

end Telos.NativeStrings
