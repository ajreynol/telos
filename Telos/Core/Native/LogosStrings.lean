import Cpc.Logos
import Telos.Core.LogosNative

/-! The CPC string operations agree with the functions used by the node
evaluator. The compiler uses these equalities to compile the checker. -/

namespace Telos.LogosNative

open Eo

@[csimp] theorem native_str_len_csimp : @Eo.native_str_len = @native_str_len := rfl

@[csimp] theorem native_str_concat_csimp : @Eo.native_str_concat = @native_str_concat := rfl

@[csimp] theorem native_str_substr_csimp : @Eo.native_str_substr = @native_str_substr := rfl

theorem impl_native_str_indexof_rec_same (s t : List Nat) (i fuel : Nat) :
    impl_native_str_indexof_rec s t i fuel = Eo.impl_native_str_indexof_rec s t i fuel := by
  induction fuel generalizing i <;>
    simp_all [impl_native_str_indexof_rec, Eo.impl_native_str_indexof_rec, native_string_prefix_eq_same]

@[csimp] theorem native_str_indexof_csimp : @Eo.native_str_indexof = @native_str_indexof := by
  funext s t i
  unfold native_str_indexof Eo.native_str_indexof
  simp only [impl_native_str_indexof_rec_same]
  rfl

end Telos.LogosNative
