import Cpc.Logos
import Telos.Core.LogosNative

/-!
# Logos's string primitives, compiled in telos

The string primitives that `Cpc/Logos.lean` defines (not `SmtEval`'s, which
`Telos/Core/LogosNative.lean` copies), copied, with `@[csimp]` lemmas as there.
-/

namespace Telos.LogosNative

open Eo

def native_str_len (x : List Nat) : Int := Int.ofNat x.length
@[csimp] theorem native_str_len_csimp : @Eo.native_str_len = @native_str_len := rfl

def native_str_concat (x y : List Nat) : List Nat := x ++ y
@[csimp] theorem native_str_concat_csimp : @Eo.native_str_concat = @native_str_concat := rfl

def native_str_substr (s : List Nat) (i n : Int) : List Nat :=
  let len : Int := native_str_len s
  if i < 0 || n <= 0 || i >= len then
    []
  else
    let start : Nat := Int.toNat i
    let take : Nat := Int.toNat (min n (len - i))
    (s.drop start).take take
@[csimp] theorem native_str_substr_csimp : @Eo.native_str_substr = @native_str_substr := rfl

def impl_native_str_indexof_rec (s t : List Nat) (i fuel : Nat) : Int :=
  match fuel with
  | 0 => -1
  | fuel + 1 =>
      if native_string_prefix_eq t (s.drop i) then
        Int.ofNat i
      else
        impl_native_str_indexof_rec s t (i + 1) fuel

theorem impl_native_str_indexof_rec_same (s t : List Nat) (i fuel : Nat) :
    impl_native_str_indexof_rec s t i fuel = Eo.impl_native_str_indexof_rec s t i fuel := by
  induction fuel generalizing i <;>
    simp_all [impl_native_str_indexof_rec, Eo.impl_native_str_indexof_rec, native_string_prefix_eq_same]

def native_str_indexof (s t : List Nat) (i : Int) : Int :=
  if i < 0 then
    -1
  else
    let sLen := Int.toNat (native_str_len s)
    let start := Int.toNat i
    let tLen := Int.toNat (native_str_len t)
    if _h : start + tLen <= sLen then
      impl_native_str_indexof_rec s t start (sLen - (start + tLen) + 1)
    else
      -1

@[csimp] theorem native_str_indexof_csimp : @Eo.native_str_indexof = @native_str_indexof := by
  funext s t i
  unfold native_str_indexof Eo.native_str_indexof
  simp only [impl_native_str_indexof_rec_same]
  rfl

end Telos.LogosNative
