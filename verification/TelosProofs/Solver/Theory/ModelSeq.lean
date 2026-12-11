import Cpc.SmtModel
import Telos.Solver.Theory.ModelSeq

/-! The sequence pattern matcher commutes with an interpretation of model
values that preserves their equality. This includes the model interpretation
proved sound in `Solver/Theory/Model.lean`. -/

open Smtm SmtEval

namespace Telos.Solver.SequencePattern

variable (f : MVal → SmtValue)
variable (hf : ∀ a b, a.veq b = true ↔ f a = f b)

def toS : Re → SmtRegLan
  | .empty => .empty
  | .epsilon => .epsilon
  | .elem v => .char (f v)
  | .concat a b => .concat (toS a) (toS b)
  | .union a b => .union (toS a) (toS b)

include hf in
theorem ceq_iff : ∀ a b, ceq a b = true ↔ toS f a = toS f b := by
  intro a
  induction a with
  | concat a b iha ihb | union a b iha ihb =>
    intro b; cases b <;> simp [ceq, toS, iha, ihb]
  | _ => intro b; cases b <;> simp [ceq, toS, hf]

theorem concat_toS (a b : Re) : toS f (concat a b) = native_re_concat (toS f a) (toS f b) := by
  cases a <;> cases b <;> rfl

include hf in
theorem union_toS (a b : Re) : toS f (union a b) = native_re_union (toS f a) (toS f b) := by
  cases a <;> cases b <;> simp only [union, native_re_union, toS] <;>
    first
    | rfl
    | (split <;> rename_i h <;> rw [ceq_iff f hf] at h <;> simp_all [toS])

theorem nullable_toS (r : Re) : native_re_nullable (toS f r) = nullable r := by
  induction r <;> simp_all [toS, native_re_nullable, nullable]

include hf in
theorem deriv_toS (v : MVal) (r : Re) :
    toS f (deriv v r) = native_re_deriv (f v) (toS f r) := by
  induction r with
  | empty | epsilon => rfl
  | elem w => simp only [deriv, toS, native_re_deriv, ← hf v w]; split <;> rfl
  | concat a b iha ihb =>
    simp only [deriv, toS, native_re_deriv, union_toS f hf, concat_toS, iha, nullable_toS]
    split <;> simp [ihb, toS]
  | union a b iha ihb => simp only [deriv, toS, native_re_deriv, union_toS f hf, iha, ihb]

theorem ofList_toS : ∀ vs, toS f (ofList vs) = native_str_to_re (vs.map f)
  | [] => rfl
  | v :: vs => by
    simp only [ofList, concat_toS, toS, List.map_cons, native_str_to_re, impl_native_re_of_list]
    rw [ofList_toS]
    rfl

include hf in
theorem prefixLen_toS : ∀ vs r n,
    impl_native_re_prefix_match_len_go (toS f r) (vs.map f) n = prefixLen r vs n
  | [], r, n => by simp [impl_native_re_prefix_match_len_go, prefixLen, nullable_toS]
  | v :: vs, r, n => by
    simp only [List.map_cons, impl_native_re_prefix_match_len_go, prefixLen, nullable_toS]
    split
    · rfl
    · rw [← deriv_toS f hf]; exact prefixLen_toS vs _ _

include hf in
theorem find_toS : ∀ vs r i,
    impl_native_re_find_idx_aux (toS f r) (vs.map f) i = find r vs i
  | vs, r, i => by
    rw [impl_native_re_find_idx_aux.eq_def, find.eq_def]
    simp only [native_re_prefix_match_len?, prefixLen_toS f hf]
    cases h : prefixLen r vs 0
    · cases vs with
      | nil => rfl
      | cons v vs => exact find_toS vs r (i + 1)
    · rfl

include hf in
theorem indexOf_toS (vs pat : List MVal) (i : Int) :
    native_seq_indexof (vs.map f) (pat.map f) i = indexOf vs pat i := by
  simp only [native_seq_indexof, native_str_indexof_re, indexOf, ← ofList_toS f pat,
    List.length_map, native_re_find_idx_from, ← List.map_drop, find_toS f hf]
  rfl

include hf in
theorem replace_toS (vs pat repl : List MVal) :
    native_seq_replace (vs.map f) (pat.map f) (repl.map f) = (replace vs pat repl).map f := by
  simp only [native_seq_replace, native_str_replace_re, replace, ← ofList_toS f pat,
    native_re_find_idx_from, List.drop_zero, find_toS f hf]
  cases h : find (ofList pat) vs 0 with
  | none => simp
  | some pair =>
    obtain ⟨i, n⟩ := pair
    simp [List.map_append, List.map_take, List.map_drop]

include hf in
theorem positivePrefix_toS (vs : List MVal) (r : Re) :
    native_re_positive_prefix_match_len? (toS f r) (vs.map f) = positivePrefix r vs := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [List.map_cons, native_re_positive_prefix_match_len?, positivePrefix,
      native_re_prefix_match_len?, ← deriv_toS f hf, prefixLen_toS f hf]
    cases prefixLen (deriv v r) vs 0 <;> rfl

include hf in
theorem replaceAllAux_toS (r : Re) (repl : List MVal) : ∀ fuel vs,
    impl_native_re_replace_all_nonempty_list_aux fuel (toS f r) (repl.map f) (vs.map f) =
      (replaceAllAux r repl fuel vs).map f
  | 0, vs => rfl
  | fuel + 1, vs => by
    simp only [impl_native_re_replace_all_nonempty_list_aux, replaceAllAux, positivePrefix_toS f hf]
    cases h : positivePrefix r vs with
    | none => cases vs <;> simp [replaceAllAux_toS r repl fuel]
    | some n =>
      cases n with
      | zero => cases vs <;> simp [replaceAllAux_toS r repl fuel]
      | succ n =>
        simp only [List.map_append, ← List.map_drop, replaceAllAux_toS r repl fuel]

include hf in
theorem replaceAll_toS (vs pat repl : List MVal) :
    native_seq_replace_all (vs.map f) (pat.map f) (repl.map f) = (replaceAll vs pat repl).map f := by
  simp only [native_seq_replace_all, native_str_replace_re_all, impl_native_re_replace_all_nonempty_list,
    replaceAll, ← ofList_toS f pat, List.length_map, replaceAllAux_toS f hf]

end Telos.Solver.SequencePattern
