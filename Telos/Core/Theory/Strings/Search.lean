import Telos.Core.Native.Primitives
import Telos.Core.Theory.Strings.Regex

/-!
# Searching a string in models

The model checker defines the search of a string as Logos does, as the search
of the regular expression `TRe.ofList` of it. This module does it by comparing
characters instead (`LogosNative.indexofSum`), with the proof that the result is
the same.
-/

namespace Telos.Solver.TRe

open Telos.LogosNative

/-- `findIdx` of `ofList u`: the position of the first `u` in the rest `w` of a
string at `i`, or `-1`. -/
def findStr (u w : List Nat) (i : Nat) : Int :=
  let t := u.map reClamp
  let s := w.map reClamp
  indexofSum t t.sum s (s.drop t.length) (s.take t.length).sum i (w.length + 1 - u.length)

/-- `indexOf` of `ofList u`. -/
def indexOfStr (w u : List Nat) (i : Int) : Int :=
  if i < 0 then -1
  else if i.toNat ≤ w.length then findStr u (w.drop i.toNat) i.toNat
  else -1

/-- `replace` of `ofList u`. -/
def replaceStr (w u z : List Nat) : List Nat :=
  let i := findStr u w 0
  if i < 0 then w else w.take i.toNat ++ z ++ w.drop (i.toNat + u.length)

theorem prefixLen_empty : ∀ (w : List Nat) (n : Nat), prefixLen .empty w n = none
  | [], _ => rfl
  | _ :: w, n => by simp [prefixLen, nullable, deriv, prefixLen_empty w]

theorem ofList_cons (c d : Nat) (u : List Nat) :
    ofList (c :: d :: u) = .concat (.char c) (ofList (d :: u)) := by
  cases u with
  | nil => rfl
  | cons e u =>
    have h : ofList (d :: e :: u) = .concat (.char d) (ofList (e :: u)) := ofList_cons d e u
    rw [show ofList (c :: d :: e :: u) = mkConcat (.char c) (ofList (d :: e :: u)) from rfl, h]
    rfl

theorem nullable_ofList (c : Nat) (u : List Nat) : nullable (ofList (c :: u)) = false := by
  cases u with
  | nil => rfl
  | cons d u => rw [ofList_cons]; rfl

theorem deriv_ofList (a c : Nat) (u : List Nat) :
    deriv a (ofList (c :: u)) = if a = reClamp c then ofList u else .empty := by
  cases u with
  | nil => simp [ofList, mkConcat, deriv]
  | cons d u =>
    rw [ofList_cons]
    by_cases h : a = reClamp c
    · cases hu : ofList (d :: u) <;> simp [deriv, nullable, mkConcat, mkUnion, h]
    · simp [deriv, nullable, mkConcat, mkUnion, h]

theorem prefixLen_ofList : ∀ (u w : List Nat) (n : Nat), prefixLen (ofList u) w n =
    if native_string_prefix_eq (u.map reClamp) (w.map reClamp) then some (n + u.length) else none
  | [], w, n => by cases w <;> simp [ofList, prefixLen, nullable, native_string_prefix_eq]
  | c :: u, [], n => by simp [prefixLen, nullable_ofList, native_string_prefix_eq]
  | c :: u, d :: w, n => by
    simp only [prefixLen, nullable_ofList, deriv_ofList, List.map_cons, native_string_prefix_eq]
    by_cases h : reClamp d = reClamp c
    · simp [h, prefixLen_ofList u w, Nat.add_assoc, Nat.add_comm 1]
    · simp [h, Ne.symm h, prefixLen_empty]

theorem length_of_prefix : (t u : List Nat) → native_string_prefix_eq t u = true →
    t.length ≤ u.length
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [native_string_prefix_eq] at h
  | c :: t, d :: u, h => by
    simp only [native_string_prefix_eq, Bool.and_eq_true] at h
    simpa using length_of_prefix t u h.2

theorem findStr_eq (u : List Nat) (w : List Nat) (i : Nat) : findIdx (ofList u) w i =
    if findStr u w i < 0 then none else some ((findStr u w i).toNat, u.length) := by
  unfold findStr
  simp only [indexofSum_eq]
  induction w generalizing i with
  | nil =>
    cases u with
    | nil => simp [findIdx, prefixLen_ofList, native_string_prefix_eq, indexofFrom]
    | cons c u => simp [findIdx, prefixLen_ofList, native_string_prefix_eq, indexofFrom]
  | cons c w ih =>
    simp only [findIdx, prefixLen_ofList, ih]
    by_cases hp : native_string_prefix_eq (u.map reClamp) ((c :: w).map reClamp) = true
    · have hl := length_of_prefix _ _ hp
      simp only [List.length_map, List.length_cons] at hl
      rw [show (c :: w).length + 1 - u.length = (w.length + 1 - u.length) + 1 by
        simp only [List.length_cons]; omega]
      simp only [indexofFrom, hp, ite_true, Nat.zero_add]
      rw [ite_eq_right (by simp)]
      rfl
    · by_cases hl : u.length ≤ w.length + 1
      · rw [show (c :: w).length + 1 - u.length = (w.length + 1 - u.length) + 1 by
          simp only [List.length_cons]; omega]
        rw [indexofFrom]
        simp only [hp]
        rfl
      · rw [show (c :: w).length + 1 - u.length = 0 by simp only [List.length_cons]; omega,
          show w.length + 1 - u.length = 0 by omega]
        simp only [hp, indexofFrom]
        rfl

theorem indexOfStr_eq (w u : List Nat) (i : Int) : indexOfStr w u i = indexOf w (ofList u) i := by
  unfold indexOfStr indexOf
  rw [findStr_eq]
  have hneg : ∀ (t s : List Nat) (i n : Nat), indexofFrom t s i n < 0 → indexofFrom t s i n = -1 := by
    intro t s i n
    induction n generalizing s i with
    | zero => simp [indexofFrom]
    | succ n ih =>
      rw [indexofFrom]
      split
      · intro h; simp at h; omega
      · exact ih _ _
  have h := fun s : List Nat => hneg (u.map reClamp) (s.map reClamp) i.toNat (s.length + 1 - u.length)
  have h := h (w.drop i.toNat)
  rw [← indexofSum_eq] at h
  change findStr u (w.drop i.toNat) i.toNat < 0 → findStr u (w.drop i.toNat) i.toNat = -1 at h
  split
  · rfl
  · split
    · by_cases hn : findStr u (w.drop i.toNat) i.toNat < 0
      · simp [h hn]
      · simp only [hn, ite_false]; simp; omega
    · rfl

theorem replaceStr_eq (w u z : List Nat) : replaceStr w u z = replace w (ofList u) z := by
  unfold replaceStr replace
  rw [findStr_eq]
  by_cases h : findStr u w 0 < 0 <;> simp [h]

end Telos.Solver.TRe
