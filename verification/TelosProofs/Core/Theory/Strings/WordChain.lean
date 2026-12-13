import TelosProofs.Core.Theory.Strings.ReLoop

/-! Logos lists of the characters of a string literal. -/

open Eo SmtEval

namespace Telos.WordChain

open AciProof QuantBinderProof

abbrev empty : Term := .String []

def ofWord (w : List Nat) : Term := chain .str_concat empty (w.map fun c => .String [c])

theorem listOp : ListOp .str_concat empty :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

theorem word_ne (w : List Nat) : ofWord w ≠ .Stuck := chain_ne listOp _

private abbrev nilInts : Term := .Apply (.UOp ._at__at_TypedList_nil) (.UOp .Int)
private abbrev zero : Term := .Numeral 0

private def idx (i : Nat) : Term := .Numeral i

private def indices (i n : Nat) : Term := chain ._at__at_TypedList_cons nilInts ((List.range' i n).map idx)

private theorem indices_ne (i n : Nat) : indices i n ≠ .Stuck := chain_ne ReLoop.intsList _

private theorem iota (i n : Nat) :
    __iota_rec (chain ._at__at_TypedList_cons nilInts (List.replicate n zero)) (idx i) = indices i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, chain_cons, __iota_rec.eq_3 _ _ (by simp [idx])]
    rw [show __eo_add (idx i) (.Numeral 1) = idx (i + 1) from rfl, ih (i + 1),
      mk_apply (by simp) (indices_ne _ _)]
    simp only [indices, List.range'_succ, List.map_cons, chain_cons]

private theorem extractChar (w : List Nat) (i : Nat) (h : i < w.length) :
    __eo_extract (.String w) (idx i) (idx i) = .String [w[i]] := by
  change Term.String (native_str_substr w i ((i : Int) + -(i : Int) + 1)) = _
  have ht : (i : Int) < (w.length : Int) := by omega
  have hMin : min (1 : Int) ((w.length : Int) - i) = 1 := by omega
  simp [native_str_substr, native_str_len, ht.not_ge, hMin]
  rw [List.drop_eq_getElem_cons h]
  rfl

private theorem flattenIndices (w : List Nat) (i n : Nat) (h : i + n = w.length) :
    __str_flatten_word_rec (indices i n) (.String w) = ofWord (w.drop i) := by
  induction n generalizing i with
  | zero =>
    have hi : w.length ≤ i := by omega
    rw [List.drop_eq_nil_of_le hi]
    rfl
  | succ n ih =>
    have hi : i < w.length := by omega
    simp only [indices, List.range'_succ, List.map_cons, chain_cons]
    rw [__str_flatten_word_rec.eq_3 _ _ _ (by simp), extractChar _ _ hi]
    change __eo_mk_apply (__eo_mk_apply (.UOp .str_concat) (.String [w[i]]))
      (__str_flatten_word_rec (indices (i + 1) n) (.String w)) = _
    rw [ih (i + 1) (by omega), show __eo_mk_apply (.UOp .str_concat) (.String [w[i]]) =
      .Apply (.UOp .str_concat) (.String [w[i]]) from rfl,
      mk_apply (by simp) (word_ne _),
      List.drop_eq_getElem_cons hi]
    rfl

theorem appendChains (xs ys : List Term) :
    __eo_list_concat (.UOp .str_concat) (chain .str_concat empty xs) (chain .str_concat empty ys) =
      chain .str_concat empty (xs ++ ys) := by
  rw [__eo_list_concat, get_nil listOp, get_nil listOp, eo_eq_self (by simp), requires_self (by simp),
    concat_rec listOp]

theorem flattenCons (w : List Nat) (h : (w.length : Int) < 4294967296) (t : Term) (xs : List Term)
    (ht : __str_flatten t = chain .str_concat empty xs) :
    __str_flatten (eoApp2 .str_concat (.String w) t) =
      chain .str_concat empty ((w.map fun c => Term.String [c]) ++ xs) := by
  have hNeg : __eo_is_neg (__eo_len (.String w)) = .Boolean false := by
    change Term.Boolean (decide ((w.length : Int) < 0)) = _
    rw [decide_eq_false (by omega)]
  rw [eoApp2, __str_flatten.eq_3 _ _ (by simp), show __eo_is_str (.String w) = .Boolean true from rfl,
    eo_ite_true, hNeg, requires_self (by simp), ht]
  change __eo_list_concat (.UOp .str_concat)
    (__str_flatten_word_rec (__iota_rec (__eo_list_repeat (.UOp ._at__at_TypedList_cons) zero
      (.Numeral w.length)) zero) (.String w)) _ = _
  rw [ReLoop.listRepeat (x := zero) (e := nilInts) (by simp) rfl ReLoop.intsList (by omega) h, Int.toNat_natCast]
  change __eo_list_concat (.UOp .str_concat)
    (__str_flatten_word_rec (__iota_rec (chain ._at__at_TypedList_cons nilInts
      (List.replicate w.length zero)) (idx 0)) (.String w)) _ = _
  rw [iota, flattenIndices w 0 w.length (Nat.zero_add _), List.drop_zero]
  exact appendChains _ _

theorem flatten (w : List Nat) (h : (w.length : Int) < 4294967296) :
    __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String w)) = ofWord w := by
  cases w with
  | nil => rfl
  | cons c cs =>
    change __str_flatten (eoApp2 .str_concat (.String (c :: cs)) empty) = _
    simpa only [List.append_nil, ofWord] using flattenCons (c :: cs) h empty [] rfl

theorem rev (w : List Nat) : __eo_list_rev (.UOp .str_concat) (ofWord w) = ofWord w.reverse := by
  have go (xs acc : List Nat) : __eo_list_rev_rec (ofWord xs) (ofWord acc) = ofWord (xs.reverse ++ acc) := by
    induction xs generalizing acc with
    | nil =>
      have hne := word_ne acc
      unfold __eo_list_rev_rec
      split <;> simp_all [ofWord, chain, eoRightAssocNil]
    | cons a xs ih =>
      have hne := word_ne acc
      have hs : __eo_list_rev_rec (ofWord (a :: xs)) (ofWord acc) =
          __eo_list_rev_rec (ofWord xs) (ofWord (a :: acc)) := by
        change __eo_list_rev_rec (.Apply (.Apply (.UOp .str_concat) (.String [a])) (ofWord xs))
          (ofWord acc) = _
        rw [__eo_list_rev_rec.eq_3 _ _ _ _ hne]
        rfl
      rw [hs, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [__eo_list_rev, show __eo_is_list (.UOp .str_concat) (ofWord w) = .Boolean true from is_list listOp _,
    show __eo_get_nil_rec (.UOp .str_concat) (ofWord w) = ofWord [] from get_nil listOp _,
    requires_self (by simp), go, List.append_nil]

end Telos.WordChain
