import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReSearch
import TelosProofs.Core.Theory.Strings.ReComposite
import TelosProofs.Core.Theory.Strings.ReEvalBoundary

/-! The native search agrees with CPC on the first position and the shortest match there. -/

open Eo Smtm SmtEval

namespace Telos.ReSearch

open Node Template AciProof ArithRedProof QuantBinderProof WordChain ReComposite

private abbrev pair (a b : Term) : Term := eoApp2 ._at__at_pair a b
private abbrev minusOne : Term := .Numeral (-1)

def encodeMatch : Option (Nat × Nat) → Term
  | none => pair minusOne minusOne
  | some (start, stop) => pair (.Numeral start) (.Numeral stop)

private theorem addNat (a b : Nat) : __eo_add (.Numeral a) (.Numeral b) = .Numeral (Int.ofNat (a + b)) := rfl
private theorem addOne (a : Nat) : __eo_add (.Numeral a) (.Numeral 1) = .Numeral (Int.ofNat (a + 1)) := rfl

theorem prefixLengthSound {w : List Nat} {r : Regex} {count length : Nat}
    (h : prefixLength? w r count = some length) :
    __str_first_match_rec_smallest (ofWord w) (encode r) (.Numeral count) = .Numeral length := by
  induction w generalizing r count with
  | nil =>
    unfold prefixLength? at h
    split at h
    next hn =>
      cases h
      change __str_first_match_rec_smallest (.String []) (encode r) (.Numeral length) = _
      rw [__str_first_match_rec_smallest.eq_4 _ _ (encode_ne _) (by simp), nullableSound, hn, requires_true]
    next => cases h
  | cons c cs ih =>
    rw [show ofWord (c :: cs) = eoApp2 .str_concat (.String [c]) (ofWord cs) from rfl, eoApp2,
      __str_first_match_rec_smallest.eq_3 _ _ _ _ (encode_ne _) (by simp), nullableSound]
    cases hn : nullable r
    · rw [eo_ite_false]
      cases hd : derive? c r with
      | none => simp [prefixLength?, hn, hd] at h
      | some d =>
        have hd' : prefixLength? cs d (count + 1) = some length := by
          simpa [prefixLength?, hn, hd] using h
        rw [deriveSound c hd, addOne count]
        exact ih hd'
    · rw [eo_ite_true]
      have he : count = length := by simpa [prefixLength?, hn] using h
      rw [he]

private theorem matchedPair {w : List Nat} {r : Regex} {length : Nat} (start : Nat)
    (h : prefixLength? w r 0 = some length) :
    __eo_mk_apply (.Apply (.UOp ._at__at_pair) (.Numeral start))
      (__eo_add (.Numeral start) (__str_first_match_rec_smallest (ofWord w) (encode r) (.Numeral 0))) =
        encodeMatch (some (start, start + length)) := by
  have hl : __str_first_match_rec_smallest (ofWord w) (encode r) (.Numeral 0) = .Numeral length :=
    prefixLengthSound h
  rw [hl, addNat, mk_apply (by simp) (by simp)]
  rfl

private theorem firstMatchStep (w : List Nat) (r search : Regex) (start : Nat) :
    __str_first_match_rec (ofWord w) (encode r) (encode search) (.Numeral start) =
      __eo_ite (__str_eval_str_in_re_rec (ofWord w) (encode search))
        (__eo_mk_apply (.Apply (.UOp ._at__at_pair) (.Numeral start))
          (__eo_add (.Numeral start) (__str_first_match_rec_smallest (ofWord w) (encode r) (.Numeral 0))))
        (match w with
         | [] => encodeMatch none
         | _ :: cs => __str_first_match_rec (ofWord cs) (encode r) (encode search) (.Numeral (Int.ofNat (start + 1)))) := by
  cases w with
  | nil => exact __str_first_match_rec.eq_5 _ _ _ (encode_ne _) (encode_ne _) (by simp)
  | cons c cs =>
    change __str_first_match_rec (eoApp2 .str_concat (.String [c]) (ofWord cs)) _ _ _ = _
    rw [eoApp2, __str_first_match_rec.eq_4 _ _ _ _ _ (encode_ne _) (encode_ne _) (by simp), addOne start]
    rfl

theorem firstMatchSound {w : List Nat} {r search : Regex} {start : Nat} {hit : Option (Nat × Nat)}
    (h : firstMatch? w r search start = some hit) :
    __str_first_match_rec (ofWord w) (encode r) (encode search) (.Numeral start) = encodeMatch hit := by
  induction w generalizing start hit with
  | nil =>
    cases hs : accepts? [] search with
    | none => simp [firstMatch?, hs] at h
    | some b =>
      rw [firstMatchStep, acceptsSound hs]
      cases b
      · have he : (none : Option (Nat × Nat)) = hit := by simpa [firstMatch?, hs] using h
        rw [eo_ite_false, he]
      · cases hp : prefixLength? [] r 0 with
        | none => simp [firstMatch?, hs, hp] at h
        | some length =>
          have he : some (start, start + length) = hit := by simpa [firstMatch?, hs, hp] using h
          rw [eo_ite_true, ← he]
          exact matchedPair start hp
  | cons c cs ih =>
    cases hs : accepts? (c :: cs) search with
    | none => simp only [firstMatch?, hs] at h; cases h
    | some b =>
      rw [firstMatchStep, acceptsSound hs]
      cases b
      · rw [eo_ite_false]
        exact ih (by simpa [firstMatch?, hs] using h)
      · cases hp : prefixLength? (c :: cs) r 0 with
        | none => simp only [firstMatch?, hs, hp] at h; cases h
        | some length =>
          have he : some (start, start + length) = hit := by simpa [firstMatch?, hs, hp] using h
          rw [eo_ite_true, ← he]
          exact matchedPair start hp

private theorem prefixSearchSound {w : List Nat} {r : Regex} {hit : Option (Nat × Nat)}
    (h : firstMatch? w r (prefixPattern r) 0 = some hit) :
    __str_first_match_rec (ofWord w) (encode r)
      (eoApp2 .re_concat (encode r) (eoApp2 .re_concat (.UOp .re_all) (eoApp1 .str_to_re (.String []))))
      (.Numeral 0) = encodeMatch hit := firstMatchSound h

private theorem extractSuffix (w : List Nat) (i : Int) (hi : 0 ≤ i) (hw : i < (w.length : Int)) :
    __eo_extract (.String w) (.Numeral i) (__eo_len (.String w)) = .String (w.drop i.toNat) := by
  have hpos : 0 < (w.length : Int) + -i + 1 := by omega
  have hmin : min ((w.length : Int) + -i + 1) ((w.length : Int) - i) = (w.length : Int) - i := by omega
  have hnat : ((w.length : Int) - i).toNat = w.length - i.toNat := by omega
  simp [__eo_extract, __eo_len, native_str_substr, native_str_len, native_zplus, native_zneg,
    Int.not_lt.mpr hi, Int.not_le.mpr hpos, Int.not_le.mpr hw, hmin, hnat, List.length_drop]

private def indexValue (i : Int) : Option (Nat × Nat) → Int
  | none => -1
  | some (start, _) => i + Int.ofNat start

private theorem indexValueSound (i : Int) (hit : Option (Nat × Nat)) :
    __eo_ite (__eo_eq (__pair_first (encodeMatch hit)) minusOne) minusOne
      (__eo_add (.Numeral i) (__pair_first (encodeMatch hit))) = .Numeral (indexValue i hit) := by
  cases hit with
  | none => rfl
  | some p =>
    obtain ⟨a, b⟩ := p
    rw [show __pair_first (encodeMatch (some (a, b))) = .Numeral (Int.ofNat a) from rfl,
      eo_eq (by simp) (by simp), decide_eq_false (show (.Numeral (-1) : Term) ≠ .Numeral (Int.ofNat a) by
        intro h
        have he := Term.Numeral.inj h
        cases he), eo_ite_false]
    rfl

private theorem indexEval (w : List Nat) (r : Node) (i : Int) {regex : Regex} {m : Node}
    (hi : 0 ≤ i) (hw : i < (w.length : Int)) (hr : decode? r = some regex)
    (h : indexRhs? ⟨w, regex, i⟩ = some m) :
    let n := mkNode .STRING_INDEXOF_RE #[.const (.string w), r, .const (.integer i)]
    __eo_prog_str_indexof_re_eval (eqFormula n m) = eqFormula n m := by
  intro n
  unfold indexRhs? at h
  split at h
  next hl =>
    let suffix := w.drop i.toNat
    have hsz : (suffix.length : Int) < 4294967296 := by
      simp only [suffix, List.length_drop]
      change (w.length : Int) < 4294967296 at hl
      omega
    cases hh : firstMatch? suffix regex (prefixPattern regex) 0 with
    | none => simp [suffix, hh] at h
    | some hit =>
      have he : Node.const (.integer (indexValue i hit)) = m := by
        change (firstMatch? suffix regex (prefixPattern regex) 0).bind (fun p =>
          some (Node.const (.integer (indexValue i p)))) = some m at h
        rw [hh] at h
        exact Option.some.inj h
      subst m
      have hn : n.toEo = .Apply (.Apply (.Apply (.UOp .str_indexof_re) (.String w)) (encode regex)) (.Numeral i) := by
        rw [show n.toEo = _ from toEo_k3 (op := .str_indexof_re) rfl _ _ _, toEo, Const.toEo,
          decodeEo hr, show (Node.const (.integer i)).toEo = _ from toEo_intC i]
      have hf := prefixSearchSound hh
      simp only [eoApp2, eoApp1] at hf
      simp only [eqFormula, hn, show (Node.const (.integer (indexValue i hit))).toEo = _ from
        toEo_intC (indexValue i hit), eoApp2]
      rw [__eo_prog_str_indexof_re_eval.eq_1, ReEvalBoundary.oobEq w i,
        decide_eq_false (show ¬ (i < 0 ∨ (w.length : Int) < i) by omega), eo_ite_false, extractSuffix w i hi hw,
        show __eo_is_str (.String suffix) = .Boolean true from rfl, requires_true, flatten suffix hsz, hf,
        indexValueSound, requires_self (by simp)]
  next => cases h

private theorem eval {n m : Node} (h : IndexOk n m) :
    __eo_prog_str_indexof_re_eval (eqFormula n m) = eqFormula n m := by
  obtain ⟨input, hi, h, _ht⟩ := h
  unfold indexInput? at hi
  split at hi
  · rename_i w r i
    split at hi
    next hs =>
      cases hr : decode? r with
      | none => simp [hr] at hi
      | some regex =>
        have he : (⟨w, regex, i⟩ : IndexInput) = input := by simpa [hr] using hi
        subst input
        obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hs
        exact indexEval w r i (of_decide_eq_true h0) (of_decide_eq_true h1) hr h
    next => cases hi
  · cases hi

theorem indexProvesEq [LogosFacts] {n m : Node} (h : IndexOk n m) :
    ProvesEq (ReEvalBoundary.cmds .indexOf n m) n m := by
  have ht : (eqNode n m).checkedBool = true := h.choose_spec.2.2
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval h) hb
  rw [eoHasSmtTranslation, hb]; simp

private theorem extractFront (w : List Nat) (i : Nat) :
    __eo_extract (.String w) (.Numeral 0) (__eo_add (.Numeral i) minusOne) = .String (w.take i) := by
  change Term.String (native_str_substr w 0 ((↑i : Int) + -1 + -0 + 1)) = _
  rw [show (↑i : Int) + -1 + -0 + 1 = ↑i by omega]
  by_cases hz : i = 0 ∨ w = []
  · rcases hz with rfl | rfl <;> simp [native_str_substr, native_str_len]
  · by_cases hi : i ≤ w.length
    · have hmin : min (i : Int) (w.length : Int) = i := min_eq_left (by omega)
      simp [native_str_substr, native_str_len, hz, hmin]
    · have hmin : min (i : Int) (w.length : Int) = w.length := min_eq_right (by omega)
      simp [native_str_substr, native_str_len, hz, hmin, List.take_of_length_le (show w.length ≤ i by omega)]

private theorem extractBack (w : List Nat) (i : Nat) :
    __eo_extract (.String w) (.Numeral i) (__eo_len (.String w)) = .String (w.drop i) := by
  by_cases hi : i < w.length
  · simpa using extractSuffix w (i : Int) (by omega) (by omega)
  · have hl : w.length ≤ i := by omega
    have hl' : (w.length : Int) ≤ i := by omega
    simp [__eo_extract, __eo_len, native_str_substr, native_str_len, hl', List.drop_eq_nil_of_le hl]

private theorem wordEo (w : List Nat) : (Node.const (.string w)).toEo = .String w := by
  rw [toEo, Const.toEo]

private theorem takeTy (w : List Nat) (i : Nat) (h : termTy (.String w) = .Seq .Char) :
    (Node.const (.string (w.take i))).smtType = .Seq .Char := by
  have hw : native_string_valid w = true := by
    rw [termTy_string, native_ite] at h
    split at h <;> simp_all
  have hv : native_string_valid (w.take i) = true := List.all_eq_true.mpr fun c hc =>
    List.all_eq_true.mp hw c ((List.take_sublist i w).subset hc)
  change termTy ((Node.const (.string (w.take i))).toEo) = _
  rw [wordEo, termTy_string, hv]
  rfl

private theorem replaceResultSound (w : List Nat) (r : Term) (t : Node) (hit : Option (Nat × Nat))
    (hr : r ≠ .Stuck) (ht : t.toEo ≠ .Stuck) (hw : termTy (.String w) = .Seq .Char) :
    __str_eval_replace_re (.String w) r t.toEo (encodeMatch hit) = (replaceResult w t hit).toEo := by
  cases hit with
  | none =>
    change __str_eval_replace_re (.String w) r t.toEo ((Term.Apply (.UOp ._at__at_pair) minusOne).Apply minusOne) =
      (Node.const (.string w)).toEo
    rw [__str_eval_replace_re.eq_4 _ _ _ (by simp) hr ht, wordEo]
  | some p =>
    obtain ⟨start, stop⟩ := p
    change __str_eval_replace_re (.String w) r t.toEo
      ((Term.Apply (.UOp ._at__at_pair) (.Numeral start)).Apply (.Numeral stop)) = _
    rw [__str_eval_replace_re.eq_5 _ _ _ _ _ (by simp) (by simp) hr ht]
    rw [extractFront, extractBack]
    have hConcat (a b : Term) (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) :
        __eo_mk_apply (__eo_mk_apply (.UOp .str_concat) a) b = eoApp2 .str_concat a b := by
      rw [mk_apply (by simp) ha, mk_apply (by simp) hb]
      rfl
    rw [hConcat (.String (w.drop stop)) (.String []) (by simp) (by simp),
      mk_apply (a := .Apply (.UOp .str_concat) t.toEo) (by simp) (by simp [eoApp2]),
      hConcat (.String (w.take start)) _ (by simp) (by simp)]
    let l : Node := .const (.string (w.take start))
    let u : Node := .const (.string (w.drop stop))
    change _ = (Node.app (.kind .STRING_CONCAT) #[l, t, u]).toEo
    rw [LenConcat.toEo_concat (a := l) (b := t) (cs := [u]) (takeTy w start hw)]
    simp [LenConcat.tail, typedNilOfType, l, u, wordEo, eoRightAssocNil, eoApp2]

private theorem replaceTypes {w : List Nat} {r t : Term}
    (h : termTy (.Apply (.Apply (.Apply (.UOp .str_replace_re) (.String w)) r) t) ≠ .None) :
    termTy (.String w) = .Seq .Char ∧ t ≠ .Stuck := by
  rw [termTy_str_replace_re] at h
  constructor
  · by_contra he
    exact h (by simp [native_ite, native_Teq, he])
  · intro ht
    rw [ht, termTy_stuck] at h
    exact h (by simp [native_ite, native_Teq])

private theorem replaceEval (w : List Nat) (r t : Node) {regex : Regex} {m : Node}
    (hr : decode? r = some regex) (h : replaceRhs? ⟨w, regex, t⟩ = some m) :
    let n := mkNode .STRING_REPLACE_RE #[.const (.string w), r, t]
    n.smtType ≠ .None → m.smtType ≠ .None →
    __eo_prog_str_replace_re_eval (eqFormula n m) = eqFormula n m := by
  intro n hn hm
  have he : n.toEo = .Apply (.Apply (.Apply (.UOp .str_replace_re) (.String w)) (encode regex)) t.toEo := by
    rw [show n.toEo = _ from toEo_k3 (op := .str_replace_re) rfl _ _ _, wordEo, decodeEo hr]
  change termTy n.toEo ≠ .None at hn
  rw [he] at hn
  obtain ⟨hw, ht⟩ := replaceTypes hn
  have hm' : m.toEo ≠ .Stuck := by
    intro hs
    apply hm
    change termTy m.toEo = .None
    rw [hs, termTy_stuck]
  unfold replaceRhs? at h
  split at h
  next hl =>
    change (w.length : Int) < 4294967296 at hl
    change (firstMatch? w regex (prefixPattern regex) 0).bind (fun p => some (replaceResult w t p)) = some m at h
    cases hh : firstMatch? w regex (prefixPattern regex) 0 with
    | none => simp [hh] at h
    | some hit =>
      rw [hh] at h
      have heM : replaceResult w t hit = m := Option.some.inj h
      have hf := prefixSearchSound hh
      simp only [eoApp2, eoApp1] at hf
      simp only [eqFormula, he, eoApp2]
      rw [__eo_prog_str_replace_re_eval.eq_1, flatten w hl, show __eo_is_str (.String w) = .Boolean true from rfl,
        requires_true, hf, replaceResultSound w _ t hit (encode_ne _) ht hw, heM, requires_self hm']
  next => cases h

private theorem evalReplace {n m : Node} (h : ReplaceOk n m) (hn : n.smtType ≠ .None) (hm : m.smtType ≠ .None) :
    __eo_prog_str_replace_re_eval (eqFormula n m) = eqFormula n m := by
  obtain ⟨input, hi, h, _ht⟩ := h
  unfold replaceInput? at hi
  split at hi
  · rename_i w r t
    split at hi
    next => cases hi
    next =>
      cases hr : decode? r with
      | none => simp [hr] at hi
      | some regex =>
        have he : (⟨w, regex, t⟩ : ReplaceInput) = input := by simpa [hr] using hi
        subst input
        exact replaceEval w r t hr h hn hm
  · cases hi

theorem replaceProvesEq [LogosFacts] {n m : Node} (h : ReplaceOk n m) :
    ProvesEq (ReEvalBoundary.cmds .replace n m) n m := by
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound h.choose_spec.2.2
  have ht := hb
  rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (evalReplace h ht.1 (ht.2 ▸ ht.1)) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReSearch
