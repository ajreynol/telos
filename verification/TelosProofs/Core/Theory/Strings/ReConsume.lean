import Telos.Core.Theory.Strings.ReConsume
import TelosProofs.Core.Theory.Strings.Multiset
import TelosProofs.Core.Theory.Strings.ReComposite

/-! Character-by-character consumption and the reconstruction of the remainder. -/

open Eo Smtm SmtEval

namespace Telos.ReConsume

open Node Template AciProof ArithRedProof QuantBinderProof WordChain ReComposite StrMultiset

private abbrev eps : Term := .Apply (.UOp .str_to_re) empty
private abbrev strChain := AciProof.chain .str_concat empty
private abbrev reChain := AciProof.chain .re_concat eps
private abbrev strList (s : List Atom) : Term := strChain (s.map Atom.term)

private def tokenEo : Token → Term
  | .char c => eoApp1 .str_to_re (.String [c])
  | .anyChar => .UOp .re_allchar
  | .range lo hi => eoApp2 .re_range (.String [lo]) (.String [hi])

private abbrev reList (r : List Token) : Term := reChain (r.map tokenEo)
private abbrev membership := eoApp2 .str_in_re

private theorem regexOp : ListOp .re_concat eps :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

private theorem reAppend (xs ys : List Term) :
    __eo_list_concat (.UOp .re_concat) (reChain xs) (reChain ys) = reChain (xs ++ ys) := by
  rw [__eo_list_concat, get_nil regexOp, get_nil regexOp, eo_eq_self regexOp.ne, requires_true, concat_rec regexOp]

private theorem revString (ss : List Term) : __eo_list_rev (.UOp .str_concat) (strChain ss) = strChain ss.reverse := by
  have go (xs acc : List Term) : __eo_list_rev_rec (strChain xs) (strChain acc) = strChain (xs.reverse ++ acc) := by
    induction xs generalizing acc with
    | nil =>
      exact __eo_list_rev_rec.eq_4 _ _ WordChain.listOp.ne WordChain.listOp.notApp (chain_ne WordChain.listOp _)
    | cons t ts ih =>
      change __eo_list_rev_rec (.Apply (.Apply (.UOp .str_concat) t) (strChain ts)) (strChain acc) = _
      rw [__eo_list_rev_rec.eq_3 _ _ _ _ (chain_ne WordChain.listOp _)]
      change __eo_list_rev_rec (strChain ts) (strChain (t :: acc)) = _
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [__eo_list_rev, is_list WordChain.listOp, requires_true, get_nil WordChain.listOp]
  exact (go ss []).trans (congrArg strChain (List.append_nil _))

private theorem revAtoms (ss : List Atom) : __eo_list_rev (.UOp .str_concat) (strList ss) = strList ss.reverse := by
  change __eo_list_rev (.UOp .str_concat) (strChain (ss.map Atom.term)) = strChain (ss.reverse.map Atom.term)
  rw [revString, List.map_reverse]

private theorem revFixedWith (xs : List Token) (tail acc : List Term) :
    __re_rev_map_rev (reChain (xs.map tokenEo ++ tail)) (reChain acc) =
      __re_rev_map_rev (reChain tail) (reChain (xs.reverse.map tokenEo ++ acc)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hx : __re_rev_comp (tokenEo x) = tokenEo x := by cases x <;> rfl
    have hn : tokenEo x ≠ .Stuck := by cases x <;> simp [tokenEo, eoApp1, eoApp2]
    change __re_rev_map_rev (.Apply (.Apply (.UOp .re_concat) (tokenEo x))
      (reChain (xs.map tokenEo ++ tail))) (reChain acc) = _
    rw [__re_rev_map_rev.eq_3 _ _ _ (chain_ne regexOp _), hx, mk_apply (by simp) hn,
      mk_apply (by simp) (chain_ne regexOp _)]
    change __re_rev_map_rev (reChain (xs.map tokenEo ++ tail)) (reChain (tokenEo x :: acc)) = _
    rw [ih, List.reverse_cons, List.map_append, List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]

private theorem revRegex (rs : List Token) : __re_rev_map_rev (reList rs) eps = reList rs.reverse := by
  have h := revFixedWith rs [] []
  simp only [List.append_nil] at h
  exact h.trans (__re_rev_map_rev.eq_2 _ (chain_ne regexOp _))

private theorem splitWord (w : List Nat) (ts : List Term) :
    __re_split_str_to_re (ofWord w) (reChain ts) = reChain ((w.map Token.char).map tokenEo ++ ts) := by
  induction w with
  | nil => exact __re_split_str_to_re.eq_4 empty _ (by simp) (by simp) (chain_ne regexOp _)
  | cons c w ih =>
    change __re_split_str_to_re (.Apply (.Apply (.UOp .str_concat) (.String [c])) (ofWord w)) (reChain ts) = _
    rw [__re_split_str_to_re.eq_3 _ _ _ (chain_ne regexOp _), ih, mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private def FlatTerms (r : Term) (ps : List Term) : Prop :=
  __re_flatten (.Boolean true) r = reChain ps ∧
    ∀ t ts, __re_flatten (.Boolean true) t = reChain ts →
      __re_flatten (.Boolean true) (eoApp2 .re_concat r t) = reChain (ps ++ ts)

private abbrev Flat (r : Term) (ps : List Token) := FlatTerms r (ps.map tokenEo)

private theorem wordFlat (w : List Nat) (h : (w.length : Int) < 4294967296) :
    Flat (eoApp1 .str_to_re (.String w)) (w.map Token.char) := by
  have hf := flatten w h
  constructor
  · cases w with
    | nil => exact __re_flatten.eq_2
    | cons c cs =>
      rw [eoApp1, __re_flatten.eq_6 _ (by simp), hf]
      exact (splitWord (c :: cs) []).trans (congrArg reChain (List.append_nil _))
  · intro t ts ht
    rw [eoApp2, eoApp1, __re_flatten.eq_3, hf, ht, splitWord]

private theorem allcharFlat : Flat (.UOp .re_allchar) [.anyChar] := by
  refine ⟨?_, ?_⟩
  · rw [__re_flatten.eq_7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      __re_flatten.eq_13 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    rfl
  · intro t ts ht
    rw [eoApp2, __re_flatten.eq_5 _ _ (by simp) (by simp), ht,
      __re_flatten.eq_13 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
      show __eo_mk_apply (.UOp .re_concat) (.UOp .re_allchar) =
        .Apply (.UOp .re_concat) (.UOp .re_allchar) from rfl,
      mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private theorem rangeFlat (lo hi : Nat) : Flat (tokenEo (.range lo hi)) [.range lo hi] := by
  have hf : __re_flatten (.Boolean false) (tokenEo (.range lo hi)) = tokenEo (.range lo hi) := by
    apply __re_flatten.eq_13 <;> simp [tokenEo, eoApp2]
  refine ⟨?_, ?_⟩
  · rw [__re_flatten.eq_7 _ (by simp [tokenEo, eoApp2]) (by simp [tokenEo, eoApp2]) (by simp [tokenEo, eoApp2])
      (by simp [tokenEo, eoApp2]) (by simp [tokenEo, eoApp2]) (by simp [tokenEo, eoApp2]), hf]
    rfl
  · intro t ts ht
    rw [eoApp2, __re_flatten.eq_5 _ _ (by simp [tokenEo, eoApp2]) (by simp [tokenEo, eoApp2]), ht, hf,
      show __eo_mk_apply (.UOp .re_concat) (tokenEo (.range lo hi)) =
        .Apply (.UOp .re_concat) (tokenEo (.range lo hi)) from rfl,
      mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private theorem concatTermsFlat {a b : Term} {xs ys : List Term} (ha : FlatTerms a xs) (hb : FlatTerms b ys) :
    FlatTerms (eoApp2 .re_concat a b) (xs ++ ys) := by
  have hf := ha.2 b ys hb.1
  refine ⟨hf, ?_⟩
  intro t ts ht
  rw [eoApp2, eoApp2, __re_flatten.eq_4, show __re_flatten (.Boolean true) (.Apply (.Apply (.UOp .re_concat) a) b) = _ from hf,
    ht, reAppend]

private theorem concatFlat {a b : Term} {xs ys : List Token} (ha : Flat a xs) (hb : Flat b ys) :
    Flat (eoApp2 .re_concat a b) (xs ++ ys) := by
  unfold Flat
  rw [List.map_append]
  exact concatTermsFlat ha hb

private theorem tokensSound {r : Regex} {tail out : List Token} (h : tokensInto? r tail = some out) :
    ∃ ts, out = ts ++ tail ∧ Flat (encode r) ts := by
  induction r generalizing tail out with
  | word w =>
    unfold tokensInto? at h
    split at h
    next hw => cases h; exact ⟨_, rfl, wordFlat w hw⟩
    next => cases h
  | allchar => cases h; exact ⟨_, rfl, allcharFlat⟩
  | range lo hi => cases h; exact ⟨_, rfl, rangeFlat lo hi⟩
  | binary k a b ihA ihB =>
    cases k with
    | concat =>
      change (tokensInto? b tail).bind (tokensInto? a) = some out at h
      cases hb : tokensInto? b tail with
      | none => simp [hb] at h
      | some rest =>
        have ha : tokensInto? a rest = some out := by simpa [hb] using h
        obtain ⟨xs, hx, hA⟩ := ihA ha
        obtain ⟨ys, hy, hB⟩ := ihB hb
        exact ⟨xs ++ ys, by rw [hx, hy, List.append_assoc], concatFlat hA hB⟩
    | union | inter => cases h
  | empty | all | star | complement => cases h

private theorem flatReList (ps : List Token) : __re_flatten (.Boolean true) (reList ps) = reList ps := by
  induction ps with
  | nil => exact __re_flatten.eq_2
  | cons p ps ih =>
    change __re_flatten (.Boolean true) (eoApp2 .re_concat (tokenEo p) (reList ps)) = _
    cases p with
    | char c => exact (wordFlat [c] (by change (1 : Int) < 4294967296; decide)).2 _ _ ih
    | anyChar => exact allcharFlat.2 _ _ ih
    | range lo hi => exact (rangeFlat lo hi).2 _ _ ih

private abbrev starTerm (r : Term) : Term := .Apply (.UOp .re_mult) r
private abbrev reNone : Term := .UOp .re_none

private def alternativesTerm : Alternatives → Term
  | .last p => eoApp2 .re_union (reList p) reNone
  | .next p q => eoApp2 .re_union (reList p) (alternativesTerm q)

private theorem alternativesNe (r : Alternatives) : alternativesTerm r ≠ .Stuck := by
  cases r <;> simp [alternativesTerm, eoApp2]

private theorem alternativesNotEmpty (r : Alternatives) : alternativesTerm r ≠ reNone := by
  cases r <;> simp [alternativesTerm, eoApp2]

private theorem mkBinary (op : UserOp) {a b : Term} (ha : a ≠ .Stuck) (hb : b ≠ .Stuck) :
    __eo_mk_apply (__eo_mk_apply (.UOp op) a) b = eoApp2 op a b := by
  rw [mk_apply (by simp) ha, mk_apply (by simp) hb]
  rfl

private theorem flattenUnionWith {a b a' b' : Term}
    (ha : __re_flatten (.Boolean true) a = a') (hb : __re_flatten (.Boolean false) b = b')
    (hna : a' ≠ .Stuck) (hnb : b' ≠ .Stuck) :
    __re_flatten (.Boolean false) (eoApp2 .re_union a b) = eoApp2 .re_union a' b' := by
  rw [show eoApp2 .re_union a b = (Term.Apply (.UOp .re_union) a).Apply b from rfl,
    __re_flatten.eq_12, ha, hb, mkBinary .re_union hna hnb]

private theorem flatTokens {r : Regex} {rs : List Token} (h : tokensInto? r [] = some rs) : Flat (encode r) rs := by
  obtain ⟨ps, he, hFlat⟩ := tokensSound h
  simpa [he] using hFlat

private theorem alternativesSound {r : Regex} {p : Alternatives} (h : alternatives? r = some p) :
    __re_flatten (.Boolean false) (encode r) = alternativesTerm p := by
  induction r generalizing p with
  | binary k a b ihA ihB =>
    cases k with
    | concat | inter => cases h
    | union =>
      by_cases he : b = .empty
      · subst b
        cases ha : tokensInto? a [] with
        | none => simp [alternatives?, ha] at h
        | some ps =>
          have hp : Alternatives.last ps = p := by simpa [alternatives?, ha] using h
          subst p
          exact flattenUnionWith (flatTokens ha).1 __re_flatten.eq_9 (chain_ne regexOp _) (by simp)
      · rw [alternatives?.eq_2 a b he] at h
        cases ha : tokensInto? a [] with
        | none => simp [ha] at h
        | some ps =>
          cases hb : alternatives? b with
          | none => simp [ha, hb] at h
          | some q =>
            have hp : Alternatives.next ps q = p := by simpa [ha, hb] using h
            subst p
            exact flattenUnionWith (flatTokens ha).1 (ihB hb) (chain_ne regexOp _) (alternativesNe q)
  | _ => cases h

private theorem flatAlternatives (r : Alternatives) :
    __re_flatten (.Boolean false) (alternativesTerm r) = alternativesTerm r := by
  induction r with
  | last p => exact flattenUnionWith (flatReList p) __re_flatten.eq_9 (chain_ne regexOp _) (by simp)
  | next p q ih => exact flattenUnionWith (flatReList p) ih (chain_ne regexOp _) (alternativesNe q)

private theorem unionFlat {a b : Term} {p : List Token} {q : Alternatives}
    (ha : __re_flatten (.Boolean true) a = reList p) (hb : __re_flatten (.Boolean false) b = alternativesTerm q) :
    FlatTerms (eoApp2 .re_union a b) [alternativesTerm (.next p q)] := by
  have hf : __re_flatten (.Boolean false) (eoApp2 .re_union a b) = alternativesTerm (.next p q) :=
    flattenUnionWith ha hb (chain_ne regexOp _) (alternativesNe q)
  refine ⟨?_, ?_⟩
  · rw [__re_flatten.eq_7 _ (by simp [eoApp2]) (by simp [eoApp2]) (by simp [eoApp2])
      (by simp [eoApp2]) (by simp [eoApp2]) (by simp [eoApp2]), hf]
    rfl
  · intro t ts ht
    rw [show eoApp2 .re_concat (eoApp2 .re_union a b) t =
        (Term.Apply (.UOp .re_concat) (eoApp2 .re_union a b)).Apply t from rfl,
      __re_flatten.eq_5 _ _ (by simp [eoApp2]) (by simp [eoApp2]), ht, hf,
      mkBinary .re_concat (alternativesNe _) (chain_ne regexOp _)]
    rfl

private def piecesTerms : Pieces → List Term
  | .fixed p => p.map tokenEo
  | .star p b q => p.map tokenEo ++ starTerm (reList b) :: piecesTerms q
  | .union p a b q => p.map tokenEo ++ alternativesTerm (.next a b) :: piecesTerms q

private abbrev rePieces (p : Pieces) : Term := reChain (piecesTerms p)

private theorem starFlat {r : Term} {b : List Token} (h : __re_flatten (.Boolean true) r = reList b) :
    FlatTerms (starTerm r) [starTerm (reList b)] := by
  have hf : __re_flatten (.Boolean false) (starTerm r) = starTerm (reList b) := by
    rw [__re_flatten.eq_10, h, mk_apply (by simp) (chain_ne regexOp _)]
  refine ⟨?_, ?_⟩
  · rw [__re_flatten.eq_7 _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hf]
    rfl
  · intro t ts ht
    rw [eoApp2, __re_flatten.eq_5 _ _ (by simp) (by simp), ht, hf,
      show __eo_mk_apply (.UOp .re_concat) (starTerm (reList b)) =
        .Apply (.UOp .re_concat) (starTerm (reList b)) from rfl,
      mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private theorem termsPrepend (r : List Token) (p : Pieces) :
    piecesTerms (p.prepend r) = r.map tokenEo ++ piecesTerms p := by
  cases p <;> simp [Pieces.prepend, piecesTerms, List.map_append, List.append_assoc]

private theorem piecesIntoSound {r : Regex} {tail out : Pieces} (h : piecesInto? r tail = some out) :
    ∃ ps, piecesTerms out = ps ++ piecesTerms tail ∧ FlatTerms (encode r) ps := by
  induction r generalizing tail out with
  | star r ih =>
    cases he : tokensInto? r [] with
    | none => simp [piecesInto?, he] at h
    | some b =>
      have ho : Pieces.star [] b tail = out := by simpa [piecesInto?, he] using h
      subst out
      obtain ⟨ps, hp, hf⟩ := tokensSound he
      rw [List.append_nil] at hp
      subst b
      exact ⟨_, rfl, starFlat hf.1⟩
  | binary k a b ihA ihB =>
    cases k with
    | concat =>
      change (piecesInto? b tail).bind (piecesInto? a) = some out at h
      cases hb : piecesInto? b tail with
      | none => simp [hb] at h
      | some rest =>
        have ha : piecesInto? a rest = some out := by simpa [hb] using h
        obtain ⟨xs, hx, hA⟩ := ihA ha
        obtain ⟨ys, hy, hB⟩ := ihB hb
        exact ⟨xs ++ ys, by rw [hx, hy, List.append_assoc], concatTermsFlat hA hB⟩
    | inter => cases h
    | union =>
      cases ha : tokensInto? a [] with
      | none => simp [piecesInto?, ha] at h
      | some p =>
        cases hb : alternatives? b with
        | none => simp [piecesInto?, ha, hb] at h
        | some q =>
          have ho : Pieces.union [] p q tail = out := by simpa [piecesInto?, ha, hb] using h
          subst out
          exact ⟨_, rfl, unionFlat (flatTokens ha).1 (alternativesSound hb)⟩
  | word w =>
    cases he : tokensInto? (.word w) [] with
    | none => simp [piecesInto?, he] at h
    | some rs =>
      have ho : tail.prepend rs = out := by simpa [piecesInto?, he] using h
      subst out
      obtain ⟨ps, hp, hf⟩ := tokensSound he
      rw [List.append_nil] at hp
      subst rs
      exact ⟨_, termsPrepend _ _, hf⟩
  | allchar => cases h; exact ⟨_, termsPrepend _ _, allcharFlat⟩
  | range lo hi => cases h; exact ⟨_, termsPrepend _ _, rangeFlat lo hi⟩
  | all | empty | complement => cases h

private theorem flatFixedWith (p : List Token) {tail : List Term}
    (h : __re_flatten (.Boolean true) (reChain tail) = reChain tail) :
    __re_flatten (.Boolean true) (reChain (p.map tokenEo ++ tail)) = reChain (p.map tokenEo ++ tail) := by
  induction p with
  | nil => exact h
  | cons x xs ih =>
    change __re_flatten (.Boolean true) (eoApp2 .re_concat (tokenEo x) (reChain (xs.map tokenEo ++ tail))) = _
    cases x with
    | char c => exact (wordFlat [c] (by change (1 : Int) < 4294967296; decide)).2 _ _ ih
    | anyChar => exact allcharFlat.2 _ _ ih
    | range lo hi => exact (rangeFlat lo hi).2 _ _ ih

private theorem flatPieces (p : Pieces) : __re_flatten (.Boolean true) (rePieces p) = rePieces p := by
  induction p with
  | fixed r => exact flatReList r
  | star p b q hq => exact flatFixedWith p ((starFlat (flatReList b)).2 _ _ hq)
  | union p a b q hq => exact flatFixedWith p ((unionFlat (flatReList a) (flatAlternatives b)).2 _ _ hq)

private theorem revUnionWith {a b a' b' : Term} (ha : __re_rev_map_rev a eps = a')
    (hb : __re_rev_comp b = b') (hna : a' ≠ .Stuck) (hnb : b' ≠ .Stuck) :
    __re_rev_comp (eoApp2 .re_union a b) = eoApp2 .re_union a' b' := by
  change __eo_mk_apply (__eo_mk_apply (.UOp .re_union) (__re_rev_map_rev a eps)) (__re_rev_comp b) = _
  rw [ha, hb, mkBinary .re_union hna hnb]

private theorem revAlternatives (r : Alternatives) : __re_rev_comp (alternativesTerm r) = alternativesTerm r.reverse := by
  induction r with
  | last p => exact revUnionWith (revRegex p) rfl (chain_ne regexOp _) (by simp)
  | next p q ih => exact revUnionWith (revRegex p) ih (chain_ne regexOp _) (alternativesNe _)

private theorem revCompoundWith (p : List Token) {a b : Term} {ts : List Term} (tail : Pieces)
    (ha : __re_rev_comp a = b) (hb : b ≠ .Stuck) :
    __re_rev_map_rev (reChain (p.map tokenEo ++ a :: ts)) (rePieces tail) =
      __re_rev_map_rev (reChain ts) (reChain (b :: piecesTerms (tail.prepend p.reverse))) := by
  rw [revFixedWith, ← termsPrepend]
  change __re_rev_map_rev ((Term.Apply (.UOp .re_concat) a).Apply (reChain ts))
    (rePieces (tail.prepend p.reverse)) = _
  rw [__re_rev_map_rev.eq_3 _ _ _ (chain_ne regexOp _), ha, mkBinary .re_concat hb (chain_ne regexOp _)]
  rfl

private theorem revPiecesInto (r tail : Pieces) :
    __re_rev_map_rev (rePieces r) (rePieces tail) = rePieces (r.reverseInto tail) := by
  induction r generalizing tail with
  | fixed r =>
    have h := revFixedWith r [] (piecesTerms tail)
    simp only [List.append_nil] at h
    have he : rePieces ((Pieces.fixed r).reverseInto tail) = reChain (r.reverse.map tokenEo ++ piecesTerms tail) :=
      congrArg reChain (termsPrepend r.reverse tail)
    rw [he]
    exact h.trans (__re_rev_map_rev.eq_2 _ (chain_ne regexOp _))
  | star p b q ih =>
    change __re_rev_map_rev (reChain (p.map tokenEo ++ starTerm (reList b) :: piecesTerms q)) (rePieces tail) = _
    have hr : __re_rev_comp (starTerm (reList b)) = starTerm (reList b.reverse) := by
      change __eo_mk_apply (.UOp .re_mult) (__re_rev_map_rev (reList b) eps) = _
      rw [revRegex, mk_apply (by simp) (chain_ne regexOp _)]
    rw [revCompoundWith p tail hr (by simp)]
    exact ih (.star [] b.reverse (tail.prepend p.reverse))
  | union p a b q ih =>
    change __re_rev_map_rev (reChain (p.map tokenEo ++ alternativesTerm (.next a b) :: piecesTerms q)) (rePieces tail) = _
    rw [revCompoundWith p tail (revAlternatives (.next a b)) (alternativesNe _)]
    exact ih (.union [] a.reverse b.reverse (tail.prepend p.reverse))

private theorem revPieces (r : Pieces) : __re_rev_map_rev (rePieces r) eps = rePieces r.reverse :=
  revPiecesInto r (.fixed [])

private theorem lenOpaque {n : Node} (h : (Atom.opaque n).Good) : __eo_len n.toEo = .Stuck := by
  obtain ⟨ht, hn⟩ := h
  change termTy n.toEo = _ at ht
  generalize he : n.toEo = e at ht ⊢
  cases e <;> try rfl
  · exact False.elim (hn _ he)
  · rw [termTy_binary, native_ite] at ht
    split at ht <;> cases ht

private def consumed : Option (List Atom × List Token) → Term
  | none => .Boolean false
  | some (s, r) => membership (strList s) (reList r)

private theorem lenChar (c : Nat) : __eo_is_eq (__eo_len (.String [c])) (.Numeral 1) = .Boolean true := rfl

private def consumeRemainder (tail : List Term) (fuel : List Atom) : Option (List Atom × List Token) → Term
  | none => .Boolean false
  | some (s, []) => __str_re_consume_rec (strList s) (reChain tail) (strList fuel)
  | some (s, r@(_ :: _)) => membership (strList s) (reChain (r.map tokenEo ++ tail))

private theorem consumePrefixSound (s : List Atom) (r : List Token) (tail : List Term) (fuel : List Atom)
    (hs : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (reChain (r.map tokenEo ++ tail)) (strList fuel) =
      consumeRemainder tail fuel (consume s r) := by
  have hf := chain_ne WordChain.listOp (fuel.map Atom.term)
  induction s generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons p ps =>
      cases p <;>
        (apply __str_re_consume_rec.eq_14 <;> first | exact hf |
          simp [eoApp1, eoApp2, tokenEo, AciProof.chain, eoRightAssocNil, empty])
  | cons a as ih =>
    cases r with
    | nil => cases a <;> rfl
    | cons p ps =>
      have htail : ∀ a ∈ as, a.Good := fun a ha => hs a (by simp [ha])
      change __str_re_consume_rec (.Apply (.Apply (.UOp .str_concat) a.term) (strList as))
        (.Apply (.Apply (.UOp .re_concat) (tokenEo p)) (reChain (ps.map tokenEo ++ tail))) (strList fuel) = _
      cases a with
      | char c =>
        cases p with
        | char d =>
          rw [Atom.term, tokenEo, eoApp1, __str_re_consume_rec.eq_5 _ _ _ _ _ (by simp) hf]
          by_cases h : c = d
          · subst d
            rw [eo_eq_self (by simp), eo_ite_true]
            exact (ih ps htail).trans (by simp [consume, Token.matches])
          · rw [eo_eq (by simp) (by simp), decide_eq_false (fun he => h (List.cons.inj (Term.String.inj he)).1.symm),
              eo_ite_false, lenChar, lenChar]
            have hd : (c == d) = false := Bool.eq_false_iff.mpr fun he => h (beq_iff_eq.mp he)
            rw [show __eo_and (.Boolean true) (.Boolean true) = .Boolean true from rfl, eo_ite_true]
            simp [consume, Token.matches, hd, consumeRemainder]
        | anyChar =>
          rw [Atom.term, tokenEo, __str_re_consume_rec.eq_7 _ _ _ _ hf,
            show __eo_is_eq (__eo_len (.String [c])) (.Numeral 1) = .Boolean true from rfl, eo_ite_true]
          exact ih ps htail
        | range lo hi =>
          rw [Atom.term, tokenEo, eoApp2, __str_re_consume_rec.eq_6 _ _ _ _ _ _ hf]
          change __eo_ite (.Boolean true)
            (__eo_ite (__eo_requires (.Boolean true) (.Boolean true)
              (__str_eval_str_in_re_rec (__str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String [c])))
                (eoApp2 .re_range (.String [lo]) (.String [hi])))) _ _) _ = _
          rw [eo_ite_true, requires_true, flatten [c] (by change (1 : Int) < 4294967296; decide),
            ReAtom.rangeMembership]
          cases hm : ReAtom.inside lo c hi
          · rw [eo_ite_false]; simp [consume, Token.matches, hm, consumeRemainder]
          · rw [eo_ite_true]; exact (ih ps htail).trans (by simp [consume, Token.matches, hm])
      | «opaque» n =>
        have hn := hs (.opaque n) (by simp)
        have hLen : __eo_is_eq (__eo_len n.toEo) (.Numeral 1) = .Boolean false := by
          rw [lenOpaque hn]
          rfl
        have ht : n.toEo ≠ .Stuck := by
          have hT := Atom.ty hn
          change termTy n.toEo = _ at hT
          intro he
          rw [he, termTy_stuck] at hT
          cases hT
        cases p with
        | char a =>
          rw [Atom.term, tokenEo, eoApp1, __str_re_consume_rec.eq_5 _ _ _ _ _ (by simp) hf,
            eo_eq ht (by simp), decide_eq_false (Ne.symm (hn.2 [a])), eo_ite_false, hLen]
          rfl
        | anyChar =>
          rw [Atom.term, tokenEo, __str_re_consume_rec.eq_7 _ _ _ _ hf, hLen, eo_ite_false]
          rfl
        | range lo hi =>
          rw [Atom.term, tokenEo, eoApp2, __str_re_consume_rec.eq_6 _ _ _ _ _ _ hf, hLen]
          rfl

private theorem consumeSound (s : List Atom) (r : List Token) (fuel : List Atom)
    (hs : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (reList r) (strList fuel) = consumed (consume s r) := by
  rw [show __str_re_consume_rec (strList s) (reList r) (strList fuel) =
    consumeRemainder [] fuel (consume s r) by simpa only [List.append_nil] using consumePrefixSound s r [] fuel hs]
  cases consume s r with
  | none => rfl
  | some pair =>
    obtain ⟨ss, rs⟩ := pair
    cases rs with
    | nil =>
      change __str_re_consume_rec (strList ss) eps (strList fuel) = membership (strList ss) eps
      cases ss <;>
        (apply __str_re_consume_rec.eq_14 <;> first | exact chain_ne WordChain.listOp _ |
          simp [eoApp2, AciProof.chain, eoRightAssocNil, empty])
    | cons p ps =>
      change membership (strList ss) (reChain (((p :: ps).map tokenEo) ++ [])) = _
      rw [List.append_nil]
      rfl

private theorem consumeSubset {s s' : List Atom} {r r' : List Token} (h : consume s r = some (s', r')) :
    List.Sublist s' s := by
  induction s generalizing r with
  | nil => cases h; exact .slnil
  | cons a as ih =>
    cases r with
    | nil => cases a <;> cases h <;> exact List.Sublist.refl _
    | cons p ps =>
      cases a with
      | char c =>
        rw [consume] at h
        split at h
        · exact (ih h).cons _
        · cases h
      | «opaque» n => cases h; exact List.Sublist.refl _

private theorem consumeSize {s s' : List Atom} {r r' : List Token} (h : consume s r = some (s', r')) :
    s.length + r'.length = s'.length + r.length := by
  induction s generalizing r with
  | nil => cases h; rfl
  | cons a as ih =>
    cases r with
    | nil => cases a <;> cases h <;> rfl
    | cons p ps =>
      cases a with
      | char c =>
        rw [consume] at h
        split at h
        · have he := ih h
          simp only [List.length_cons]
          omega
        · cases h
      | «opaque» n => cases h; rfl

private theorem strChainInj {xs ys : List Term} (h : strChain xs = strChain ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [AciProof.chain, eoRightAssocNil, eoApp2, empty]
  | cons x xs ih =>
    cases ys with
    | nil => simp [AciProof.chain, eoRightAssocNil, eoApp2, empty] at h
    | cons y ys =>
      change eoApp2 .str_concat x (strChain xs) = eoApp2 .str_concat y (strChain ys) at h
      have hh : x = y ∧ strChain xs = strChain ys := by simpa only [eoApp2, Term.Apply.injEq, true_and] using h
      rw [hh.1, ih hh.2]

private theorem reListEqEps (r : List Token) : __eo_eq (reList r) eps = .Boolean r.isEmpty := by
  cases r with
  | nil => exact eo_eq_self regexOp.ne
  | cons p ps =>
    rw [eo_eq (chain_ne regexOp _) regexOp.ne, decide_eq_false (show eps ≠ reList (p :: ps) by
      change eps ≠ (Term.Apply (.UOp .re_concat) (tokenEo p)).Apply (reList ps)
      simp)]
    rfl

private def pieceConsumed : Pass → Term
  | none => .Boolean false
  | some (s, r) => membership (strList s) (rePieces r)

private def PassGood : Pass → Prop
  | none => True
  | some (s, _) => ∀ a ∈ s, a.Good

private theorem fixedPassEo (o : Option (List Atom × List Token)) : pieceConsumed (fixedPass o) = consumed o := by
  cases o with
  | none => rfl
  | some pair => cases pair; rfl

private theorem fixedPassGood {s : List Atom} {p : List Token} (hg : ∀ a ∈ s, a.Good) :
    PassGood (fixedPass (consume s p)) := by
  cases he : consume s p with
  | none => trivial
  | some pair =>
    obtain ⟨ss, rs⟩ := pair
    exact fun a ha => hg a ((consumeSubset he).subset ha)

private theorem starOnEmpty (b : List Token) (q : Pieces) (fuel : List Atom) :
    __str_re_consume_rec empty (rePieces (.star [] b q)) (strList fuel) =
      membership empty (rePieces (.star [] b q)) := by
  change __str_re_consume_rec empty ((Term.Apply (.UOp .re_concat) (starTerm (reList b))).Apply (rePieces q))
    (strList fuel) = _
  apply __str_re_consume_rec.eq_14 <;> first | exact chain_ne WordChain.listOp _ | simp

private theorem starNoFuel (b : List Token) (q : Pieces) (s : List Atom) :
    __str_re_consume_rec (strList s) (rePieces (.star [] b q)) empty =
      membership (strList s) (rePieces (.star [] b q)) := by
  cases s with
  | nil => exact starOnEmpty b q []
  | cons a as => exact __str_re_consume_rec.eq_9 empty _ _ _ _ (by simp) (by simp)

private theorem isEqFalseMembership (s r : Term) :
    __eo_is_eq (membership s r) (.Boolean false) = .Boolean false := by
  simp [__eo_is_eq, eoApp2, native_and, native_not, native_teq]

private theorem isEqFalsePieces (o : Pass) : __eo_is_eq (pieceConsumed o) (.Boolean false) = .Boolean o.isNone := by
  cases o with
  | none => rfl
  | some p =>
    obtain ⟨s, r⟩ := p
    exact isEqFalseMembership _ _

private theorem iteIsEqSame (t v : Term) : __eo_ite (__eo_is_eq t (.Boolean false)) v v = v := by
  have h (b : Bool) : __eo_ite (.Boolean b) v v = v := by cases b <;> rfl
  exact h _

private theorem eqFalseConsumed (s : List Atom) (r : List Token) :
    __eo_eq (consumed (some (s, r))) (.Boolean false) = .Boolean false := by
  change __eo_eq (membership (strList s) (reList r)) (.Boolean false) = .Boolean false
  rw [eo_eq (by simp [eoApp2]) (by simp), decide_eq_false (by simp [eoApp2])]

private theorem consumeMeteredSound {s : List Atom} {r : List Token} {budget left : Nat}
    {out : Option (List Atom × List Token)} (h : consumeMetered s r budget = some (out, left)) :
    consume s r = out := by
  induction s generalizing r budget out left with
  | nil => cases h; rfl
  | cons a as ih =>
    cases r with
    | nil => cases a <;> cases h <;> rfl
    | cons p ps =>
      cases a with
      | «opaque» n => cases h; rfl
      | char c =>
        cases budget with
        | zero => cases h
        | succ n =>
          rw [consumeMetered.eq_1] at h
          rw [consume]
          split at h
          · rename_i hm
            rw [ite_eq_left hm]
            exact ih h
          · rename_i hm
            rw [ite_eq_right hm]
            cases h
            rfl

private theorem consumeMeteredDrop {s ss : List Atom} {r rs : List Token} {budget left : Nat}
    (h : consumeMetered s r budget = some (some (ss, rs), left)) :
    s.drop (budget - left) = ss ∧ left ≤ budget ∧ budget - left ≤ s.length := by
  induction s generalizing r budget left with
  | nil => cases h; simp
  | cons a as ih =>
    cases r with
    | nil => cases a <;> cases h <;> simp
    | cons p ps =>
      cases a with
      | «opaque» n => cases h; simp
      | char c =>
        cases budget with
        | zero => cases h
        | succ n =>
          rw [consumeMetered.eq_1] at h
          split at h
          · obtain ⟨hDrop, hLeft, hLen⟩ := ih h
            have he : n + 1 - left = (n - left) + 1 := by omega
            rw [he, List.drop_succ_cons]
            exact ⟨hDrop, by omega, by simp only [List.length_cons]; omega⟩
          · cases h

private def UnionSpec (s : List Atom) (t : Term) : UnionMatch → Prop
  | .rejected => t = .Boolean false
  | .stalled => ∃ ss r, t = membership (strList ss) r ∧ r ≠ eps ∧ r ≠ .Stuck
  | .matched length => t = membership (strList (s.drop length)) eps ∧ length ≤ s.length

private theorem stalledUnion (s : List Atom) (r : Alternatives) :
    UnionSpec s (membership (strList s) (alternativesTerm r)) .stalled := by
  refine ⟨s, alternativesTerm r, rfl, ?_, alternativesNe r⟩
  cases r <;> simp [alternativesTerm, eoApp2]

private theorem consumeAlternativeSound (s : List Atom) (p : List Token) (fuel : List Atom)
    {budget left : Nat} {out : UnionMatch} (h : consumeAlternative s p budget = some (out, left))
    (hg : ∀ a ∈ s, a.Good) : UnionSpec s (__str_re_consume_rec (strList s) (reList p) (strList fuel)) out := by
  cases budget with
  | zero => cases h
  | succ n =>
    cases he : consumeMetered s p n with
    | none => simp [consumeAlternative, he] at h
    | some pair =>
      obtain ⟨used, rest⟩ := pair
      have hc := consumeMeteredSound he
      rw [consumeSound s p fuel hg, hc]
      cases used with
      | none =>
        have hh : some (.rejected, rest) = some (out, left) := by simpa [consumeAlternative, he] using h
        cases hh
        rfl
      | some pair =>
        obtain ⟨ss, rs⟩ := pair
        cases rs with
        | nil =>
          have hh : some (.matched (n - rest), rest) = some (out, left) := by simpa [consumeAlternative, he] using h
          cases hh
          obtain ⟨hDrop, _, hLen⟩ := consumeMeteredDrop he
          exact ⟨congrArg (fun xs => membership (strList xs) eps) hDrop.symm, hLen⟩
        | cons c cs =>
          have hh : some (.stalled, rest) = some (out, left) := by simpa [consumeAlternative, he] using h
          cases hh
          refine ⟨ss, reList (c :: cs), rfl, ?_, chain_ne regexOp _⟩
          change (Term.Apply (.UOp .re_concat) (tokenEo c)).Apply (reList cs) ≠ eps
          simp

private theorem mergeMatchedSound (s : List Atom) (n : Nat) (r : Alternatives) {t : Term} {o : UnionMatch}
    (hn : n ≤ s.length) (h : UnionSpec s t o) :
    let first := membership (strList (s.drop n)) eps
    UnionSpec s (__eo_ite (__eo_is_eq t (.Boolean false)) first
      (__eo_ite (__eo_eq first t) first (membership (strList s) (alternativesTerm r))))
        (UnionMatch.mergeMatched n o) := by
  dsimp only
  cases o with
  | rejected =>
    change t = .Boolean false at h
    rw [h, show __eo_is_eq (.Boolean false) (.Boolean false) = .Boolean true from rfl, eo_ite_true]
    exact ⟨rfl, hn⟩
  | stalled =>
    obtain ⟨ss, rt, ht, hEps, _⟩ := h
    have hDiff : membership (strList ss) rt ≠ membership (strList (s.drop n)) eps := by
      intro he
      exact hEps (congrArg __str_membership_re he)
    rw [ht, isEqFalseMembership, eo_ite_false, eo_eq (by simp [eoApp2]) (by simp [eoApp2]),
      decide_eq_false hDiff, eo_ite_false]
    exact stalledUnion s r
  | matched m =>
    obtain ⟨ht, hm⟩ := h
    rw [ht, isEqFalseMembership, eo_ite_false]
    by_cases he : n = m
    · subst m
      rw [eo_eq_self (by simp [eoApp2]), eo_ite_true]
      simpa [UnionMatch.mergeMatched] using (show UnionSpec s (membership (strList (s.drop n)) eps) (.matched n) from
        ⟨rfl, hn⟩)
    · have hDiff : membership (strList (s.drop m)) eps ≠ membership (strList (s.drop n)) eps := by
        intro hEq
        have hh : strList (s.drop m) = strList (s.drop n) := congrArg __str_membership_str hEq
        have hl := congrArg List.length (strChainInj hh)
        simp only [List.length_map, List.length_drop] at hl
        omega
      rw [eo_eq (by simp [eoApp2]) (by simp [eoApp2]), decide_eq_false hDiff, eo_ite_false]
      simpa [UnionMatch.mergeMatched, he] using stalledUnion s r

private theorem consumeUnionSound (s fuel : List Atom) (r : Alternatives) {budget left : Nat} {out : UnionMatch}
    (h : consumeUnion s r budget = some (out, left)) (hg : ∀ a ∈ s, a.Good) :
    UnionSpec s (__str_re_consume_union (strList s) (alternativesTerm r) (strList fuel)) out := by
  have hs := chain_ne WordChain.listOp (s.map Atom.term)
  have hf := chain_ne WordChain.listOp (fuel.map Atom.term)
  induction r generalizing budget left out with
  | last p =>
    change UnionSpec s (__str_re_consume_union (strList s)
      ((Term.Apply (.UOp .re_union) (reList p)).Apply reNone) (strList fuel)) out
    rw [__str_re_consume_union.eq_3 _ _ _ hs hf]
    exact consumeAlternativeSound s p fuel h hg
  | next p q ih =>
    change UnionSpec s (__str_re_consume_union (strList s)
      ((Term.Apply (.UOp .re_union) (reList p)).Apply (alternativesTerm q)) (strList fuel)) out
    rw [__str_re_consume_union.eq_4 _ _ _ _ (alternativesNotEmpty q) hs hf]
    cases hp : consumeAlternative s p budget with
    | none => simp [consumeUnion, hp] at h
    | some pair =>
      obtain ⟨branch, rest⟩ := pair
      have hp' := consumeAlternativeSound s p fuel hp hg
      cases branch with
      | rejected =>
        change __str_re_consume_rec (strList s) (reList p) (strList fuel) = .Boolean false at hp'
        rw [hp', show __eo_is_eq (.Boolean false) (.Boolean false) = .Boolean true from rfl, eo_ite_true]
        exact ih (by simpa [consumeUnion, hp] using h)
      | stalled =>
        have hh : some (.stalled, rest) = some (out, left) := by simpa [consumeUnion, hp] using h
        cases hh
        obtain ⟨ss, rt, ht, hEps, hN⟩ := hp'
        rw [ht, isEqFalseMembership, eo_ite_false, show __str_membership_re (membership (strList ss) rt) = rt from rfl,
          eo_eq hN regexOp.ne, decide_eq_false (Ne.symm hEps), eo_ite_false]
        exact stalledUnion s (.next p q)
      | matched n =>
        cases hq : consumeUnion s q rest with
        | none => simp [consumeUnion, hp, hq] at h
        | some pair =>
          obtain ⟨other, spare⟩ := pair
          have hh : some (UnionMatch.mergeMatched n other, spare) = some (out, left) := by
            simpa [consumeUnion, hp, hq] using h
          cases hh
          obtain ⟨ht, hn⟩ := hp'
          rw [ht, isEqFalseMembership, eo_ite_false,
            show __str_membership_re (membership (strList (s.drop n)) eps) = eps from rfl,
            eo_eq_self regexOp.ne, eo_ite_true]
          exact mergeMatchedSound s n (.next p q) hn (ih hq)

private theorem unionOnEmpty (a : List Token) (b : Alternatives) (q : Pieces) (fuel : List Atom) :
    __str_re_consume_rec empty (rePieces (.union [] a b q)) (strList fuel) =
      membership empty (rePieces (.union [] a b q)) := by
  change __str_re_consume_rec empty
    ((Term.Apply (.UOp .re_concat) (alternativesTerm (.next a b))).Apply (rePieces q)) (strList fuel) = _
  apply __str_re_consume_rec.eq_14 <;> first | exact chain_ne WordChain.listOp _ | simp [alternativesTerm, eoApp2]

mutual

private theorem consumePiecesSound (s fuel : List Atom) (r : Pieces) (budget : Nat) {out : Pass} {left : Nat}
    (h : consumePieces s fuel r budget = some (out, left)) (hg : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (rePieces r) (strList fuel) = pieceConsumed out ∧ PassGood out := by
  cases budget with
  | zero => rw [consumePieces.eq_4 _ _ _ _ (by simp)] at h; cases h
  | succ n =>
    cases r with
    | fixed p =>
      rw [consumePieces.eq_1] at h
      cases he : consumeMetered s p n with
      | none => simp [he] at h
      | some pair =>
        obtain ⟨used, rest⟩ := pair
        have ho : fixedPass used = out := by
          have hh : some (fixedPass used, rest) = some (out, left) := by simpa [he] using h
          exact (Prod.mk.inj (Option.some.inj hh)).1
        subst out
        have hc := consumeMeteredSound he
        rw [← hc]
        exact ⟨(consumeSound s p fuel hg).trans (fixedPassEo _).symm, fixedPassGood hg⟩
    | star p b q =>
      rw [consumePieces.eq_2] at h
      cases he : consumeMetered s p n with
      | none => simp [he] at h
      | some pair =>
        obtain ⟨used, rest⟩ := pair
        change __str_re_consume_rec (strList s) (reChain (p.map tokenEo ++ starTerm (reList b) :: piecesTerms q))
          (strList fuel) = _ ∧ _
        have hc := consumeMeteredSound he
        rw [consumePrefixSound s p _ fuel hg, hc]
        cases used with
        | none =>
          have hh : some (none, rest) = some (out, left) := by simpa [he] using h
          cases hh
          exact ⟨rfl, trivial⟩
        | some used =>
          obtain ⟨ss, ps⟩ := used
          have hs : ∀ a ∈ ss, a.Good := fun a ha => hg a ((consumeSubset hc).subset ha)
          cases ps with
          | nil =>
            have hNext : consumeInnerStar b q ss fuel rest = some (out, left) := by simpa [he] using h
            exact consumeInnerStarSound b q ss fuel rest hNext hs
          | cons t ts =>
            have hh : some (some (ss, Pieces.star (t :: ts) b q), rest) = some (out, left) := by
              simpa [he] using h
            cases hh
            exact ⟨rfl, hs⟩
    | union p a b q =>
      rw [consumePieces.eq_3] at h
      cases he : consumeMetered s p n with
      | none => simp [he] at h
      | some pair =>
        obtain ⟨used, rest⟩ := pair
        change __str_re_consume_rec (strList s) (reChain (p.map tokenEo ++ alternativesTerm (.next a b) :: piecesTerms q))
          (strList fuel) = _ ∧ _
        have hc := consumeMeteredSound he
        rw [consumePrefixSound s p _ fuel hg, hc]
        cases used with
        | none =>
          have hh : some (none, rest) = some (out, left) := by simpa [he] using h
          cases hh
          exact ⟨rfl, trivial⟩
        | some used =>
          obtain ⟨ss, ps⟩ := used
          have hs : ∀ x ∈ ss, x.Good := fun x hx => hg x ((consumeSubset hc).subset hx)
          cases ps with
          | cons t ts =>
            have hh : some (some (ss, Pieces.union (t :: ts) a b q), rest) = some (out, left) := by
              simpa [he] using h
            cases hh
            exact ⟨rfl, hs⟩
          | nil =>
            cases ss with
            | nil =>
              have hh : some (some ([], Pieces.union [] a b q), rest) = some (out, left) := by simpa [he] using h
              cases hh
              exact ⟨unionOnEmpty a b q fuel, hs⟩
            | cons x xs =>
              cases hu : consumeUnion (x :: xs) (.next a b) rest with
              | none => simp [he, hu] at h
              | some pair =>
                obtain ⟨chosen, remain⟩ := pair
                let st := (Term.Apply (.UOp .str_concat) x.term).Apply (strList xs)
                let un := alternativesTerm (.next a b)
                have hRec := __str_re_consume_rec.eq_10 (strList fuel) x.term (strList xs) un (rePieces q)
                  (by simp [un, alternativesTerm, eoApp2]) (by simp [un, alternativesTerm, eoApp2])
                  (by simp [un, alternativesTerm, eoApp2]) (by simp [un, alternativesTerm, eoApp2])
                  (by simp [un, alternativesTerm, eoApp2]) (chain_ne WordChain.listOp _)
                  (by simp [un, alternativesTerm, eoApp2])
                have hUn : __str_re_consume_rec st un (strList fuel) = __str_re_consume_union st un (strList fuel) :=
                  __str_re_consume_rec.eq_13 _ _ _ _ (chain_ne WordChain.listOp (List.map Atom.term (x :: xs)))
                    (chain_ne WordChain.listOp _)
                change __str_re_consume_rec st ((Term.Apply (.UOp .re_concat) un).Apply (rePieces q))
                  (strList fuel) = _ ∧ _
                rw [hRec, hUn]
                have spec : UnionSpec (x :: xs) (__str_re_consume_union st un (strList fuel)) chosen :=
                  consumeUnionSound _ fuel _ hu hs
                cases chosen with
                | rejected =>
                  have hh : some (none, remain) = some (out, left) := by simpa [he, hu] using h
                  cases hh
                  change __str_re_consume_union st un (strList fuel) = .Boolean false at spec
                  rw [spec, show __eo_is_eq (.Boolean false) (.Boolean false) = .Boolean true from rfl, eo_ite_true]
                  exact ⟨rfl, trivial⟩
                | stalled =>
                  have hh : some (some (x :: xs, Pieces.union [] a b q), remain) = some (out, left) := by
                    simpa [he, hu] using h
                  cases hh
                  obtain ⟨ss, r, ht, hEps, hN⟩ := spec
                  have hTest : __eo_is_eq r eps = .Boolean false := by
                    simp [__eo_is_eq, native_and, native_not, native_teq, hN, Ne.symm hEps]
                  rw [ht, isEqFalseMembership, eo_ite_false,
                    show __str_membership_re (membership (strList ss) r) = r from rfl, hTest, eo_ite_false]
                  exact ⟨rfl, hs⟩
                | matched k =>
                  have hNext : consumePieces ((x :: xs).drop k) fuel q remain = some (out, left) := by
                    simpa [he, hu] using h
                  obtain ⟨ht, _⟩ := spec
                  rw [ht, isEqFalseMembership, eo_ite_false,
                    show __str_membership_re (membership (strList ((x :: xs).drop k)) eps) = eps from rfl,
                    show __eo_is_eq eps eps = .Boolean true from rfl, eo_ite_true]
                  exact consumePiecesSound _ fuel q remain hNext (fun y hy => hs y ((List.drop_sublist _ _).subset hy))
termination_by (r.depth, fuel.length, 1)
decreasing_by
  all_goals simp_wf
  all_goals subst r
  all_goals rw [Pieces.depth]
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by decide))
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

private theorem consumeInnerStarSound (b : List Token) (q : Pieces) (s fuel : List Atom) (budget : Nat)
    {out : Pass} {left : Nat} (h : consumeInnerStar b q s fuel budget = some (out, left)) (hg : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (rePieces (.star [] b q)) (strList fuel) = pieceConsumed out ∧ PassGood out := by
  cases budget with
  | zero => rw [consumeInnerStar.eq_3 _ _ _ _ _ (by simp)] at h; cases h
  | succ n =>
    cases fuel with
    | nil =>
      rw [consumeInnerStar.eq_2 _ _ _ _ _ (by simp)] at h
      change some (some (s, Pieces.star [] b q), n) = some (out, left) at h
      cases h
      exact ⟨starNoFuel b q s, hg⟩
    | cons f fuel =>
      cases s with
      | nil =>
        rw [consumeInnerStar.eq_2 _ _ _ _ _ (by simp)] at h
        change some (some ([], Pieces.star [] b q), n) = some (out, left) at h
        cases h
        exact ⟨starOnEmpty b q (f :: fuel), hg⟩
      | cons a as =>
        rw [consumeInnerStar.eq_1] at h
        cases hm : consumeMetered (a :: as) b n with
        | none => simp [hm] at h
        | some pair =>
          obtain ⟨body, rest⟩ := pair
          let s := a :: as
          let fs := f :: fuel
          have hb : consume s b = body := consumeMeteredSound hm
          have he : __str_re_consume_rec (strList s) (rePieces (.star [] b q)) (strList fs) = _ :=
            __str_re_consume_rec.eq_8 a.term (strList as) (reList b) (rePieces q) f.term (strList fuel)
          have hFixed :
              __str_re_consume_rec ((Term.Apply (.UOp .str_concat) a.term).Apply (strList as)) (reList b)
                ((Term.Apply (.UOp .str_concat) f.term).Apply (strList fuel)) = consumed (consume s b) :=
            consumeSound s b fs hg
          change __str_re_consume_rec (strList s) (rePieces (.star [] b q)) (strList fs) =
            pieceConsumed out ∧ PassGood out
          rw [he, hFixed, hb]
          have tailSound {o : Pass} {remain : Nat} (ht : consumePieces s fs q rest = some (o, remain)) :
              __str_re_consume_rec ((Term.Apply (.UOp .str_concat) a.term).Apply (strList as)) (rePieces q)
                ((Term.Apply (.UOp .str_concat) f.term).Apply (strList fuel)) = pieceConsumed o ∧ PassGood o :=
            consumePiecesSound s fs q rest ht hg
          cases body with
          | none =>
            have hTail : consumePieces s fs q rest = some (out, left) := by simpa [hm] using h
            rw [consumed, eo_eq_self (by simp), eo_ite_true]
            exact tailSound hTail
          | some pair =>
            obtain ⟨ss, rs⟩ := pair
            rw [eqFalseConsumed, eo_ite_false,
              show __str_membership_re (consumed (some (ss, rs))) = reList rs from rfl, reListEqEps]
            cases rs with
            | cons c cs =>
              have hh : some (some (s, Pieces.star [] b q), rest) = some (out, left) := by
                simpa [hm] using h
              cases hh
              rw [show (c :: cs).isEmpty = false from rfl, eo_ite_false]
              exact ⟨rfl, hg⟩
            | nil =>
              rw [show ([] : List Token).isEmpty = true from rfl, eo_ite_true,
                show __str_membership_str (consumed (some (ss, []))) = strList ss from rfl]
              by_cases hEmpty : b = []
              · subst b
                have hS : s = ss := by
                  have hc : consume s [] = some (s, []) := by cases a <;> rfl
                  exact (Prod.mk.inj (Option.some.inj (hc.symm.trans hb))).1
                subst ss
                have hh : some (some (s, Pieces.star [] [] q), rest) = some (out, left) := by
                  simpa [hm] using h
                cases hh
                have hEq : __eo_eq (((Term.UOp .str_concat).Apply a.term).Apply (strList as)) (strList s) =
                    .Boolean true := eo_eq_self (chain_ne WordChain.listOp (s.map Atom.term))
                rw [hEq, eo_ite_true, iteIsEqSame]
                exact ⟨rfl, hg⟩
              · have hNE : b.isEmpty = false := by cases b <;> simp_all
                cases hq : consumePieces s fs q rest with
                | none => simp [hm, hNE, show consumePieces (a :: as) (f :: fuel) q rest = none from hq] at h
                | some pair =>
                  obtain ⟨tail, remain⟩ := pair
                  have hNative : consumePieces (a :: as) (f :: fuel) q rest = some (tail, remain) := hq
                  rw [(tailSound hq).1, isEqFalsePieces]
                  cases tail with
                  | some p =>
                    have hh : some (some (s, Pieces.star [] b q), remain) = some (out, left) := by
                      simpa [hm, hNE, hNative] using h
                    cases hh
                    simp only [Option.isNone, eo_ite_false]
                    exact ⟨rfl, hg⟩
                  | none =>
                    have hNext : consumeInnerStar b q ss fuel remain = some (out, left) := by
                      simpa [hm, hNE, hNative] using h
                    have hSize := consumeSize hb
                    have hDiff : strList ss ≠ strList s := by
                      intro hEq
                      have hl := congrArg List.length (strChainInj hEq)
                      simp only [List.length_map] at hl
                      cases b <;> simp_all
                    have hEq : __eo_eq (strList s) (strList ss) = .Boolean false := by
                      rw [eo_eq (chain_ne WordChain.listOp _) (chain_ne WordChain.listOp _), decide_eq_false hDiff]
                    change __eo_eq (((Term.UOp .str_concat).Apply a.term).Apply (strList as)) (strList ss) =
                      .Boolean false at hEq
                    simp only [Option.isNone, hEq, eo_ite_true, eo_ite_false]
                    exact consumeInnerStarSound b q ss fuel remain hNext (fun x hx => hg x ((consumeSubset hb).subset hx))
termination_by (q.depth + 1, fuel.length, 0)
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))

end

private theorem wordEo (w : List Nat) : (Node.const (.string w)).toEo = .String w := by
  rw [toEo, Const.toEo]

private theorem literalEo (w : List Nat) : (literal w).toEo = eoApp1 .str_to_re (.String w) := by
  rw [literal, toEo_k1 (op := .str_to_re) rfl, wordEo, eoApp1]

private abbrev stringParts (ps : List Part) : Term := strChain (ps.map (fun p => p.string.toEo))
private abbrev regexParts (ps : List Part) : Term := reChain (ps.map (fun p => p.regex.toEo))

private theorem packedNode {n : Node} {s : List Atom} (h : Part.node n ∈ pack s) : Atom.opaque n ∈ s := by
  induction s with
  | nil => simp [pack] at h
  | cons a ss ih =>
    cases a with
    | char c =>
      have hn : Part.node n ∈ pack ss := by
        rw [pack] at h
        cases hp : pack ss with
        | nil => simp [hp, prependWord] at h
        | cons p ps => cases p <;> simpa [hp, prependWord] using h
      exact List.mem_cons_of_mem _ (ih hn)
    | «opaque» x =>
      simp only [pack, List.mem_cons, Part.node.injEq] at h
      rcases h with rfl | hm
      · simp
      · exact List.mem_cons_of_mem _ (ih hm)

private theorem collectString {s : List Atom} (h : ∀ n, Atom.opaque n ∈ s → (Atom.opaque n).Good) :
    __str_collect (strList s) = stringParts (pack s) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    have htail : ∀ n, Atom.opaque n ∈ as → (Atom.opaque n).Good := fun n hn => h n (List.mem_cons_of_mem _ hn)
    change __str_collect (.Apply (.Apply (.UOp .str_concat) a.term) (strList as)) = _
    rw [__str_collect.eq_2, ih htail]
    cases a with
    | «opaque» n =>
      rw [Atom.term, lenOpaque (h n (by simp)), show __eo_is_eq .Stuck (.Numeral 1) = .Boolean false from rfl,
        eo_ite_false, mk_apply (by simp) (chain_ne listOp _)]
      rfl
    | char c =>
      rw [Atom.term, show __eo_is_eq (__eo_len (.String [c])) (.Numeral 1) = .Boolean true from rfl, eo_ite_true, pack]
      cases hp : pack as with
      | nil =>
        change __str_collect_merge (.String [c]) empty = eoApp2 .str_concat (Node.const (.string [c])).toEo empty
        rw [__str_collect_merge.eq_3 _ (by simp), wordEo]
        rfl
      | cons p ps =>
        change __str_collect_merge (.String [c]) (.Apply (.Apply (.UOp .str_concat) p.string.toEo) (stringParts ps)) = _
        rw [__str_collect_merge.eq_2 _ _ _ (by simp)]
        cases p with
        | word w =>
          change __eo_ite (__eo_is_str (Node.const (.string w)).toEo)
            (__eo_mk_apply (__eo_mk_apply (.UOp .str_concat)
              (__eo_concat (.String [c]) (Node.const (.string w)).toEo)) (stringParts ps)) _ =
            eoApp2 .str_concat (Node.const (.string (c :: w))).toEo (stringParts ps)
          rw [wordEo, wordEo, show __eo_is_str (.String w) = .Boolean true from rfl, eo_ite_true,
            show __eo_concat (.String [c]) (.String w) = .String (c :: w) from rfl,
            show __eo_mk_apply (.UOp .str_concat) (.String (c :: w)) = .Apply (.UOp .str_concat) (.String (c :: w)) from rfl,
            mk_apply (by simp) (chain_ne listOp _)]
          rfl
        | node n =>
          have hn := htail n (packedNode (by rw [hp]; simp))
          have hStr : __eo_is_str n.toEo = .Boolean false := by
            generalize he : n.toEo = x
            cases x <;> first | rfl | exact False.elim (hn.2 _ he)
          change __eo_ite (__eo_is_str n.toEo) _ _ =
            eoApp2 .str_concat (Node.const (.string [c])).toEo (stringParts (.node n :: ps))
          rw [hStr, eo_ite_false, wordEo]
          rfl

private theorem prependAppend (x y : List Nat) (ps : List Part) :
    prependWord x (prependWord y ps) = prependWord (x ++ y) ps := by
  cases x with
  | nil => rfl
  | cons c x =>
    cases y with
    | nil => rw [List.append_nil]; rfl
    | cons d y =>
      cases ps with
      | nil => rfl
      | cons p ps => cases p <;> simp [prependWord, List.cons_append, List.append_assoc]

private theorem packWord (w : List Nat) : pack (w.map Atom.char) = prependWord w [] := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change prependWord [c] (pack (cs.map Atom.char)) = _
    rw [ih, prependAppend]
    rfl

private theorem collectWord (w : List Nat) (hw : w ≠ []) :
    __eo_list_singleton_elim (.UOp .str_concat) (__str_collect (ofWord w)) = .String w := by
  have hc := collectString (s := w.map Atom.char) (by
    intro n hn
    obtain ⟨c, _, he⟩ := List.mem_map.mp hn
    cases he)
  have hWord : strList (w.map Atom.char) = ofWord w := by
    change strChain ((w.map Atom.char).map Atom.term) = strChain (w.map fun c => .String [c])
    rw [List.map_map]
    rfl
  rw [hWord] at hc
  rw [hc, packWord]
  cases w with
  | nil => contradiction
  | cons c cs =>
    change __eo_list_singleton_elim (.UOp .str_concat)
      (strChain [(Node.const (.string (c :: cs))).toEo]) = _
    rw [wordEo, __eo_list_singleton_elim, is_list listOp, requires_true]
    rfl

private theorem finishWord (w : List Nat) (hw : w ≠ []) (tail : Term) (ps : List Part) (hn : tail ≠ .Stuck)
    (hHead : ∀ a b, tail ≠ eoApp2 .re_concat (eoApp1 .str_to_re a) b)
    (hTail : __re_unflatten (.Boolean true) tail = regexParts ps) :
    __re_unflatten_str (ofWord w) tail = regexParts (.word w :: ps) := by
  rw [__re_unflatten_str.eq_4 _ _ (word_ne _) hn hHead, collectWord w hw, hTail,
    show __eo_mk_apply (.UOp .str_to_re) (.String w) = (literal w).toEo by rw [literalEo]; rfl,
    show __eo_mk_apply (.UOp .re_concat) (literal w).toEo = .Apply (.UOp .re_concat) (literal w).toEo by
      rw [literalEo]; rfl,
    mk_apply (by simp) (chain_ne regexOp ((ps.map fun p => p.regex.toEo)))]
  rfl

private theorem otherEo {p : Token} {n : Node} (h : p.atom = .opaque n) :
    tokenEo p = n.toEo ∧ (∀ s, tokenEo p ≠ eoApp1 .str_to_re s) ∧
      __re_unflatten (.Boolean false) (tokenEo p) = tokenEo p := by
  cases p with
  | char => cases h
  | anyChar =>
    cases h
    refine ⟨?_, by simp [tokenEo, eoApp1], ?_⟩
    · change tokenEo .anyChar = (Node.app (.kind .REGEXP_ALLCHAR) #[]).toEo
      rw [toEo_app]; rfl
    · apply __re_unflatten.eq_8 <;> simp [tokenEo]
  | range lo hi =>
    cases h
    refine ⟨?_, by simp [tokenEo, eoApp1, eoApp2], ?_⟩
    · rw [show (mkNode .REGEXP_RANGE #[.const (.string [lo]), .const (.string [hi])]).toEo = _ from
        toEo_k2 (op := .re_range) rfl _ _, wordEo, wordEo]
      rfl
    · apply __re_unflatten.eq_8 <;> simp [tokenEo, eoApp2]

private theorem unflattenOther {p : Token} {n : Node} {rs : List Term} {ps : List Part}
    (hp : p.atom = .opaque n) (h : __re_unflatten (.Boolean true) (reChain rs) = regexParts ps) :
    __re_unflatten (.Boolean true) (reChain (tokenEo p :: rs)) = regexParts (.node n :: ps) := by
  obtain ⟨he, hn, hf⟩ := otherEo hp
  change __re_unflatten (.Boolean true) (.Apply (.Apply (.UOp .re_concat) (tokenEo p)) (reChain rs)) = _
  have ht : n.toEo ≠ .Stuck := by
    rw [← he]
    cases p <;> simp [tokenEo, eoApp1, eoApp2]
  rw [__re_unflatten.eq_3 _ _ hn, hf, h, he, mk_apply (by simp) ht, mk_apply (by simp) (chain_ne regexOp _)]
  rfl

private theorem unflattenFixedWith (rs : List Token) (tail : List Term) (ps : List Part)
    (hTail : __re_unflatten (.Boolean true) (reChain tail) = regexParts ps)
    (hWord : ∀ w, w ≠ [] → __re_unflatten_str (ofWord w) (reChain tail) = regexParts (.word w :: ps)) :
    __re_unflatten (.Boolean true) (reChain (rs.map tokenEo ++ tail)) = regexParts (pack (rs.map Token.atom) ++ ps) ∧
    ∀ w, w ≠ [] → __re_unflatten_str (ofWord w) (reChain (rs.map tokenEo ++ tail)) =
      regexParts (prependWord w (pack (rs.map Token.atom)) ++ ps) := by
  induction rs with
  | nil =>
    refine ⟨hTail, fun w hw => ?_⟩
    cases w with
    | nil => contradiction
    | cons c cs => exact hWord (c :: cs) hw
  | cons p rs ih =>
    let rest := reChain (rs.map tokenEo ++ tail)
    have other (n : Node) (hp : p.atom = .opaque n) :
        __re_unflatten (.Boolean true) (reChain ((p :: rs).map tokenEo ++ tail)) =
          regexParts (pack ((p :: rs).map Token.atom) ++ ps) ∧
        ∀ w, w ≠ [] → __re_unflatten_str (ofWord w) (reChain ((p :: rs).map tokenEo ++ tail)) =
          regexParts (prependWord w (pack ((p :: rs).map Token.atom)) ++ ps) := by
      have h := unflattenOther hp ih.1
      simp only [List.map_cons, hp, pack]
      refine ⟨h, fun w hw => ?_⟩
      cases w with
      | nil => contradiction
      | cons c cs =>
        refine finishWord _ hw _ _ (chain_ne regexOp _) (fun a b he => ?_) h
        have hh : eoApp2 .re_concat (tokenEo p) rest = eoApp2 .re_concat (eoApp1 .str_to_re a) b := he
        simp only [eoApp2, Term.Apply.injEq, true_and] at hh
        exact (otherEo hp).2.1 a hh.1
    cases p with
    | anyChar => exact other _ rfl
    | range lo hi => exact other _ rfl
    | char c =>
      have hIntro : __eo_list_singleton_intro (.UOp .str_concat) (.String [c]) = ofWord [c] := rfl
      constructor
      · change __re_unflatten (.Boolean true)
          ((Term.Apply (.UOp .re_concat) (eoApp1 .str_to_re (.String [c]))).Apply rest) = _
        rw [eoApp1, __re_unflatten.eq_2, hIntro]
        exact ih.2 [c] (by simp)
      · intro w hw
        change __re_unflatten_str (ofWord w)
          ((Term.Apply (.UOp .re_concat) (eoApp1 .str_to_re (.String [c]))).Apply rest) = _
        have hAppend : __eo_list_concat (.UOp .str_concat) (ofWord w) (ofWord [c]) = ofWord (w ++ [c]) := by
          unfold ofWord
          rw [appendChains, List.map_append]
        rw [eoApp1, __re_unflatten_str.eq_3 _ _ _ (word_ne _), hIntro, hAppend, ih.2 _ (by simp)]
        change regexParts (prependWord (w ++ [c]) (pack (rs.map Token.atom)) ++ ps) =
          regexParts (prependWord w (prependWord [c] (pack (rs.map Token.atom))) ++ ps)
        rw [prependAppend]

private theorem unflattenRegex (rs : List Token) :
    __re_unflatten (.Boolean true) (reList rs) = regexParts (pack (rs.map Token.atom)) := by
  have h : __re_unflatten (.Boolean true) eps = regexParts [] := __re_unflatten.eq_4 eps regexOp.ne (by simp) (by simp)
  have hWord (w : List Nat) (hw : w ≠ []) : __re_unflatten_str (ofWord w) eps = regexParts [.word w] := by
    exact finishWord w hw eps [] regexOp.ne (by simp [eoApp1, eoApp2]) h
  simpa only [List.append_nil] using (unflattenFixedWith rs [] [] h hWord).1

private theorem joinString (xs : List Node) (ht : (join .STRING_CONCAT (.const (.string [])) xs).smtType = .Seq .Char) :
    __eo_list_singleton_elim (.UOp .str_concat) (strChain (xs.map Node.toEo)) =
      (join .STRING_CONCAT (.const (.string [])) xs).toEo := by
  rw [__eo_list_singleton_elim, is_list listOp, requires_true]
  cases xs with
  | nil => exact (wordEo []).symm
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change strChain ((x :: y :: ys).map Node.toEo) =
        (Node.app (.kind .STRING_CONCAT) (x :: y :: ys).toArray).toEo
      have h := (toEo_chain (k := .STRING_CONCAT) (op := .str_concat) (nil := .typed) (e := empty)
        (R := fun t => termTy t = .Seq .Char) rfl
        (fun t ht => by rw [Nil.eval, typedNil_eq, ht]; rfl)
        (fun a b hab => by rw [termTy_str_concat] at hab; exact StrSplitProof.seq_op_2_char hab)
        (cs := (x :: y :: ys).toArray) (by simp) ht).1
      simpa using h.symm

private theorem joinRegex (xs : List Node) :
    __eo_list_singleton_elim (.UOp .re_concat) (reChain (xs.map Node.toEo)) =
      (join .REGEXP_CONCAT (literal []) xs).toEo := by
  rw [__eo_list_singleton_elim, is_list regexOp, requires_true]
  cases xs with
  | nil => exact (literalEo []).symm
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change reChain ((x :: y :: ys).map Node.toEo) =
        (Node.app (.kind .REGEXP_CONCAT) (x :: y :: ys).toArray).toEo
      have h := (toEo_chain_const (k := .REGEXP_CONCAT) (op := .re_concat) (e := eps) rfl
        (cs := (x :: y :: ys).toArray) (by simp))
      simpa using h.symm

private theorem regexResultNe (b : List Token) : (regexResult b).toEo ≠ .Stuck := by
  have hNodes : ∀ n ∈ regexNodes b, n.toEo ≠ .Stuck := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    cases p with
    | word w => change (literal w).toEo ≠ .Stuck; simp [literalEo, eoApp1]
    | node n =>
      obtain ⟨p, _, he⟩ := List.mem_map.mp (packedNode hp)
      change n.toEo ≠ .Stuck
      rw [← (otherEo he).1]
      cases p <;> simp [tokenEo, eoApp1, eoApp2]
  unfold regexResult
  cases he : regexNodes b with
  | nil => change (literal []).toEo ≠ .Stuck; simp [literalEo, eoApp1]
  | cons x xs =>
    cases xs with
    | nil => exact hNodes x (by rw [he]; simp)
    | cons y ys =>
      have h := joinRegex (x :: y :: ys)
      rw [__eo_list_singleton_elim, is_list regexOp, requires_true] at h
      have heo : reChain ((x :: y :: ys).map Node.toEo) = (join .REGEXP_CONCAT (literal []) (x :: y :: ys)).toEo := h
      rw [← heo]
      exact chain_ne regexOp _

private def piecesParts : Pieces → List Part
  | .fixed r => pack (r.map Token.atom)
  | .star p b q => pack (p.map Token.atom) ++ .node (mkNode .REGEXP_STAR #[regexResult b]) :: piecesParts q
  | .union p a b q => pack (p.map Token.atom) ++ .node (unionNode a b) :: piecesParts q

private theorem piecesNodes (r : Pieces) : r.nodes = (piecesParts r).map Part.regex := by
  induction r with
  | fixed p => rfl
  | star p b q ih => simp [Pieces.nodes, piecesParts, regexNodes, Part.regex, List.map_append, ih]
  | union p a b q ih => simp [Pieces.nodes, piecesParts, regexNodes, Part.regex, List.map_append, ih]

private theorem piecesJoin (r : Pieces) : r.regex = join .REGEXP_CONCAT (literal []) ((piecesParts r).map Part.regex) := by
  rw [Pieces.regex, piecesNodes]

private theorem unflattenResult (b : List Token) :
    __eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (reList b)) = (regexResult b).toEo := by
  have h := joinRegex (regexNodes b)
  have hChain : reChain ((regexNodes b).map Node.toEo) = regexParts (pack (b.map Token.atom)) := by
    change reChain (((pack (b.map Token.atom)).map Part.regex).map Node.toEo) = _
    rw [List.map_map]; rfl
  rw [hChain, ← unflattenRegex b] at h
  exact h

private abbrev unionChain := AciProof.chain .re_union reNone

private theorem unionChainNe (xs : List Term) : unionChain xs ≠ .Stuck := by
  cases xs <;> simp [AciProof.chain, eoRightAssocNil, eoApp2]

private theorem unflattenAlternatives (r : Alternatives) :
    __re_unflatten (.Boolean false) (alternativesTerm r) = unionChain (r.nodes.map Node.toEo) := by
  induction r with
  | last p =>
    change __re_unflatten (.Boolean false) ((Term.Apply (.UOp .re_union) (reList p)).Apply reNone) = _
    rw [__re_unflatten.eq_7, unflattenResult, __re_unflatten.eq_8 _ (by simp) (by simp) (by simp) (by simp)]
    exact mkBinary .re_union (regexResultNe p) (by simp)
  | next p q ih =>
    change __re_unflatten (.Boolean false) ((Term.Apply (.UOp .re_union) (reList p)).Apply (alternativesTerm q)) = _
    rw [__re_unflatten.eq_7, unflattenResult, ih, mkBinary .re_union (regexResultNe p) (unionChainNe _)]
    rfl

private theorem unionNodeEo (a : List Token) (b : Alternatives) :
    (unionNode a b).toEo = unionChain ((Alternatives.next a b).nodes.map Node.toEo) := by
  have hs : 2 ≤ (regexResult a :: b.nodes).toArray.size := by cases b <;> simp [Alternatives.nodes]
  have he := toEo_chain_const (k := .REGEXP_UNION) (op := .re_union) (e := reNone) rfl hs
  change (Node.app (.kind .REGEXP_UNION) (regexResult a :: b.nodes).toArray).toEo =
    unionChain ((regexResult a :: b.nodes).map Node.toEo)
  simpa only [List.toList_toArray] using he

private theorem unflattenCompoundWith (p : List Token) {a : Term} {n : Node} {ts : List Term} {ps : List Part}
    (hA : ∀ s, a ≠ eoApp1 .str_to_re s) (hE : __re_unflatten (.Boolean false) a = n.toEo)
    (hn : n.toEo ≠ .Stuck) (ht : __re_unflatten (.Boolean true) (reChain ts) = regexParts ps) :
    __re_unflatten (.Boolean true) (reChain (p.map tokenEo ++ a :: ts)) =
      regexParts (pack (p.map Token.atom) ++ .node n :: ps) := by
  have hTail : __re_unflatten (.Boolean true) (reChain (a :: ts)) = regexParts (.node n :: ps) := by
    change __re_unflatten (.Boolean true) ((Term.Apply (.UOp .re_concat) a).Apply (reChain ts)) = _
    rw [__re_unflatten.eq_3 _ _ hA, hE, ht, mkBinary .re_concat hn (chain_ne regexOp _)]
    rfl
  have hWord (w : List Nat) (hw : w ≠ []) :
      __re_unflatten_str (ofWord w) (reChain (a :: ts)) = regexParts (.word w :: .node n :: ps) := by
    apply finishWord w hw _ _ (chain_ne regexOp _) _ hTail
    intro s c he
    change eoApp2 .re_concat a (reChain ts) = eoApp2 .re_concat (eoApp1 .str_to_re s) c at he
    simp only [eoApp2, Term.Apply.injEq, true_and] at he
    exact hA s he.1
  exact (unflattenFixedWith p _ _ hTail hWord).1

private theorem unflattenPieces (r : Pieces) :
    __re_unflatten (.Boolean true) (rePieces r) = regexParts (piecesParts r) := by
  induction r with
  | fixed r => exact unflattenRegex r
  | star p b q ih =>
    let star := mkNode .REGEXP_STAR #[regexResult b]
    have he : star.toEo = starTerm (regexResult b).toEo := toEo_k1 rfl _
    have hn : star.toEo ≠ .Stuck := by rw [he]; simp
    have hStar : __re_unflatten (.Boolean false) (starTerm (reList b)) = star.toEo := by
      rw [__re_unflatten.eq_5, unflattenResult, he, mk_apply (by simp) (regexResultNe b)]
    exact unflattenCompoundWith p (by simp [eoApp1]) hStar hn ih
  | union p a b q ih =>
    have hUnion := (unflattenAlternatives (.next a b)).trans (unionNodeEo a b).symm
    have hn : (unionNode a b).toEo ≠ .Stuck := by rw [unionNodeEo]; exact unionChainNe _
    exact unflattenCompoundWith p (by simp [alternativesTerm, eoApp2, eoApp1]) hUnion hn ih

private theorem membershipTypes {s r : Term} (h : termTy (membership s r) ≠ .None) :
    termTy s = .Seq .Char ∧ termTy r = .RegLan := by
  change termTy (.Apply (.Apply (.UOp .str_in_re) s) r) ≠ .None at h
  rw [termTy_str_in_re] at h
  constructor
  · by_contra ht
    exact h (by simp [native_ite, native_Teq, ht])
  · by_contra ht
    exact h (by simp [native_ite, native_Teq, ht])

private theorem termNotStuck {t : Term} (h : termTy t ≠ .None) : t ≠ .Stuck := by
  intro he
  exact h (he ▸ termTy_stuck)

private theorem mkMembership {s r : Term} (hs : termTy s = .Seq .Char) (hr : termTy r = .RegLan) :
    __eo_mk_apply (__eo_mk_apply (.UOp .str_in_re) s) r = membership s r := by
  have hs' := termNotStuck (t := s) (by rw [hs]; simp)
  have hr' := termNotStuck (t := r) (by rw [hr]; simp)
  rw [mk_apply (by simp) hs', mk_apply (by simp) hr']
  rfl

private theorem resultPiecesSound (s : List Atom) (r : Pieces)
    (hg : ∀ a ∈ s, a.Good) (ht : (ReSigma.membership (stringResult s) r.regex).smtType ≠ .None) :
    __eo_mk_apply (__eo_mk_apply (.UOp .str_in_re)
      (__eo_list_singleton_elim (.UOp .str_concat) (__str_collect (strList s))))
      (__eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (rePieces r))) =
        (ReSigma.membership (stringResult s) r.regex).toEo := by
  let x := stringResult s
  have he : (ReSigma.membership x r.regex).toEo = membership x.toEo r.regex.toEo := toEo_k2 rfl _ _
  change termTy (ReSigma.membership x r.regex).toEo ≠ .None at ht
  rw [he] at ht
  obtain ⟨hx, hRe⟩ := membershipTypes ht
  have hStr := joinString ((pack s).map Part.string) hx
  have hRegex := joinRegex ((piecesParts r).map Part.regex)
  rw [← piecesJoin r] at hRegex
  simp only [List.map_map, Function.comp_def] at hStr hRegex
  rw [collectString (fun n hn => hg (.opaque n) hn), unflattenPieces, hStr, hRegex]
  exact (mkMembership hx hRe).trans he.symm

private theorem eqFalseMembership (s r : Term) :
    __eo_eq (membership s r) (.Boolean false) = .Boolean false := by
  rw [eo_eq (by simp [eoApp2]) (by simp), decide_eq_false (by simp [eoApp2])]

private theorem rollback (starred : Bool) (r : List Token) :
    __eo_and (.Boolean starred) (__eo_not (__eo_eq (reList r) eps)) = .Boolean (starred && !r.isEmpty) := by
  cases r with
  | nil => rw [show reList [] = eps from rfl, eo_eq_self regexOp.ne]; cases starred <;> rfl
  | cons p ps =>
    rw [eo_eq (chain_ne regexOp _) regexOp.ne, decide_eq_false (show eps ≠ reList (p :: ps) by
      change eps ≠ (Term.Apply (.UOp .re_concat) (tokenEo p)).Apply (reList ps)
      simp)]
    rfl

private theorem falseEo : mkFalse.toEo = .Boolean false := by
  change (Node.const (.boolean false)).toEo = _
  rw [toEo, Const.toEo]

private def finish (t : Term) : Term :=
  __eo_ite (__eo_eq t (.Boolean false)) (.Boolean false)
    (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re)
      (__eo_list_singleton_elim (.UOp .str_concat) (__str_collect (__str_membership_str t))))
      (__eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (__str_membership_re t))))

private def afterSuffix (starred : Bool) (s r first : Term) : Term :=
  let rest := __str_membership_re first
  let back := __eo_and (.Boolean starred) (__eo_not (__eo_eq rest eps))
  let remaining := __eo_list_rev (.UOp .str_concat) (__eo_ite back s (__str_membership_str first))
  let regex := __re_rev_map_rev (__re_flatten (.Boolean true) (__eo_ite back r rest)) eps
  __eo_ite (__eo_eq first (.Boolean false)) (.Boolean false) (finish (__str_re_consume_rec remaining regex remaining))

private theorem afterSuffixSound (starred : Bool) (s : List Atom) (r : List Token) (hg : ∀ a ∈ s, a.Good) :
    afterSuffix starred (strList s.reverse) (reList r.reverse) (consumed (consume s.reverse r.reverse)) =
      finish (consumed (consumeEnds starred s r)) := by
  unfold consumeEnds
  cases h : consume s.reverse r.reverse with
  | none => rfl
  | some p =>
    obtain ⟨ss, rs⟩ := p
    have hS : __str_membership_str (consumed (some (ss, rs))) = strList ss := rfl
    have hR : __str_membership_re (consumed (some (ss, rs))) = reList rs := rfl
    have hF : __eo_eq (consumed (some (ss, rs))) (.Boolean false) = .Boolean false := eqFalseMembership _ _
    rw [afterSuffix, hS, hR, hF, eo_ite_false, rollback]
    cases hBack : starred && !rs.isEmpty with
    | false =>
      have hs : ∀ a ∈ ss.reverse, a.Good := fun a ha =>
        hg a (List.mem_reverse.mp ((consumeSubset h).subset (List.mem_reverse.mp ha)))
      simp only [eo_ite_false, hBack, Bool.false_eq_true, ite_false]
      rw [revAtoms, flatReList, revRegex, consumeSound _ _ _ hs]
    | true =>
      simp only [eo_ite_true, hBack, ite_true]
      rw [revAtoms, flatReList, revRegex, List.reverse_reverse, List.reverse_reverse, consumeSound _ _ _ hg]

private theorem consumeEndsGood {starred : Bool} {s s' : List Atom} {r r' : List Token}
    (h : consumeEnds starred s r = some (s', r')) (hg : ∀ a ∈ s, a.Good) : ∀ a ∈ s', a.Good := by
  intro a ha
  unfold consumeEnds at h
  split at h
  · cases h
  · rename_i ss rs hSuffix
    split at h
    · exact hg a ((consumeSubset h).subset ha)
    · exact hg a (List.mem_reverse.mp ((consumeSubset hSuffix).subset (List.mem_reverse.mp ((consumeSubset h).subset ha))))

private theorem finishSound (s : List Atom) (r : List Token) (hg : ∀ a ∈ s, a.Good)
    (ht : (result s r).smtType ≠ .None) : finish (consumed (some (s, r))) = (result s r).toEo := by
  have hF : __eo_eq (consumed (some (s, r))) (.Boolean false) = .Boolean false := eqFalseMembership _ _
  rw [finish, hF, eo_ite_false]
  exact resultPiecesSound s (.fixed r) hg ht

private theorem runSound {x r : Term} {ss : List Atom} {rs : List Token} (hx : x ≠ .Stuck) (hr : r ≠ .Stuck)
    (hn : ∀ body, r ≠ eoApp1 .re_mult body)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) x) = strList ss)
    (hR : __re_flatten (.Boolean true) r = reList rs) (hg : ∀ a ∈ ss, a.Good) (ht : (run ss rs).smtType ≠ .None) :
    __str_re_consume x r = (run ss rs).toEo := by
  have hRev : ∀ a ∈ ss.reverse, a.Good := fun a ha => hg a (List.mem_reverse.mp ha)
  rw [__str_re_consume.eq_4 _ _ hx hr hn, hf, hR, revAtoms, revRegex, consumeSound _ _ _ hRev]
  change afterSuffix false (strList ss.reverse) (reList rs.reverse) (consumed (consume ss.reverse rs.reverse)) = _
  rw [afterSuffixSound false _ _ hg]
  unfold run at ht ⊢
  cases he : consumeEnds false ss rs with
  | none => exact falseEo.symm
  | some p =>
    obtain ⟨s, r⟩ := p
    exact finishSound s r (consumeEndsGood he hg) (by simpa only [he] using ht)

private def restoreStar (body t : Term) : Term :=
  __eo_ite (__eo_eq t (.Boolean false)) (.Boolean false)
    (__eo_requires (__str_membership_re t) eps
      (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re) (__str_membership_str t)) (.Apply (.UOp .re_mult) body)))

private theorem restoreStarSound {body : Term} {star : Node} {s : List Atom}
    (hStar : star.toEo = .Apply (.UOp .re_mult) body) (hg : ∀ a ∈ s, a.Good)
    (ht : (ReSigma.membership (stringResult s) star).smtType ≠ .None) :
    restoreStar body (finish (consumed (some (s, [])))) = (ReSigma.membership (stringResult s) star).toEo := by
  have he : (ReSigma.membership (stringResult s) star).toEo = membership (stringResult s).toEo star.toEo :=
    toEo_k2 rfl _ _
  change termTy (ReSigma.membership (stringResult s) star).toEo ≠ .None at ht
  rw [he] at ht
  obtain ⟨hs, hr⟩ := membershipTypes ht
  have hEps : (result s []).toEo = membership (stringResult s).toEo eps := by
    rw [show (result s []).toEo = membership (stringResult s).toEo (literal []).toEo from toEo_k2 rfl _ _, literalEo]
    rfl
  have hTyped : (result s []).smtType ≠ .None := by
    change termTy (result s []).toEo ≠ .None
    rw [hEps]
    change termTy (.Apply (.Apply (.UOp .str_in_re) (stringResult s).toEo) eps) ≠ .None
    rw [termTy_str_in_re, hs, show termTy eps = .RegLan from rfl]
    simp [native_ite, native_Teq]
  rw [finishSound s [] hg hTyped, hEps, restoreStar, eqFalseMembership, eo_ite_false]
  change __eo_requires eps eps
    (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re) (stringResult s).toEo) (.Apply (.UOp .re_mult) body)) = _
  rw [requires_self regexOp.ne, ← hStar, mkMembership hs hr, he]

private theorem runStarSound {x body : Term} {star m : Node} {ss : List Atom} {rs : List Token}
    (hx : x ≠ .Stuck) (hStar : star.toEo = .Apply (.UOp .re_mult) body)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) x) = strList ss)
    (hR : __re_flatten (.Boolean true) body = reList rs) (hg : ∀ a ∈ ss, a.Good)
    (hr : runStar star ss rs = some m) (ht : m.smtType ≠ .None) :
    __str_re_consume x star.toEo = m.toEo := by
  have hRev : ∀ a ∈ ss.reverse, a.Good := fun a ha => hg a (List.mem_reverse.mp ha)
  rw [hStar, __str_re_consume.eq_3 _ _ hx, hf, hR, revAtoms, revRegex, consumeSound _ _ _ hRev]
  change restoreStar body (afterSuffix true (strList ss.reverse) (reList rs.reverse)
    (consumed (consume ss.reverse rs.reverse))) = _
  rw [afterSuffixSound true _ _ hg]
  unfold runStar at hr
  cases he : consumeEnds true ss rs with
  | none =>
    simp only [he, Option.some.injEq] at hr
    subst m
    exact falseEo.symm
  | some p =>
    obtain ⟨s, r⟩ := p
    cases r with
    | nil =>
      simp only [he, Option.some.injEq] at hr
      subst m
      exact restoreStarSound hStar (consumeEndsGood he hg) ht
    | cons a r => simp [he] at hr

private theorem keepSuffix {r : Term} (hn : r ≠ .Stuck) :
    __eo_and (.Boolean false) (__eo_not (__eo_eq r eps)) = .Boolean false := by
  rw [eo_eq hn regexOp.ne]
  cases decide (eps = r) <;> rfl

private theorem consumePassSound (s : List Atom) (r : Pieces) {out : Pass}
    (h : consumePass s r = some out) (hg : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (rePieces r) (strList s) = pieceConsumed out ∧ PassGood out := by
  unfold consumePass at h
  cases he : consumePieces s s r (4 * (s.length + r.width + 1)) with
  | none => simp [he] at h
  | some p =>
    obtain ⟨pass, rest⟩ := p
    have ho : pass = out := by simpa [he] using h
    subst out
    exact consumePiecesSound s s r _ he hg

private theorem afterPiecesSound (s : List Atom) (r : Pieces) {out : Pass}
    (h : consumeBoth s r = some out) (hg : ∀ a ∈ s, a.Good) :
    afterSuffix false (strList s.reverse) (rePieces r.reverse)
      (__str_re_consume_rec (strList s.reverse) (rePieces r.reverse) (strList s.reverse)) =
        finish (pieceConsumed out) ∧ PassGood out := by
  have hs : ∀ a ∈ s.reverse, a.Good := fun a ha => hg a (List.mem_reverse.mp ha)
  cases he : consumePass s.reverse r.reverse with
  | none => simp [consumeBoth, he] at h
  | some suffix =>
    obtain ⟨hf, hg'⟩ := consumePassSound _ _ he hs
    rw [hf]
    cases suffix with
    | none =>
      have ho : (none : Pass) = out := by simpa [consumeBoth, he] using h
      subst out
      exact ⟨rfl, trivial⟩
    | some p =>
      obtain ⟨ss, rs⟩ := p
      have hLast : consumePass ss.reverse rs.reverse = some out := by simpa [consumeBoth, he] using h
      have hS : __str_membership_str (pieceConsumed (some (ss, rs))) = strList ss := rfl
      have hR : __str_membership_re (pieceConsumed (some (ss, rs))) = rePieces rs := rfl
      have hF : __eo_eq (pieceConsumed (some (ss, rs))) (.Boolean false) = .Boolean false := eqFalseMembership _ _
      have hN := consumePassSound _ _ hLast (fun a ha => hg' a (List.mem_reverse.mp ha))
      rw [afterSuffix, hS, hR, hF, keepSuffix (chain_ne regexOp _)]
      simp only [eo_ite_false]
      rw [revAtoms, flatPieces, revPieces, hN.1]
      exact ⟨rfl, hN.2⟩

private theorem runConcatSound {x r : Term} {s : List Atom} {rs : Pieces} {m : Node}
    (hx : x ≠ .Stuck) (hr : r ≠ .Stuck) (hn : ∀ body, r ≠ eoApp1 .re_mult body)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) x) = strList s)
    (hR : __re_flatten (.Boolean true) r = rePieces rs) (hg : ∀ a ∈ s, a.Good)
    (hm : runConcat s rs = some m) (ht : m.smtType ≠ .None) : __str_re_consume x r = m.toEo := by
  rw [__str_re_consume.eq_4 _ _ hx hr hn, hf, hR, revAtoms, revPieces]
  change afterSuffix false (strList s.reverse) (rePieces rs.reverse)
    (__str_re_consume_rec (strList s.reverse) (rePieces rs.reverse) (strList s.reverse)) = _
  cases he : consumeBoth s rs with
  | none => simp [runConcat, he] at hm
  | some out =>
    obtain ⟨hOut, hGood⟩ := afterPiecesSound s rs he hg
    rw [hOut]
    cases out with
    | none =>
      have hm' : mkFalse = m := by simpa [runConcat, he] using hm
      subst m
      exact falseEo.symm
    | some p =>
      obtain ⟨ss, rs⟩ := p
      have hm' : ReSigma.membership (stringResult ss) rs.regex = m := by simpa [runConcat, he] using hm
      subst m
      have hF : __eo_eq (pieceConsumed (some (ss, rs))) (.Boolean false) = .Boolean false := eqFalseMembership _ _
      rw [finish, hF, eo_ite_false]
      exact resultPiecesSound ss rs hGood ht

private theorem rhsSound {r m : Node} {x : Term} {regex : Regex} {s : List Atom} {p : Pattern}
    (hx : x ≠ .Stuck) (hD : decode? r = some regex) (hP : pattern? r regex = some p)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) x) = strList s)
    (hg : ∀ a ∈ s, a.Good) (hr : rhs? s p = some (some m)) (ht : m.smtType ≠ .None) :
    __str_re_consume x r.toEo = m.toEo := by
  unfold pattern? at hP
  split at hP
  · rename_i body
    cases he : tokensInto? body [] with
    | none => simp [he] at hP
    | some rs =>
      have hp : Pattern.starred r rs = p := by simpa [he] using hP
      subst p
      have hStar : r.toEo = .Apply (.UOp .re_mult) (encode body) := by rw [decodeEo hD]; rfl
      exact runStarSound hx hStar hf (flatTokens he).1 hg (Option.some.inj hr) ht
  ·
    cases he : piecesInto? regex (.fixed []) with
    | none => simp [he] at hP
    | some rs =>
      have hp : Pattern.ofPieces rs = p := by simpa [he] using hP
      subst p
      obtain ⟨ps, hps, hR⟩ := piecesIntoSound he
      have hFlat : __re_flatten (.Boolean true) (encode regex) = rePieces rs := by
        have h : piecesTerms rs = ps := by simpa only [piecesTerms, List.map_nil, List.append_nil] using hps
        exact hR.1.trans (congrArg reChain h.symm)
      have hn : ∀ b, encode regex ≠ eoApp1 .re_mult b := by
        intro b
        cases regex <;> simp_all [encode, eoApp1, eoApp2]
      rw [decodeEo hD]
      cases rs with
      | fixed r =>
        have hm : run s r = m := Option.some.inj (Option.some.inj hr)
        subst m
        exact runSound hx (encode_ne _) hn hf hFlat hg ht
      | star | union =>
        exact runConcatSound hx (encode_ne _) hn hf hFlat hg (by simpa [rhs?, Pattern.ofPieces] using hr) ht

private theorem eval [LogosFacts] {n m : Node} (h : Ok n m) (hm : m.smtType ≠ .None) :
    __eo_prog_str_in_re_consume (eqFormula n m) = eqFormula n m := by
  obtain ⟨input, hi, hr, _ht⟩ := h
  unfold input? at hi
  split at hi
  · rename_i s r
    cases hs : atoms? false s with
    | none => simp [hs] at hi
    | some ss =>
      cases hD : decode? r with
      | none => simp [hs, hD] at hi
      | some regex =>
        cases hP : pattern? r regex with
        | none => simp [hs, hD, hP] at hi
        | some p =>
          have he : (ss, p) = input := by simpa [hs, hD, hP] using hi
          subst input
          obtain ⟨hg, hf⟩ := flattenAtoms hs
          have hS : s.toEo ≠ .Stuck := by
            intro he
            rw [he] at hf
            change Term.Stuck = strList ss at hf
            exact chain_ne listOp _ hf.symm
          let n := ReSigma.membership s r
          have hn : n.toEo = membership s.toEo r.toEo := toEo_k2 rfl _ _
          have hRun := rhsSound hS hD hP hf hg hr hm
          change __eo_prog_str_in_re_consume (eqFormula n m) = eqFormula n m
          simp only [eqFormula, hn, eoApp2]
          rw [__eo_prog_str_in_re_consume.eq_1, hRun, requires_self (termNotStuck hm)]
  · cases hi

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (cmds n m) n m := by
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact (smtTypeF_eq _).symm.trans h.choose_spec.2.2
  have ht := hb
  rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval h (ht.2 ▸ ht.1)) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReConsume
