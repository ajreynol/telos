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

private theorem reAppend (xs ys : List Token) :
    __eo_list_concat (.UOp .re_concat) (reList xs) (reList ys) = reList (xs ++ ys) := by
  rw [__eo_list_concat, get_nil regexOp, get_nil regexOp, eo_eq_self regexOp.ne, requires_true, concat_rec regexOp]
  exact congrArg reChain List.map_append.symm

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

private theorem revRegex (rs : List Token) : __re_rev_map_rev (reList rs) eps = reList rs.reverse := by
  have go (xs acc : List Token) : __re_rev_map_rev (reList xs) (reList acc) = reList (xs.reverse ++ acc) := by
    induction xs generalizing acc with
    | nil =>
      change __re_rev_map_rev (eoApp1 .str_to_re empty) (reList acc) = _
      exact __re_rev_map_rev.eq_2 _ (chain_ne regexOp _)
    | cons x xs ih =>
      have hx : __re_rev_comp (tokenEo x) = tokenEo x := by cases x <;> rfl
      have hn : tokenEo x ≠ .Stuck := by cases x <;> simp [tokenEo, eoApp1, eoApp2]
      change __re_rev_map_rev (.Apply (.Apply (.UOp .re_concat) (tokenEo x)) (reList xs)) (reList acc) = _
      rw [__re_rev_map_rev.eq_3 _ _ _ (chain_ne regexOp _), hx, mk_apply (by simp) hn,
        mk_apply (by simp) (chain_ne regexOp _)]
      change __re_rev_map_rev (reList xs) (reList (x :: acc)) = _
      rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (go rs []).trans (congrArg reList (List.append_nil _))

private theorem splitWord (w : List Nat) (ts : List Token) :
    __re_split_str_to_re (ofWord w) (reList ts) = reList (w.map Token.char ++ ts) := by
  induction w with
  | nil => exact __re_split_str_to_re.eq_4 empty _ (by simp) (by simp) (chain_ne regexOp _)
  | cons c w ih =>
    change __re_split_str_to_re (.Apply (.Apply (.UOp .str_concat) (.String [c])) (ofWord w)) (reList ts) = _
    rw [__re_split_str_to_re.eq_3 _ _ _ (chain_ne regexOp _), ih, mk_apply (by simp) (chain_ne regexOp _)]
    rfl

private def Flat (r : Term) (ps : List Token) : Prop :=
  __re_flatten (.Boolean true) r = reList ps ∧
    ∀ t ts, __re_flatten (.Boolean true) t = reList ts →
      __re_flatten (.Boolean true) (eoApp2 .re_concat r t) = reList (ps ++ ts)

private theorem wordFlat (w : List Nat) (h : (w.length : Int) < 4294967296) :
    Flat (eoApp1 .str_to_re (.String w)) (w.map Token.char) := by
  have hf := flatten w h
  constructor
  · cases w with
    | nil => exact __re_flatten.eq_2
    | cons c cs =>
      rw [eoApp1, __re_flatten.eq_6 _ (by simp), hf]
      exact (splitWord (c :: cs) []).trans (congrArg reList (List.append_nil _))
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

private theorem concatFlat {a b : Term} {xs ys : List Token} (ha : Flat a xs) (hb : Flat b ys) :
    Flat (eoApp2 .re_concat a b) (xs ++ ys) := by
  have hf := ha.2 b ys hb.1
  refine ⟨hf, ?_⟩
  intro t ts ht
  rw [eoApp2, eoApp2, __re_flatten.eq_4, show __re_flatten (.Boolean true) (.Apply (.Apply (.UOp .re_concat) a) b) = _ from hf,
    ht, reAppend]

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

private theorem consumeSound (s : List Atom) (r : List Token) (fuel : List Atom)
    (hs : ∀ a ∈ s, a.Good) :
    __str_re_consume_rec (strList s) (reList r) (strList fuel) = consumed (consume s r) := by
  have hf := chain_ne WordChain.listOp (fuel.map Atom.term)
  induction s generalizing r with
  | nil =>
    cases r with
    | nil =>
      change __str_re_consume_rec empty eps (strList fuel) = membership empty eps
      apply __str_re_consume_rec.eq_14 <;> simp [hf]
    | cons p ps =>
      cases p <;>
        (apply __str_re_consume_rec.eq_14 <;> first | exact hf |
          simp [eoApp1, eoApp2, tokenEo, AciProof.chain, eoRightAssocNil, empty])
  | cons a as ih =>
    cases r with
    | nil =>
      cases a <;>
        (apply __str_re_consume_rec.eq_14 <;> first | exact hf |
          simp [eoApp2, AciProof.chain, eoRightAssocNil, Atom.term, empty])
    | cons p ps =>
      have htail : ∀ a ∈ as, a.Good := fun a ha => hs a (by simp [ha])
      change __str_re_consume_rec (.Apply (.Apply (.UOp .str_concat) a.term) (strList as))
        (.Apply (.Apply (.UOp .re_concat) (tokenEo p)) (reList ps)) (strList fuel) = _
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
            simp [consume, Token.matches, hd, consumed]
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
          · rw [eo_ite_false]; simp [consume, Token.matches, hm, consumed]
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

private theorem unflattenOther {p : Token} {n : Node} {rs : List Token} {ps : List Part}
    (hp : p.atom = .opaque n) (h : __re_unflatten (.Boolean true) (reList rs) = regexParts ps) :
    __re_unflatten (.Boolean true) (reList (p :: rs)) = regexParts (.node n :: ps) := by
  obtain ⟨he, hn, hf⟩ := otherEo hp
  change __re_unflatten (.Boolean true) (.Apply (.Apply (.UOp .re_concat) (tokenEo p)) (reList rs)) = _
  have ht : n.toEo ≠ .Stuck := by
    rw [← he]
    cases p <;> simp [tokenEo, eoApp1, eoApp2]
  rw [__re_unflatten.eq_3 _ _ hn, hf, h, he, mk_apply (by simp) ht, mk_apply (by simp) (chain_ne regexOp _)]
  rfl

private theorem unflattenRegex (rs : List Token) :
    __re_unflatten (.Boolean true) (reList rs) = regexParts (pack (rs.map Token.atom)) ∧
    ∀ w, w ≠ [] → __re_unflatten_str (ofWord w) (reList rs) = regexParts (prependWord w (pack (rs.map Token.atom))) := by
  induction rs with
  | nil =>
    have h : __re_unflatten (.Boolean true) (reList []) = regexParts [] :=
      __re_unflatten.eq_4 eps regexOp.ne (by simp) (by simp)
    refine ⟨h, fun w hw => ?_⟩
    cases w with
    | nil => contradiction
    | cons c cs => exact finishWord _ hw _ [] regexOp.ne (by simp [reList, reChain, AciProof.chain, eoRightAssocNil,
        eoApp1, eoApp2]) h
  | cons p rs ih =>
    have other (n : Node) (hp : p.atom = .opaque n) :
        __re_unflatten (.Boolean true) (reList (p :: rs)) = regexParts (pack ((p :: rs).map Token.atom)) ∧
        ∀ w, w ≠ [] → __re_unflatten_str (ofWord w) (reList (p :: rs)) =
          regexParts (prependWord w (pack ((p :: rs).map Token.atom))) := by
      have h := unflattenOther hp ih.1
      simp only [List.map_cons, hp, pack]
      refine ⟨h, fun w hw => ?_⟩
      cases w with
      | nil => contradiction
      | cons c cs =>
        refine finishWord _ hw _ _ (chain_ne regexOp _) (fun a b he => ?_) h
        have hh : eoApp2 .re_concat (tokenEo p) (reList rs) = eoApp2 .re_concat (eoApp1 .str_to_re a) b := he
        simp only [eoApp2, Term.Apply.injEq, true_and] at hh
        exact (otherEo hp).2.1 a hh.1
    cases p with
    | anyChar => exact other _ rfl
    | range lo hi => exact other _ rfl
    | char c =>
      have hIntro : __eo_list_singleton_intro (.UOp .str_concat) (.String [c]) = ofWord [c] := rfl
      constructor
      · change __re_unflatten (.Boolean true)
          ((Term.Apply (.UOp .re_concat) (eoApp1 .str_to_re (.String [c]))).Apply (reList rs)) = _
        rw [eoApp1, __re_unflatten.eq_2, hIntro]
        exact ih.2 [c] (by simp)
      · intro w hw
        change __re_unflatten_str (ofWord w)
          ((Term.Apply (.UOp .re_concat) (eoApp1 .str_to_re (.String [c]))).Apply (reList rs)) = _
        have hAppend : __eo_list_concat (.UOp .str_concat) (ofWord w) (ofWord [c]) = ofWord (w ++ [c]) := by
          unfold ofWord
          rw [appendChains, List.map_append]
        rw [eoApp1, __re_unflatten_str.eq_3 _ _ _ (word_ne _), hIntro, hAppend, ih.2 _ (by simp)]
        change regexParts (prependWord (w ++ [c]) (pack (rs.map Token.atom))) =
          regexParts (prependWord w (prependWord [c] (pack (rs.map Token.atom))))
        rw [prependAppend]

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

private theorem resultSound (s : List Atom) (r : List Token)
    (hg : ∀ a ∈ s, a.Good) (ht : (result s r).smtType ≠ .None) :
    __eo_mk_apply (__eo_mk_apply (.UOp .str_in_re)
      (__eo_list_singleton_elim (.UOp .str_concat) (__str_collect (strList s))))
      (__eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (reList r))) = (result s r).toEo := by
  let x := join .STRING_CONCAT (.const (.string [])) ((pack s).map Part.string)
  let re := join .REGEXP_CONCAT (literal []) ((pack (r.map Token.atom)).map Part.regex)
  have he : (result s r).toEo = membership x.toEo re.toEo := toEo_k2 rfl _ _
  change termTy (result s r).toEo ≠ .None at ht
  rw [he] at ht
  change termTy (.Apply (.Apply (.UOp .str_in_re) x.toEo) re.toEo) ≠ .None at ht
  rw [termTy_str_in_re] at ht
  have hx : x.smtType = .Seq .Char := by
    change termTy x.toEo = .Seq .Char
    by_contra h
    exact ht (by simp [native_ite, native_Teq, h])
  have hX : x.toEo ≠ .Stuck := by
    intro he
    change termTy x.toEo = _ at hx
    rw [he, termTy_stuck] at hx
    cases hx
  have hRe : re.toEo ≠ .Stuck := by
    intro h
    rw [h, termTy_stuck] at ht
    exact ht (by simp [native_ite, native_Teq])
  have hStr := joinString ((pack s).map Part.string) hx
  have hRegex := joinRegex ((pack (r.map Token.atom)).map Part.regex)
  simp only [List.map_map, Function.comp_def] at hStr hRegex
  rw [collectString (fun n hn => hg (.opaque n) hn), (unflattenRegex r).1, hStr, hRegex,
    mk_apply (by simp) hX, mk_apply (by simp) hRe, he]
  rfl

private theorem eqFalseMembership (s r : Term) :
    __eo_eq (membership s r) (.Boolean false) = .Boolean false := by
  rw [eo_eq (by simp [eoApp2]) (by simp), decide_eq_false (by simp [eoApp2])]

private theorem ignoreRegex (r : List Token) : __eo_and (.Boolean false) (__eo_not (__eo_eq (reList r) eps)) =
    .Boolean false := by
  rw [eo_eq (chain_ne regexOp _) regexOp.ne]
  cases decide (eps = reList r) <;> rfl

private theorem falseEo : mkFalse.toEo = .Boolean false := by
  change (Node.const (.boolean false)).toEo = _
  rw [toEo, Const.toEo]

private theorem runSound {x r : Term} {ss : List Atom} {rs : List Token} (hx : x ≠ .Stuck) (hr : r ≠ .Stuck)
    (hn : ∀ body, r ≠ eoApp1 .re_mult body)
    (hf : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) x) = strList ss)
    (hR : __re_flatten (.Boolean true) r = reList rs) (hg : ∀ a ∈ ss, a.Good) (ht : (run ss rs).smtType ≠ .None) :
    __str_re_consume x r = (run ss rs).toEo := by
  have hRev : ∀ a ∈ ss.reverse, a.Good := fun a ha => hg a (List.mem_reverse.mp ha)
  rw [__str_re_consume.eq_4 _ _ hx hr hn, hf, hR, revAtoms, revRegex, consumeSound _ _ _ hRev]
  cases he : consume ss.reverse rs.reverse with
  | none =>
    rw [run, he, consumed, eo_eq_self (by simp), eo_ite_true, falseEo]
  | some p =>
    obtain ⟨s, re⟩ := p
    have hS : __str_membership_str (consumed (some (s, re))) = strList s := rfl
    have hRe : __str_membership_re (consumed (some (s, re))) = reList re := rfl
    have hRev' : ∀ a ∈ s.reverse, a.Good := fun a ha => hRev a ((consumeSubset he).subset (List.mem_reverse.mp ha))
    rw [hS, hRe, ignoreRegex]
    simp only [eo_ite_false]
    rw [revAtoms, flatReList, revRegex, consumeSound _ _ _ hRev']
    rw [show consumed (some (s, re)) = membership (strList s) (reList re) from rfl,
      eqFalseMembership, eo_ite_false, run, he]
    cases hLast : consume s.reverse re.reverse with
    | none =>
      rw [consumed, eo_eq_self (by simp), eo_ite_true]
      simp only [hLast, falseEo]
    | some q =>
      obtain ⟨s', r'⟩ := q
      have hLastGood : ∀ a ∈ s', a.Good := fun a ha => hRev' a ((consumeSubset hLast).subset ha)
      have hM : (result s' r').smtType ≠ .None := by simpa [run, he, hLast] using ht
      change __eo_ite (__eo_eq (membership (strList s') (reList r')) (.Boolean false)) (.Boolean false)
        (__eo_mk_apply (__eo_mk_apply (.UOp .str_in_re)
          (__eo_list_singleton_elim (.UOp .str_concat) (__str_collect (strList s'))))
          (__eo_list_singleton_elim (.UOp .re_concat) (__re_unflatten (.Boolean true) (reList r')))) = _
      rw [eqFalseMembership, eo_ite_false, resultSound s' r' hLastGood hM]
      simp only [hLast]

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
        cases hT : tokensInto? regex [] with
        | none => simp [hs, hD, hT] at hi
        | some rs =>
          have he : (ss, rs) = input := by simpa [hs, hD, hT] using hi
          subst input
          subst m
          obtain ⟨hg, hf⟩ := flattenAtoms hs
          obtain ⟨ps, hps, hR⟩ := tokensSound hT
          rw [List.append_nil] at hps
          subst rs
          have hnStar : ∀ b, encode regex ≠ eoApp1 .re_mult b := by
            intro b
            cases regex <;> simp_all [encode, eoApp1, eoApp2]
            cases hT
          have hS : s.toEo ≠ .Stuck := by
            intro he
            rw [he] at hf
            change Term.Stuck = strList ss at hf
            exact chain_ne listOp _ hf.symm
          let n := ReSigma.membership s r
          have hn : n.toEo = membership s.toEo (encode regex) := by
            rw [show n.toEo = _ from toEo_k2 (op := .str_in_re) rfl _ _, decodeEo hD]
            rfl
          have hRun := runSound hS (encode_ne _) hnStar hf hR.1 hg hm
          have hM : (run ss ps).toEo ≠ .Stuck := by
            intro he
            change termTy (run ss ps).toEo ≠ .None at hm
            exact hm (he ▸ termTy_stuck)
          change __eo_prog_str_in_re_consume (eqFormula n (run ss ps)) = eqFormula n (run ss ps)
          simp only [eqFormula, hn, eoApp2]
          rw [__eo_prog_str_in_re_consume.eq_1, hRun, requires_self hM]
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
