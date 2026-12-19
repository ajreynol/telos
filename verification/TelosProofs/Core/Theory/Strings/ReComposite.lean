import Telos.Core.Theory.Strings.ReComposite
import TelosProofs.Core.Theory.Strings.ReAtom
import TelosProofs.Core.Theory.Strings.Multiset
import TelosProofs.Core.Theory.Strings.ReNullable

/-! The computed derivatives match the regular expressions used by the CPC checker. -/

open Eo Smtm SmtEval

namespace Telos.ReComposite

open Node Template AciProof ArithRedProof QuantBinderProof WordChain

private def Binary.op : Binary → UserOp
  | .concat => .re_concat
  | .union => .re_union
  | .inter => .re_inter

def encode : Regex → Term
  | .empty => .UOp .re_none
  | .all => .UOp .re_all
  | .allchar => .UOp .re_allchar
  | .word w => eoApp1 .str_to_re (.String w)
  | .range lo hi => eoApp2 .re_range (.String [lo]) (.String [hi])
  | .star a => eoApp1 .re_mult (encode a)
  | .complement a => eoApp1 .re_comp (encode a)
  | .binary k a b => eoApp2 k.op (encode a) (encode b)

@[simp] private theorem op_inj (a b : Binary) : a.op = b.op ↔ a = b := by
  cases a <;> cases b <;> simp [Binary.op]

@[simp] private theorem op_ne_range (k : Binary) : k.op ≠ .re_range := by cases k <;> decide

@[simp] theorem encode_ne (a : Regex) : encode a ≠ .Stuck := by
  cases a <;> simp [encode, eoApp1, eoApp2]

theorem encode_inj {a b : Regex} (h : encode a = encode b) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp [encode, eoApp1, eoApp2, Ne.symm (op_ne_range _)] at h ⊢
  all_goals try (first | exact h | solve_by_elim)
  case binary.binary _ _ _ ihA ihB _ _ _ =>
    have ha := ihA h.1.2
    have hb := ihB h.2
    simp [h.1.1, ha, hb]

private theorem eqEncode (a b : Regex) : __eo_eq (encode a) (encode b) = .Boolean (a == b) := by
  rw [eo_eq (encode_ne a) (encode_ne b)]
  change Term.Boolean (decide (encode b = encode a)) = Term.Boolean (decide (a = b))
  by_cases he : a = b
  · subst b; simp
  · have hn : encode b ≠ encode a := fun hh => he (encode_inj hh).symm
    simp [he, hn]

private theorem binHead {op : Binary} {r : Regex} (h : hasHead op r = true) :
    ∃ a b, r = .binary op a b := by
  cases r <;> simp_all [hasHead, beq_iff_eq]

private theorem noHead {op : Binary} {r : Regex} (h : hasHead op r = false) (a b : Term) :
    encode r ≠ eoApp2 op.op a b := by
  cases r <;> simp_all [encode, eoApp1, eoApp2, hasHead, Ne.symm (op_ne_range op)]

private abbrev chainTerm (op : Binary) (xs : List Regex) : Term :=
  AciProof.chain op.op (encode op.nil) (xs.map encode)

private theorem regexListOp (op : Binary) : ListOp op.op (encode op.nil) := by
  cases op <;> exact ⟨rfl, fun _ _ _ => rfl, encode_ne _, by simp [Binary.nil, encode, eoApp1]⟩

private theorem eoNil (op : Binary) : __eo_nil (.UOp op.op) (.UOp .RegLan) = encode op.nil := by
  cases op <;> rfl

private theorem encodeChain (op : Binary) (xs : List Regex) : encode (chain op xs) = chainTerm op xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change eoApp2 op.op (encode a) (encode (chain op xs)) = _
    rw [ih]
    rfl

private theorem componentsChain {op : Binary} {r : Regex} {xs : List Regex}
    (h : components? op r = some xs) : chain op xs = r := by
  induction r generalizing xs <;> simp only [components?] at h
  all_goals try (split at h <;> simp_all [beq_iff_eq, chain] <;> done)
  rename_i k a b _ ih
  split at h
  next hk =>
    have he : k = op := beq_iff_eq.mp hk
    subst k
    cases hb : components? op b with
    | none => simp [hb] at h
    | some ys =>
      have hs : a :: ys = xs := by simpa [hb] using h
      subst xs
      change Regex.binary op a (chain op ys) = _
      rw [ih hb]
  next => cases h

private theorem encodeFold (op : Binary) (xs : List Regex) (ys : List Regex) :
    encode (xs.foldr (.binary op) (chain op ys)) = chainTerm op (xs ++ ys) := by
  rw [← encodeChain]
  simp [chain, List.foldr_append]

private theorem eraseChain (op : Binary) (xs : List Regex) (r : Regex) :
    __eo_list_erase_rec (chainTerm op xs) (encode r) = chainTerm op (xs.erase r) := by
  let o := regexListOp op
  induction xs with
  | nil => exact __eo_list_erase_rec.eq_4 _ _ o.ne o.notApp (encode_ne r)
  | cons a xs ih =>
    change __eo_list_erase_rec (eoApp2 op.op (encode a) (chainTerm op xs)) (encode r) = _
    unfold eoApp2
    rw [__eo_list_erase_rec.eq_3 _ _ _ _ (encode_ne r), eqEncode, ih, List.erase_cons]
    by_cases h : a == r
    · rw [h, eo_ite_true]
      rfl
    · rw [Bool.eq_false_iff.mpr h, eo_ite_false, ite_eq_right (by simp), mk_apply (by simp) (chain_ne o _)]
      rfl

private theorem findAbsent (op : Binary) (xs : List Term) (r : Term)
    (hr : r ≠ .Stuck) (hl : ∀ x ∈ xs, x ≠ .Stuck) (i : Int) (hi : 0 ≤ i) :
    __eo_is_neg (__eo_list_find_rec (AciProof.chain op.op (encode op.nil) xs) r (.Numeral i)) =
      .Boolean (decide (r ∉ xs)) := by
  let o := regexListOp op
  induction xs generalizing i with
  | nil =>
    change __eo_is_neg (__eo_list_find_rec (encode op.nil) r (.Numeral i)) = _
    rw [__eo_list_find_rec.eq_5 _ _ (.Numeral i) o.ne o.notApp hr (by simp)]
    rfl
  | cons a xs ih =>
    rw [chain_cons, __eo_list_find_rec.eq_4 _ (.Numeral i) _ _ _ hr (by simp), eo_eq (hl a (by simp)) hr]
    by_cases h : r = a
    · rw [decide_eq_true h, eo_ite_true]
      change Term.Boolean (decide (i < 0)) = _
      simp [h, hi]
    · rw [decide_eq_false h, eo_ite_false,
        show __eo_add (.Numeral i) (.Numeral 1) = .Numeral (i + 1) from rfl]
      simpa only [List.mem_cons, h, false_or] using
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (i + 1) (by omega)

private theorem findChain (op : Binary) (xs : List Regex) (r : Regex) :
    __eo_is_neg (__eo_list_find (.UOp op.op) (chainTerm op xs) (encode r)) = .Boolean (!xs.contains r) := by
  rw [__eo_list_find, is_list (regexListOp op), requires_true,
    findAbsent op _ _ (encode_ne r) (by simp) _ (by omega)]
  have he : encode r ∈ xs.map encode ↔ r ∈ xs := by
    rw [List.mem_map]
    exact ⟨fun ⟨_, h, e⟩ => encode_inj e ▸ h, fun h => ⟨r, h, rfl⟩⟩
  simp [he]

private theorem sameChain (op : Binary) {xs ys : List Regex} (h : chainTerm op xs = chainTerm op ys) :
    xs = ys := by
  let o := regexListOp op
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (o.notApp _ _ _ h)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (o.notApp _ _ _ h.symm)
    | cons y ys =>
      change eoApp2 op.op (encode x) (chainTerm op xs) = eoApp2 op.op (encode y) (chainTerm op ys) at h
      simp only [eoApp2, Term.Apply.injEq, true_and] at h
      rw [encode_inj h.1, ih h.2]

private theorem diffChain (op : Binary) (xs ys : List Regex) :
    __eo_list_diff_rec (chainTerm op xs) (chainTerm op ys) = chainTerm op (minus xs ys) := by
  let o := regexListOp op
  induction xs generalizing ys with
  | nil => exact __eo_list_diff_rec.eq_4 _ _ o.ne o.notApp (chain_ne o _)
  | cons a xs ih =>
    change __eo_list_diff_rec (eoApp2 op.op (encode a) (chainTerm op xs)) (chainTerm op ys) = _
    rw [eoApp2, __eo_list_diff_rec.eq_3 _ _ _ _ (chain_ne o _), eraseChain, ih, minus]
    by_cases hm : ys.contains a
    · have hne : chainTerm op (ys.erase a) ≠ chainTerm op ys := by
        intro he
        have hl := congrArg List.length (sameChain op he)
        rw [List.length_erase_of_mem (List.contains_iff_mem.mp hm)] at hl
        have hp := List.length_pos_of_mem (List.contains_iff_mem.mp hm)
        omega
      rw [ite_eq_left hm, eo_eq (chain_ne o _) (chain_ne o _), decide_eq_false (Ne.symm hne)]
      rw [__eo_prepend_if.eq_5 _ _ _ (by simp) (encode_ne _) (chain_ne o _)]
    · have he : ys.erase a = ys := List.erase_of_not_mem (by simpa using hm)
      rw [ite_eq_right hm, he, eo_eq_self (chain_ne o _)]
      rw [__eo_prepend_if.eq_4 _ _ _ (by simp) (encode_ne _) (chain_ne o _)]
      rfl

private theorem concatLists (op : Binary) (xs ys : List Regex) :
    __eo_list_concat (.UOp op.op) (chainTerm op xs) (chainTerm op ys) = chainTerm op (xs ++ ys) := by
  let o := regexListOp op
  rw [__eo_list_concat, get_nil o, get_nil o, eo_eq_self o.ne, requires_true, concat_rec o]
  exact congrArg (AciProof.chain op.op (encode op.nil)) (List.map_append.symm)

private theorem diffLists (op : Binary) (xs ys : List Regex) :
    __eo_list_diff (.UOp op.op) (chainTerm op xs) (chainTerm op ys) = chainTerm op (minus xs ys) := by
  let o := regexListOp op
  rw [__eo_list_diff, get_nil o, get_nil o, eo_eq_self o.ne, requires_true, diffChain]

private theorem headEq (op : Binary) {r : Regex} {f x y : Term}
    (h : encode r = .Apply (.Apply f x) y) : __eo_eq (.UOp op.op) f = .Boolean (hasHead op r) := by
  cases r <;> simp [encode, eoApp1, eoApp2] at h
  · rw [← h.1.1, eo_eq (by simp) (by simp)]
    simp [hasHead, Ne.symm (op_ne_range op)]
  · rename_i k a b
    rw [← h.1.1, eo_eq (by simp) (by simp)]
    cases k <;> cases op <;> rfl

private theorem l4 (op : Binary) (a b : Regex) :
    __eo_l_4___re_ac_merge (.UOp op.op) (encode a) (encode b) = encode (chain op [a, b]) := by
  rw [__eo_l_4___re_ac_merge.eq_4 _ _ _ (by simp) (encode_ne a) (encode_ne b), eoNil,
    mk_apply (by simp) (encode_ne op.nil), mk_apply (by simp) (by simp)]
  rfl

private theorem l3Other (op : Binary) {a b : Regex} (h : hasHead op b = false) :
    __eo_l_3___re_ac_merge (.UOp op.op) (encode a) (encode b) =
      __eo_l_4___re_ac_merge (.UOp op.op) (encode a) (encode b) := by
  by_cases hs : ∃ f x y, encode b = .Apply (.Apply f x) y
  · obtain ⟨f, x, y, he⟩ := hs
    rw [he, __eo_l_3___re_ac_merge.eq_4 _ _ _ _ _ (by simp) (encode_ne a), headEq op he, h, eo_ite_false]
  · exact __eo_l_3___re_ac_merge.eq_5 _ _ _ (by simp) (encode_ne a) (encode_ne b)
      (fun f x y he => hs ⟨f, x, y, he⟩)

private theorem l2Other (op : Binary) {a b : Regex} (h : hasHead op a = false) :
    __eo_l_2___re_ac_merge (.UOp op.op) (encode a) (encode b) =
      __eo_l_3___re_ac_merge (.UOp op.op) (encode a) (encode b) := by
  by_cases hs : ∃ f x y, encode a = .Apply (.Apply f x) y
  · obtain ⟨f, x, y, he⟩ := hs
    rw [he, __eo_l_2___re_ac_merge.eq_4 _ _ _ _ _ (by simp) (encode_ne b), headEq op he, h, eo_ite_false]
  · exact __eo_l_2___re_ac_merge.eq_5 _ _ _ (by simp) (encode_ne a)
      (fun f x y he => hs ⟨f, x, y, he⟩) (encode_ne b)

private theorem l1Other (op : Binary) {a b : Regex} (h : (hasHead op a && hasHead op b) = false) :
    __eo_l_1___re_ac_merge (.UOp op.op) (encode a) (encode b) =
      __eo_l_2___re_ac_merge (.UOp op.op) (encode a) (encode b) := by
  by_cases hs : ∃ f x y g s t, encode a = .Apply (.Apply f x) y ∧ encode b = .Apply (.Apply g s) t
  · obtain ⟨f, x, y, g, s, t, ea, eb⟩ := hs
    rw [ea, eb, __eo_l_1___re_ac_merge.eq_4 _ _ _ _ _ _ _ (by simp), headEq op ea, headEq op eb]
    change __eo_ite (.Boolean (hasHead op a && hasHead op b)) _ _ = _
    rw [h, eo_ite_false]
  · exact __eo_l_1___re_ac_merge.eq_5 _ _ _ (by simp) (encode_ne a) (encode_ne b)
      (fun f x y g s t ea eb => hs ⟨f, x, y, g, s, t, ea, eb⟩)

private theorem insertEval {op : Binary} {elem list r : Regex} (h : insert? op elem list = some r) :
    __eo_ite (__eo_is_neg (__eo_list_find (.UOp op.op) (encode list) (encode elem)))
      (eoApp2 op.op (encode elem) (encode list)) (encode list) = encode r := by
  unfold insert? at h
  cases hs : components? op list with
  | none => simp [hs] at h
  | some xs =>
    have hr : (if xs.contains elem then list else .binary op elem list) = r := by simpa [hs] using h
    have hl : encode list = chainTerm op xs := (congrArg encode (componentsChain hs).symm).trans (encodeChain op xs)
    rw [show __eo_list_find (.UOp op.op) (encode list) (encode elem) =
      __eo_list_find (.UOp op.op) (chainTerm op xs) (encode elem) by rw [hl], findChain, ← hr]
    cases xs.contains elem <;> simp [eo_ite_true, eo_ite_false, encode]

private theorem l2Insert {op : Binary} {a b r : Regex} (ha : hasHead op a = true)
    (h : insert? op b a = some r) :
    __eo_l_2___re_ac_merge (.UOp op.op) (encode a) (encode b) = encode r := by
  obtain ⟨x, y, rfl⟩ := binHead ha
  rw [encode, eoApp2, __eo_l_2___re_ac_merge.eq_4 _ _ _ _ _ (by simp) (encode_ne b),
    eo_eq_self (by simp), eo_ite_true]
  exact insertEval h

private theorem l3Insert {op : Binary} {a b r : Regex} (hb : hasHead op b = true)
    (h : insert? op a b = some r) :
    __eo_l_3___re_ac_merge (.UOp op.op) (encode a) (encode b) = encode r := by
  obtain ⟨x, y, rfl⟩ := binHead hb
  rw [encode, eoApp2, __eo_l_3___re_ac_merge.eq_4 _ _ _ _ _ (by simp) (encode_ne a),
    eo_eq_self (by simp), eo_ite_true]
  exact insertEval h

private theorem l1Both {op : Binary} {a b : Regex} {xs ys : List Regex} (ha : hasHead op a = true)
    (hb : hasHead op b = true) (hx : components? op a = some xs) (hy : components? op b = some ys) :
    __eo_l_1___re_ac_merge (.UOp op.op) (encode a) (encode b) = encode ((minus xs ys).foldr (.binary op) b) := by
  have hX : encode a = chainTerm op xs := (congrArg encode (componentsChain hx).symm).trans (encodeChain op xs)
  have hY : encode b = chainTerm op ys := (congrArg encode (componentsChain hy).symm).trans (encodeChain op ys)
  have he : __eo_l_1___re_ac_merge (.UOp op.op) (encode a) (encode b) =
      __eo_list_concat (.UOp op.op) (__eo_list_diff (.UOp op.op) (encode a) (encode b)) (encode b) := by
    obtain ⟨x, y, rfl⟩ := binHead ha
    obtain ⟨s, t, rfl⟩ := binHead hb
    simp only [encode, eoApp2]
    rw [__eo_l_1___re_ac_merge.eq_4 _ _ _ _ _ _ _ (by simp), eo_eq_self (by simp)]
    rw [show __eo_and (.Boolean true) (.Boolean true) = .Boolean true from rfl, eo_ite_true]
  rw [he, hX, hY, diffLists, concatLists, ← componentsChain hy, encodeFold]

private theorem acMergeSound {op : Binary} {a b r : Regex} (ho : op ≠ .concat)
    (h : mergeAC? op a b = some r) : __re_ac_merge (.UOp op.op) (encode a) (encode b) = encode r := by
  unfold mergeAC? at h
  split at h
  next ha =>
    obtain rfl := beq_iff_eq.mp ha
    cases op <;> first | contradiction | (cases h; cases b <;> rfl)
  next ha =>
    have hn : encode a ≠ .UOp .re_none := fun he => ha (beq_iff_eq.mpr (encode_inj he))
    rw [__re_ac_merge.eq_6 _ _ _ (by simp) (encode_ne a) (fun _ => hn) (fun _ => hn) (encode_ne b), eqEncode]
    split at h
    next he => cases h; rw [he, eo_ite_true]
    next he =>
      rw [Bool.eq_false_iff.mpr he, eo_ite_false]
      cases hA : hasHead op a <;> cases hB : hasHead op b
      · simp [hA, hB] at h
        rw [l1Other op (by rw [hA]; rfl), l2Other op hA, l3Other op hB, l4, h]
      · rw [l1Other op (by rw [hA]; rfl), l2Other op hA]
        exact l3Insert hB (by simpa [hA, hB] using h)
      · rw [l1Other op (by rw [hB]; simp)]
        exact l2Insert hA (by simpa [hA, hB] using h)
      · simp only [hA, hB, ite_true] at h
        cases hx : components? op a with
        | none => simp [hx] at h
        | some xs =>
          cases hy : components? op b with
          | none => simp [hx, hy] at h
          | some ys =>
            have hr : (minus xs ys).foldr (.binary op) b = r := by simpa [hx, hy] using h
            rw [l1Both hA hB hx hy, hr]

private theorem concatMergeSound {a b r : Regex} (h : mergeConcat? a b = some r) :
    __re_concat_merge (encode a) (encode b) = encode r := by
  cases hb : hasHead .concat b
  · have hB (x y : Term) : encode b ≠ eoApp2 .re_concat x y := noHead hb x y
    by_cases he : a = .empty
    · subst a
      have hr : Regex.empty = r := by simpa [mergeConcat?, hb] using h
      rw [← hr, encode, __re_concat_merge.eq_4 _ (encode_ne b)]
    · have hE : encode a ≠ .UOp .re_none := fun he' => he (encode_inj he')
      by_cases hs : a = .word []
      · subst a
        have hr : b = r := by simpa [mergeConcat?, hb] using h
        rw [← hr, encode, eoApp1, __re_concat_merge.eq_6 _ (encode_ne b) hB]
      · have hS : encode a ≠ eoApp1 .str_to_re (.String []) := fun hs' => hs (encode_inj hs')
        by_cases ht : b = .word []
        · subst b
          have hr : a = r := by simpa [mergeConcat?, beq_iff_eq, he, hs, hasHead] using h
          rw [← hr, show encode (.word []) = eoApp1 .str_to_re (.String []) from rfl, eoApp1,
            __re_concat_merge.eq_7 _ (encode_ne a) hE hS]
        · have hT : encode b ≠ eoApp1 .str_to_re (.String []) := fun ht' => ht (encode_inj ht')
          have hr : chain .concat [a, b] = r := by simpa [mergeConcat?, hb, beq_iff_eq, he, hs, ht] using h
          rw [← hr, __re_concat_merge.eq_8 _ _ (encode_ne a) hE hS (encode_ne b) hB hT
            (fun _ _ x y _ hy => hB x y hy)]
          rfl
  · have hb' : ∃ x y, b = .binary .concat x y := binHead hb
    cases ha : hasHead .concat a
    · obtain ⟨x, y, rfl⟩ := hb'
      by_cases he : a = .empty
      · subst a
        have hr : Regex.empty = r := by simpa [mergeConcat?, hasHead] using h
        rw [← hr, encode, __re_concat_merge.eq_4 _ (encode_ne _)]
      · have hr : Regex.binary .concat a (.binary .concat x y) = r := by
          simpa [mergeConcat?, hb, ha, beq_iff_eq, he] using h
        have hE : encode a ≠ .UOp .re_none := fun he' => he (encode_inj he')
        rw [← hr, encode, eoApp2, Binary.op, __re_concat_merge.eq_5 _ _ _ (encode_ne a) (noHead ha) hE]
        rfl
    · have hab : __re_concat_merge (encode a) (encode b) =
          __eo_list_concat (.UOp Binary.concat.op) (encode a) (encode b) := by
        obtain ⟨s, t, rfl⟩ := binHead ha
        obtain ⟨x, y, rfl⟩ := hb'
        rfl
      simp only [mergeConcat?, ha, hb, ite_true, append?] at h
      cases hx : components? .concat a with
      | none => simp [hx] at h
      | some xs =>
        cases hy : components? .concat b with
        | none => simp [hx, hy] at h
        | some ys =>
          have hr : xs.foldr (.binary .concat) b = r := by simpa [hx, hy] using h
          have hx' : encode a = chainTerm .concat xs :=
            (congrArg encode (componentsChain hx).symm).trans (encodeChain .concat xs)
          have hy' : encode b = chainTerm .concat ys :=
            (congrArg encode (componentsChain hy).symm).trans (encodeChain .concat ys)
          rw [hab, hx', hy', concatLists .concat, ← hr, ← componentsChain hy, encodeFold]

theorem nullableSound (r : Regex) : __re_nullable (encode r) = .Boolean (nullable r) := by
  induction r with
  | empty | all | allchar | range | star => rfl
  | word w =>
    rw [encode, eoApp1, __re_nullable.eq_4,
      show __eo_is_str (.String w) = .Boolean true from rfl, requires_true, eo_eq (by simp) (by simp)]
    cases w <;> rfl
  | complement a ih => rw [encode, eoApp1, __re_nullable.eq_10, ih]; rfl
  | binary k a b ihA ihB =>
    cases k <;> first
      | (rw [encode, eoApp2, Binary.op, __re_nullable.eq_9, ihA, ihB]; rfl)
      | (rw [encode, eoApp2, Binary.op, __re_nullable.eq_7, ihA, ihB]; rfl)
      | (rw [encode, eoApp2, Binary.op, __re_nullable.eq_8, ihA, ihB]; rfl)

private theorem wordHead (c : Nat) (w : List Nat) :
    __eo_extract (.String (c :: w)) (.Numeral 0) (.Numeral 0) = .String [c] := by
  have hlt : (0 : Int) < (w.length : Int) + 1 := by omega
  simp [__eo_extract, native_str_substr, native_str_len, native_zplus, native_zneg, hlt.not_ge]

private theorem wordTail (c : Nat) (w : List Nat) :
    __eo_extract (.String (c :: w)) (.Numeral 1)
      (__eo_add (.Numeral (-1)) (__eo_len (.String (c :: w)))) = .String w := by
  change Term.String (native_str_substr (c :: w) 1 (-1 + (↑(List.length (c :: w)) : Int) - 1 + 1)) = .String w
  have hn : (-1 : Int) + (↑(List.length (c :: w)) : Int) - 1 + 1 = w.length := by simp
  rw [hn]
  cases w <;> simp [native_str_substr, native_str_len]

theorem deriveSound (c : Nat) {r d : Regex} (h : derive? c r = some d) :
    __derivative (.String [c]) (encode r) = encode d := by
  induction r generalizing d with
  | empty | all | allchar => cases h; rfl
  | word w =>
    cases w with
    | nil => cases h; rfl
    | cons a w =>
      have hd : (if c == a then Regex.word w else .empty) = d := Option.some.inj h
      rw [← hd, encode, eoApp1, __derivative.eq_8 _ _ (by simp) (by simp), wordHead, wordTail]
      by_cases he : c = a
      · subst a
        rw [beq_self_eq_true, eo_eq_self (by simp), eo_ite_true]
        rfl
      · rw [show (c == a) = false from Bool.eq_false_iff.mpr (fun hh => he (beq_iff_eq.mp hh)),
          eo_eq (by simp) (by simp), decide_eq_false (fun hh => he (Term.String.inj hh |> List.cons.inj |> And.left)),
          eo_ite_false]
        rfl
  | range lo hi =>
    have hd : (if ReAtom.inside lo c hi then Regex.word [] else .empty) = d := Option.some.inj h
    rw [← hd, encode, ReAtom.derivativeRange]
    cases ReAtom.inside lo c hi <;> rfl
  | star a ih =>
    cases hd : derive? c a with
    | none => simp [derive?, hd] at h
    | some v =>
      have hm : mergeConcat? v (.star a) = some d := by simpa [derive?, hd] using h
      rw [encode, eoApp1, __derivative.eq_6 _ _ (by simp), ih hd]
      exact concatMergeSound hm
  | complement a ih =>
    cases hd : derive? c a with
    | none => simp [derive?, hd] at h
    | some v =>
      have he : Regex.complement v = d := by simpa [derive?, hd] using h
      rw [← he, encode, eoApp1, __derivative.eq_5 _ _ (by simp), ih hd, mk_apply (by simp) (encode_ne v)]
      rfl
  | binary k a b ihA ihB =>
    cases hd : derive? c a with
    | none => cases k <;> simp [derive?, hd] at h
    | some v =>
      by_cases hc : k = .concat
      · subst k
        simp only [derive?, hd] at h
        cases hl : mergeConcat? v b with
        | none => simp [hl] at h
        | some l =>
          rw [encode, eoApp2, Binary.op, __derivative.eq_3 _ _ _ (by simp), ihA hd, concatMergeSound hl, nullableSound]
          cases hn : nullable a
          · have he : l = d := by simpa [hl, hn] using h
            rw [eo_ite_false, he]
          · rw [eo_ite_true]
            cases hr : derive? c b with
            | none => simp [hn, hr] at h
            | some t =>
              rw [ihB hr]
              exact acMergeSound (op := .union) (by decide) (by simpa [hl, hn, hr] using h)
      · cases hdB : derive? c b with
        | none => cases k <;> simp [derive?, hd, hdB] at h hc
        | some t =>
          have hm : mergeAC? k v t = some d := by cases k <;> simp_all [derive?]
          have he : __derivative (.String [c]) (encode (.binary k a b)) =
              __re_ac_merge (.UOp k.op) (__derivative (.String [c]) (encode a))
                (__derivative (.String [c]) (encode b)) := by cases k <;> first | contradiction | rfl
          rw [he, ihA hd, ihB hdB]
          exact acMergeSound hc hm

theorem acceptsSound {w : List Nat} {r : Regex} {b : Bool} (h : accepts? w r = some b) :
    __str_eval_str_in_re_rec (ofWord w) (encode r) = .Boolean b := by
  induction w generalizing r with
  | nil =>
    have hb : nullable r = b := Option.some.inj h
    change __str_eval_str_in_re_rec (.String []) (encode r) = _
    rw [__str_eval_str_in_re_rec.eq_3 _ (encode_ne r), nullableSound, hb]
  | cons c cs ih =>
    by_cases hr : r = .empty
    · subst r; cases h; rfl
    · have hStep : accepts? (c :: cs) r = (derive? c r).bind (accepts? cs) := by
        cases r <;> first | contradiction | rfl
      rw [hStep] at h
      cases hd : derive? c r with
      | none => simp [hd] at h
      | some d =>
        have h' : accepts? cs d = some b := by simpa [hd] using h
        have hn : encode r ≠ .UOp .re_none := fun he => hr (encode_inj he)
        rw [show ofWord (c :: cs) = eoApp2 .str_concat (.String [c]) (ofWord cs) from rfl, eoApp2,
          __str_eval_str_in_re_rec.eq_5 _ _ _ (encode_ne r) hn, deriveSound c hd]
        exact ih h'

private theorem decodeList {xs : List Node} {rs : List Regex} (h : xs.mapM decode? = some rs)
    (ih : ∀ x ∈ xs, ∀ r, decode? x = some r → x.toEo = encode r) :
    xs.map Node.toEo = rs.map encode := by
  induction xs generalizing rs with
  | nil => cases h; rfl
  | cons x xs next =>
    cases hx : decode? x with
    | none => simp [List.mapM_cons, hx] at h
    | some r =>
      cases ht : xs.mapM decode? with
      | none => simp [List.mapM_cons, hx, ht] at h
      | some ts =>
        have he : r :: ts = rs := by simpa [List.mapM_cons, hx, ht] using h
        subst rs
        rw [List.map_cons, List.map_cons, ih x (by simp) r hx, next ht (fun y hy => ih y (by simp [hy]))]

theorem decodeEo {n : Node} {r : Regex} (h : decode? n = some r) : n.toEo = encode r := by
  revert r
  apply (measure sizeOf).wf.induction n
  intro n ih r h
  rw [decode?.eq_def] at h
  split at h
  · cases h; rw [toEo_app]; rfl
  · cases h; rw [toEo_app]; rfl
  · cases h; rw [toEo_app]; rfl
  · rename_i w
    cases h
    change (mkNode .STRING_TO_REGEXP #[.const (.string w)]).toEo = _
    rw [toEo_k1 (op := .str_to_re) rfl, toEo, Const.toEo]
    rfl
  · rename_i lo hi
    cases h
    change (mkNode .REGEXP_RANGE #[.const (.string [lo]), .const (.string [hi])]).toEo = _
    rw [toEo_k2 (op := .re_range) rfl, toEo, Const.toEo, toEo, Const.toEo]
    rfl
  · rename_i a
    cases ha : decode? a with
    | none => simp [ha] at h
    | some q =>
      have he : Regex.star q = r := by simpa [ha] using h
      have ha' := ih a (by change sizeOf a < sizeOf (mkNode .REGEXP_STAR #[a]); simp [mkNode]; omega) ha
      change (mkNode .REGEXP_STAR #[a]).toEo = _
      rw [toEo_k1 (op := .re_mult) rfl, ha', ← he]
      rfl
  · rename_i a
    cases ha : decode? a with
    | none => simp [ha] at h
    | some q =>
      have he : Regex.complement q = r := by simpa [ha] using h
      have ha' := ih a (by change sizeOf a < sizeOf (mkNode .REGEXP_COMPLEMENT #[a]); simp [mkNode]; omega) ha
      change (mkNode .REGEXP_COMPLEMENT #[a]).toEo = _
      rw [toEo_k1 (op := .re_comp) rfl, ha', ← he]
      rfl
  · rename_i k cs _ _ _ _ _ _ _
    cases hk : Binary.ofKind? k with
    | none => simp [hk] at h
    | some op =>
      rw [hk] at h
      change (if 2 ≤ cs.size then do return chain op (← cs.attach.toList.mapM fun c => decode? c.1)
        else none) = some r at h
      split at h
      next hs =>
        have hmap : (cs.attach.toList.mapM (fun c => decode? c.1)) = cs.toList.mapM decode? := by
          calc
            _ = cs.attach.toList.unattach.mapM decode? := (List.mapM_unattach (f := decode?)).symm
            _ = _ := by simp [Array.toList_attach]
        rw [hmap] at h
        cases ht : cs.toList.mapM decode? with
        | none => simp [ht] at h
        | some rs =>
          have hr : chain op rs = r := by simpa [ht] using h
          have he := decodeList ht (fun x hx _ hq => ih x (by
            have hsize := Array.sizeOf_lt_of_mem (show x ∈ cs by simpa using hx)
            change sizeOf x < sizeOf (Node.app (.kind k) cs)
            simp [Node.app.sizeOf_spec]
            omega) hq)
          have hshape : k.eoShape = .rightAssocNil op.op (.const (encode op.nil)) := by
            cases k <;> cases hk <;> rfl
          rw [toEo_chain_const hshape hs, he, ← hr, encodeChain]
      next => cases h
  · cases h

theorem opaqueTests {n : Node} (ho : StrMultiset.opaqueNode false n = true)
    (ht : StrMultiset.isString n = true) :
    __eo_is_str n.toEo = .Boolean false ∧ __eo_extract n.toEo (.Numeral 0) (.Numeral 0) = .Stuck := by
  obtain ⟨ty, hn⟩ := StrMultiset.opaqueGood ho ht
  change Node.termTy n.toEo = _ at ty
  generalize h : n.toEo = t at ty ⊢
  cases t <;> try exact ⟨rfl, rfl⟩
  · exact (hn _ h).elim
  · rw [Node.termTy_binary, native_ite] at ty
    split at ty <;> cases ty

private def runTest (deriv : Bool) (c : Nat) (r : Term) : Term :=
  if deriv then __derivative (.String [c]) r else __re_nullable r

private theorem word_stuck (deriv : Bool) (c : Nat) {s : Node} (h : symbolicWord s = true) :
    runTest deriv c (.Apply (.UOp .str_to_re) s.toEo) = .Stuck := by
  unfold symbolicWord at h
  split at h
  · rename_i cs
    have hs := of_decide_eq_true h
    rw [toEo_ra (op := .str_concat) (nil := .typed) rfl hs]
    cases he : cs.toList with
    | nil => simp [show cs = #[] by simpa using he] at hs
    | cons => cases deriv <;> rfl
  · obtain ⟨ho, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hi, hx⟩ := opaqueTests ho ht
    cases deriv
    · simp only [runTest, Bool.false_eq_true, ite_false, __re_nullable.eq_4, hi]; rfl
    · simp only [runTest, ite_true]
      rw [__derivative.eq_8 _ _ ((StrMultiset.opaqueGood ho ht).2 []) (by simp), hx]
      rfl

private theorem chain_stuck (deriv : Bool) (c : Nat) {op : UserOp}
    (hop : op = .re_union ∨ op = .re_inter ∨ (deriv = false ∧ op = .re_concat))
    (e : Term) {xs : List Node} (h : ∃ x ∈ xs, runTest deriv c x.toEo = .Stuck) :
    runTest deriv c (AciProof.chain op e (xs.map Node.toEo)) = .Stuck := by
  have step (x y : Term) (h : runTest deriv c x = .Stuck ∨ runTest deriv c y = .Stuck) :
      runTest deriv c (eoApp2 op x y) = .Stuck := by
    rcases hop with rfl | rfl | ⟨rfl, rfl⟩ <;> try cases deriv
    all_goals
      simp only [runTest, Bool.false_eq_true, ite_false, ite_true, eoApp2, __re_nullable.eq_7,
        __re_nullable.eq_8, __re_nullable.eq_9, __derivative.eq_2 _ _ _ (show Term.String [c] ≠ .Stuck by simp),
        __derivative.eq_4 _ _ _ (show Term.String [c] ≠ .Stuck by simp)] at h ⊢
      rcases h with h | h <;> rw [h]
      · rfl
      · first | (cases __re_nullable x <;> rfl) | (cases __derivative (.String [c]) x <;> rfl)
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons, chain_cons]
    apply step
    obtain ⟨y, hy, hv⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl hv
    · exact .inr (ih ⟨y, hy, hv⟩)

private theorem prefix_stuck (c : Nat) {cs : Array Node} (xs : List { x // x ∈ cs })
    (ih : ∀ x : { x // x ∈ cs }, blockedTest true x.1 = true →
      __derivative (.String [c]) x.1.toEo = .Stuck)
    (h : prefixBlocked (fun x => blockedTest true x.1)
      (fun x => ReNullable.nullable? x.1 == some true) xs = true) :
    __derivative (.String [c]) (AciProof.chain .re_concat (.Apply (.UOp .str_to_re) (.String []))
      (xs.unattach.map Node.toEo)) = .Stuck := by
  induction xs with
  | nil => contradiction
  | cons x xs next =>
    rw [List.unattach_cons, List.map_cons, chain_cons, __derivative.eq_3 _ _ _ (by simp)]
    simp only [prefixBlocked, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨hn, ht⟩
    · have right (r : Term) : __re_ac_merge (.UOp .re_union) r .Stuck = .Stuck := by
        cases r <;> rfl
      rw [ih x h, __re_concat_merge.eq_1, right]
      simp [__eo_ite, native_ite]
    · rw [ReNullable.nullable_sound _ _ hn, eo_ite_true, next ht]; rfl

private theorem test_stuck (deriv : Bool) (c : Nat) {r : Node} (h : blockedTest deriv r = true) :
    runTest deriv c r.toEo = .Stuck := by
  revert h
  apply (measure sizeOf).wf.induction r
  intro n ih h
  rw [blockedTest.eq_def] at h
  split at h
  · rw [Node.toEo]; cases deriv <;> rfl
  · rw [Node.toEo]; cases deriv <;> rfl
  · rw [toEo_spine1 (op := .str_to_re) rfl]
    exact word_stuck deriv c h
  · rename_i r
    have hr := ih r (by change sizeOf r < sizeOf (mkNode .REGEXP_COMPLEMENT #[r]); simp [mkNode]; omega) h
    rw [toEo_spine1 (op := .re_comp) rfl]
    cases deriv
    · change __re_nullable r.toEo = _ at hr
      change __re_nullable _ = _
      rw [__re_nullable.eq_10, hr]; rfl
    · change __derivative (.String [c]) r.toEo = _ at hr
      change __derivative (.String [c]) _ = _
      rw [__derivative.eq_5 _ _ (by simp), hr]; rfl
  · rename_i r
    obtain ⟨rfl, h⟩ := Bool.and_eq_true_iff.mp h
    have hr := ih r (by change sizeOf r < sizeOf (mkNode .REGEXP_STAR #[r]); simp [mkNode]; omega) h
    change __derivative (.String [c]) r.toEo = _ at hr
    change __derivative (.String [c]) _ = _
    rw [toEo_spine1 (op := .re_mult) rfl, __derivative.eq_6 _ _ (by simp), hr]; rfl
  · rename_i k cs _ _ _
    have child (x : { x // x ∈ cs }) := ih x.1 (by
      have hl := Array.sizeOf_lt_of_mem x.2
      change sizeOf x.1 < sizeOf (Node.app (.kind k) cs)
      simp [Node.app.sizeOf_spec]
      omega)
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      obtain ⟨hs, hp⟩ := Bool.and_eq_true_iff.mp h
      have he := prefix_stuck c cs.attach.toList child hp
      rw [toEo_chain_const (op := .re_concat) (e := .Apply (.UOp .str_to_re) (.String []))
        rfl (of_decide_eq_true hs)]
      rw [show cs.attach.toList.unattach = cs.toList by simp [Array.toList_attach]] at he
      exact he
    · rename_i hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
        List.any_eq_true] at h
      obtain ⟨⟨hs, hk⟩, x, _, hx⟩ := h
      have hw : ∃ y ∈ cs.toList, runTest deriv c y.toEo = .Stuck :=
        ⟨x.1, by simpa using x.2, child x hx⟩
      rcases hk with (rfl | rfl) | rfl
      · rw [toEo_chain_const (op := .re_union) (e := .UOp .re_none) rfl hs]
        exact chain_stuck deriv c (.inl rfl) _ hw
      · rw [toEo_chain_const (op := .re_inter) (e := .UOp .re_all) rfl hs]
        exact chain_stuck deriv c (.inr (.inl rfl)) _ hw
      · have hn : deriv = false := by simpa using hd
        rw [toEo_chain_const (op := .re_concat) (e := .Apply (.UOp .str_to_re) (.String [])) rfl hs]
        exact chain_stuck deriv c (.inr (.inr ⟨hn, rfl⟩)) _ hw
  · contradiction

theorem derivative_stuck (c : Nat) {r : Node} (h : blockedTest true r = true) :
    __derivative (.String [c]) r.toEo = .Stuck := test_stuck true c h

theorem nullable_stuck {r : Node} (h : blockedTest false r = true) :
    __re_nullable r.toEo = .Stuck := test_stuck false 0 h

/-- A blocked test corresponds to CPC's stuck term. -/
def Verdict.eo : Verdict → Term
  | .value b => .Boolean b
  | .stuck => .Stuck

theorem charEval (r : Term) (c : Nat) :
    __str_eval_str_in_re_rec (WordChain.ofWord [c]) r = __re_nullable (__derivative (.String [c]) r) := by
  by_cases hn : r = .Stuck
  · subst r; rfl
  by_cases he : r = .UOp .re_none
  · subst r; rfl
  change __str_eval_str_in_re_rec (.Apply (.Apply (.UOp .str_concat) (.String [c])) (.String [])) r = _
  rw [__str_eval_str_in_re_rec.eq_5 _ _ _ hn he]
  cases __derivative (.String [c]) r <;> rfl

theorem starMerge (d r : Term) {v : Verdict} (h : __re_nullable d = v.eo) :
    __re_nullable (__re_concat_merge d (.Apply (.UOp .re_mult) r)) = v.eo := by
  by_cases hd : d = .Stuck
  · subst d; exact h
  by_cases he : d = .UOp .re_none
  · subst d; exact h
  by_cases hw : d = .Apply (.UOp .str_to_re) (.String [])
  · subst d; exact h
  rw [__re_concat_merge.eq_8 _ _ hd he hw (by simp) (by simp) (by simp) (by simp),
    __re_nullable.eq_9, h]
  cases v with
  | value b => cases b <;> rfl
  | stuck => rfl

theorem neg_eo (v : Verdict) : __eo_not v.eo = v.neg.eo := by
  cases v <;> rfl

theorem nodeNullable_sound {n : Node} {v : Verdict} (h : nodeNullable? n = some v) :
    __re_nullable n.toEo = v.eo := by
  unfold nodeNullable? at h
  split at h
  · rename_i b hb
    cases h
    exact ReNullable.nullable_sound _ _ hb
  · split at h
    · rename_i hs
      cases h
      exact nullable_stuck hs
    · contradiction

private theorem suffixNullable_sound {xs : List Node} {v : Verdict} (h : suffixNullable? xs = some v) :
    __re_nullable (AciProof.chain .re_concat (.Apply (.UOp .str_to_re) (.String []))
      (xs.map Node.toEo)) = v.eo := by
  induction xs generalizing v with
  | nil => cases h; rfl
  | cons x xs ih =>
    simp only [suffixNullable?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [List.map_cons, chain_cons, __re_nullable.eq_9, nodeNullable_sound ha, ih hb]
    cases a <;> cases b <;> rfl

theorem complementNullable (d : Term) {v : Verdict} (h : __re_nullable d = v.eo) :
    __re_nullable (__eo_mk_apply (.UOp .re_comp) d) = v.neg.eo := by
  by_cases hd : d = .Stuck
  · subst d; cases v <;> first | rfl | cases h
  rw [__eo_mk_apply.eq_3 _ _ (by simp) hd, __re_nullable.eq_10, h, neg_eo]

/-- A nonempty operand can only have binary head `j`. CPC inserts it
as one item when merging under a different operator. -/
inductive Operand (j : Binary) : Term → Prop
  | op (f : UserOp) (h : f ≠ .re_none) : Operand j (.UOp f)
  | unary (f : UserOp) (t : Term) : Operand j (.Apply (.UOp f) t)
  | binary (x y : Term) : Operand j (eoApp2 j.op x y)

private theorem Operand.live {j t} (h : Operand j t) : t ≠ .Stuck := by
  cases h <;> simp [eoApp2]

private theorem Operand.nonempty {j t} (h : Operand j t) : t ≠ .UOp .re_none := by
  cases h <;> simp_all [eoApp2]

def Represents (d : Term) : Residual → Prop
  | .empty => d = .UOp .re_none
  | .operand j v => Operand j d ∧ __re_nullable d = v.eo
  | .composite v => __re_nullable d = v.eo

theorem Represents.test {d a} (h : Represents d a) : __re_nullable d = a.test.eo := by
  cases a with
  | empty => change d = _ at h; rw [h]; rfl
  | operand => exact h.2
  | composite => exact h

private theorem Represents.neg {d a} (h : Represents d a) :
    Represents (__eo_mk_apply (.UOp .re_comp) d) a.neg := by
  have hn := complementNullable _ h.test
  cases a with
  | empty =>
    change d = _ at h
    subst d
    exact ⟨.unary _ _, hn⟩
  | operand j v =>
    refine ⟨?_, hn⟩
    rw [__eo_mk_apply.eq_3 _ _ (by simp) h.1.live]
    exact .unary _ _
  | composite => exact hn

theorem Represents.star (r : Term) {d a} (h : Represents d a) :
    Represents (__re_concat_merge d (.Apply (.UOp .re_mult) r)) a.star := by
  have hn := starMerge d r h.test
  cases a with
  | empty => change d = _ at h; rw [h]; rfl
  | operand j v =>
    refine ⟨?_, hn⟩
    by_cases he : d = .Apply (.UOp .str_to_re) (.String [])
    · rw [he]; exact .unary _ _
    rw [__re_concat_merge.eq_8 _ _ h.1.live h.1.nonempty he (by simp) (by simp) (by simp) (by simp)]
    exact .binary _ _
  | composite => exact hn

theorem ofRegex_sound (r : Regex) : Represents (encode r) (.ofRegex r) := by
  have hn := nullableSound r
  cases r with
  | empty => rfl
  | all | allchar => exact ⟨.op _ (by decide), hn⟩
  | word | star | complement => exact ⟨.unary _ _, hn⟩
  | range => exact hn
  | binary => exact ⟨.binary _ _, hn⟩

private theorem combineEo {k : Binary} (hk : k ≠ .concat) {x y : Term} {v w : Verdict}
    (hx : __re_nullable x = v.eo) (hy : __re_nullable y = w.eo) :
    __re_nullable (eoApp2 k.op x y) = (Verdict.combine k v w).eo := by
  cases k <;> try contradiction
  all_goals
    simp only [eoApp2, Binary.op, __re_nullable.eq_7, __re_nullable.eq_8, hx, hy]
    cases v <;> cases w <;> rfl

private abbrev acList (k : Binary) (xs : List Term) :=
  AciProof.chain k.op (encode k.nil) xs

private def LiveTests (xs : List Term) : Prop :=
  ∀ x ∈ xs, x ≠ .Stuck ∧ ∃ v : Verdict, __re_nullable x = v.eo

private theorem liveCons {x xs v} (hx : x ≠ Term.Stuck) (hv : __re_nullable x = Verdict.eo v)
    (h : LiveTests xs) : LiveTests (x :: xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ⟨hx, v, hv⟩
  · exact h t ht

private theorem verdictEq {v w : Verdict} (h : v.eo = w.eo) : v = w := by
  cases v <;> cases w <;> cases h <;> rfl

private theorem combineSelf (k : Binary) (v : Verdict) : Verdict.combine k v v = v := by
  cases v with
  | stuck => rfl
  | value b => cases k <;> cases b <;> rfl

private theorem combineLeft (k : Binary) (u v w : Verdict) :
    Verdict.combine k u (Verdict.combine k v w) = Verdict.combine k v (Verdict.combine k u w) := by
  cases u <;> cases v <;> cases w <;> try rfl
  rename_i a b c
  cases k <;> cases a <;> cases b <;> cases c <;> rfl

/-- Finding a duplicate allows CPC to skip the insertion without
changing the nullability of the merged expression. -/
private theorem listTest {k : Binary} (hk : k ≠ .concat) {xs} (h : LiveTests xs) :
    ∃ w : Verdict, __re_nullable (acList k xs) = w.eo ∧
      ∀ x ∈ xs, ∀ v : Verdict, __re_nullable x = v.eo → Verdict.combine k v w = w := by
  induction xs with
  | nil =>
    refine ⟨.value (k == .inter), ?_, by simp⟩
    cases k <;> first | contradiction | rfl
  | cons x xs ih =>
    obtain ⟨_, v, hv⟩ := h x (by simp)
    obtain ⟨w, hw, mem⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨_, combineEo hk hv hw, ?_⟩
    intro y hy u hu
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [verdictEq (hu.symm.trans hv)]
      cases v with
      | stuck => rfl
      | value a =>
        cases w with
        | stuck => rfl
        | value b => cases k <;> cases a <;> cases b <;> rfl
    · rw [combineLeft, mem y hy u hu]

/-- CPC's right fold starts with the identity. Its intermediate results
are constants or well-formed lists whose members have known tests. -/
private inductive Tail (k : Binary) : Term → Prop
  | empty : Tail k (.UOp .re_none)
  | all : Tail k (.UOp .re_all)
  | list (x : Term) (xs : List Term) (h : LiveTests (x :: xs)) : Tail k (acList k (x :: xs))

private theorem Tail.live {k t} (h : Tail k t) : t ≠ .Stuck := by
  cases h <;> simp [acList, chain_cons]

def Merged (k : Binary) (t : Term) (v : Verdict) : Prop :=
  Tail k t ∧ __re_nullable t = v.eo

/-- The right fold retains the shape needed for another insertion and
the residual needed when the entire list is a nested operand. -/
def Folded (k : Binary) (t : Term) (d : Residual) : Prop :=
  Tail k t ∧ Represents t d

private theorem mergeDistinct {j k : Binary} (hk : k ≠ .concat) {x y : Term} {v w : Verdict}
    (hx : Operand j x) (hy : y ≠ .Stuck) (hv : __re_nullable x = v.eo) (hw : __re_nullable y = w.eo)
    (pair : __eo_l_1___re_ac_merge (.UOp k.op) x y = acList k [x,y]) :
    Folded k (__eo_l_1___re_ac_merge (.UOp k.op) x y) (.operand k (Verdict.combine k v w)) := by
  rw [pair]
  refine ⟨.list _ _ (liveCons hx.live hv (liveCons hy hw (by simp [LiveTests]))), .binary _ _, ?_⟩
  have hn : __re_nullable (acList k [y]) = w.eo := by
    have hnil : __re_nullable (encode k.nil) = (Verdict.value (k == .inter)).eo := by
      cases k <;> first | contradiction | rfl
    have h := combineEo hk hw hnil
    have he : Verdict.combine k w (.value (k == .inter)) = w := by
      cases w with
      | stuck => rfl
      | value b => cases b <;> cases k <;> first | contradiction | rfl
    rw [he] at h
    exact h
  exact combineEo hk hv hn

private theorem mergeList {j k : Binary} (hk : k ≠ .concat) (hj : k ≠ j) {x a : Term} {xs} {v w : Verdict}
    (hx : Operand j x ∨ x = .UOp .re_none) (h : LiveTests (a :: xs)) (hv : __re_nullable x = v.eo)
    (hw : __re_nullable (acList k (a :: xs)) = w.eo) :
    Folded k (__eo_l_1___re_ac_merge (.UOp k.op) x (acList k (a :: xs))) (.operand k (Verdict.combine k v w)) := by
  have he : __eo_l_1___re_ac_merge (.UOp k.op) x (acList k (a :: xs)) =
      __eo_ite (__eo_is_neg (__eo_list_find (.UOp k.op) (acList k (a :: xs)) x))
        (acList k (x :: a :: xs)) (acList k (a :: xs)) := by
    rcases hx with hx | rfl
    · cases hx <;> cases k <;> cases j <;> first | contradiction | rfl
    · cases k <;> first | contradiction | rfl
  have hl : x ≠ .Stuck := hx.elim Operand.live (by rintro rfl; simp)
  rw [he, __eo_list_find, is_list (regexListOp k), requires_true,
    findAbsent k _ _ hl (fun t ht => (h t ht).1) _ (by omega)]
  by_cases hm : x ∈ a :: xs
  · rw [decide_eq_false (by exact fun hh => hh hm), eo_ite_false]
    obtain ⟨u, hu, mem⟩ := listTest hk h
    have e := verdictEq (hu.symm.trans hw)
    subst u
    rw [mem x hm v hv]
    exact ⟨.list _ _ h, .binary _ _, hw⟩
  · rw [decide_eq_true hm, eo_ite_true]
    exact ⟨.list _ _ (liveCons hl hv h), .binary _ _, combineEo hk hv hw⟩

private theorem mergeOperand {j k : Binary} (hk : k ≠ .concat) (hj : k ≠ j) {x y : Term} {v w : Verdict}
    (hx : Operand j x) (hv : __re_nullable x = v.eo) (hy : Merged k y w) :
    Folded k (__re_ac_merge (.UOp k.op) x y) (.operand k (Verdict.combine k v w)) := by
  rw [__re_ac_merge.eq_6 _ _ _ (by simp) hx.live (fun _ => hx.nonempty) (fun _ => hx.nonempty)
    hy.1.live, eo_eq hx.live hy.1.live]
  by_cases he : y = x
  · rw [decide_eq_true he, eo_ite_true]
    subst y
    rw [verdictEq (hv.symm.trans hy.2), combineSelf]
    refine ⟨hy.1, ?_, hy.2⟩
    cases hy.1 with
    | empty => exact False.elim (hx.nonempty rfl)
    | all => exact .op _ (by decide)
    | list => exact .binary _ _
  rw [decide_eq_false he, eo_ite_false]
  obtain ⟨tail, hw⟩ := hy
  cases tail with
  | empty => exact mergeDistinct hk hx (by simp) hv hw (by cases hx <;> cases k <;> cases j <;> first | contradiction | rfl)
  | all => exact mergeDistinct hk hx (by simp) hv hw (by cases hx <;> cases k <;> cases j <;> first | contradiction | rfl)
  | list a xs h => exact mergeList hk hj (.inl hx) h hv hw

/-- Skipping successive nullable heads can leave a union of derivatives.
Every member has a known nullability test, including a blocked result. -/
private def UnionShape (x : Term) : Prop := Operand .concat x ∨ Tail .union x

private theorem unionPlain {j : Binary} (hj : Binary.union ≠ j) {x y : Term} {v w : Verdict}
    (hx : Operand j x) (hy : Operand .concat y)
    (hv : __re_nullable x = v.eo) (hw : __re_nullable y = w.eo) :
    UnionShape (__re_ac_merge (.UOp .re_union) x y) ∧
      __re_nullable (__re_ac_merge (.UOp .re_union) x y) = (Verdict.combine .union v w).eo := by
  rw [__re_ac_merge.eq_6 _ _ _ (by simp) hx.live (fun _ => hx.nonempty)
      (fun _ => hx.nonempty) hy.live, eo_eq hx.live hy.live]
  by_cases he : y = x
  · rw [decide_eq_true he, eo_ite_true]
    subst y
    rw [verdictEq (hv.symm.trans hw), combineSelf]
    exact ⟨.inl hy, hw⟩
  rw [decide_eq_false he, eo_ite_false]
  have hp : __eo_l_1___re_ac_merge (.UOp .re_union) x y = acList .union [x,y] := by
    cases hx <;> cases hy <;> cases j <;> first | contradiction | rfl
  have h := mergeDistinct (k := .union) (by decide) hx hy.live hv hw hp
  exact ⟨.inr h.1, h.2.2⟩

private theorem unionSuffix {x y : Term} {v w : Verdict}
    (hx : UnionShape x) (hy : Operand .concat y ∨ y = .UOp .re_none)
    (hv : __re_nullable x = v.eo) (hw : __re_nullable y = w.eo) :
    UnionShape (__re_ac_merge (.UOp .re_union) x y) ∧
      __re_nullable (__re_ac_merge (.UOp .re_union) x y) = (Verdict.combine .union v w).eo := by
  have ha (hx : Operand .concat x) : UnionShape (__re_ac_merge (.UOp .re_union) x y) ∧
      __re_nullable (__re_ac_merge (.UOp .re_union) x y) = (Verdict.combine .union v w).eo := by
    rcases hy with hy | rfl
    · exact unionPlain (by decide) hx hy hv hw
    have h := mergeOperand (k := .union) (by decide) (by decide) hx hv ⟨.empty, hw⟩
    exact ⟨.inr h.1, h.2.2⟩
  rcases hx with hx | hx
  · exact ha hx
  cases hx with
  | all => exact ha (.op _ (by decide))
  | empty =>
    have h : v = .value false := verdictEq (hv.symm.trans rfl)
    subst v
    have hy' : UnionShape y := hy.imp_right (by rintro rfl; exact .empty)
    cases y <;> exact ⟨hy', by cases w <;> exact hw⟩
  | list a xs h =>
    have he : __re_ac_merge (.UOp .re_union) (acList .union (a :: xs)) y =
        __eo_l_1___re_ac_merge (.UOp .re_union) y (acList .union (a :: xs)) := by
      rcases hy with hy | rfl
      · cases hy <;> rfl
      · rfl
    rw [he]
    have hm := mergeList (k := .union) (by decide) (by decide) hy h hw hv
    have hc : Verdict.combine .union v w = Verdict.combine .union w v := by
      cases v <;> cases w <;> simp [Verdict.combine, Bool.or_comm]
    rw [hc]
    exact ⟨.inr hm.1, hm.2.2⟩

/-- The derivative of a prefix followed by the original suffix. CPC
can merge it with the derivative obtained by skipping the prefix. -/
def Appended (t : Term) (v : Verdict) : Prop :=
  (Operand .concat t ∨ t = .UOp .re_none ∨ t = .Stuck) ∧ __re_nullable t = v.eo

theorem mergeUnion {x y : Term} {d r : Residual} {w : Verdict}
    (hd : Represents x d) (hy : Appended y w) (h : d.merge? .union (.composite w) = some r) :
    __re_nullable (__re_ac_merge (.UOp .re_union) x y) = r.test.eo := by
  obtain ⟨hy, hw⟩ := hy
  cases d with
  | empty =>
    cases h
    change x = _ at hd
    rw [hd]
    cases y <;> exact hw
  | composite => contradiction
  | operand j u =>
    rw [Residual.merge?] at h
    split at h
    · contradiction
    rename_i hj
    have ne : Binary.union ≠ j := by simpa using hj
    cases h
    obtain ⟨hx, hu⟩ := hd
    rcases hy with hy | rfl | rfl
    · exact (unionPlain ne hx hy hu hw).2
    · exact (mergeOperand (by decide) ne hx hu ⟨.empty, hw⟩).2.2
    · rw [__re_ac_merge.eq_3 _ _ (by simp) hx.live]
      cases w <;> cases hw
      cases u <;> rfl

/-- A merged union or intersection is never headed by concatenation.
Only an empty derivative can discard the suffix. -/
theorem Merged.append {k : Binary} (hk : k ≠ .concat) {t x y : Term} {v : Verdict} {w : Bool}
    (h : Merged k t v) (hw : __re_nullable (eoApp2 .re_concat x y) = .Boolean w) :
    Appended (__re_concat_merge t (eoApp2 .re_concat x y)) (Verdict.combine .concat v (.value w)) := by
  obtain ⟨ht, hv⟩ := h
  by_cases he : t = .UOp .re_none
  · subst t
    rw [__re_concat_merge.eq_4 _ (by simp [eoApp2]), show v = .value false from verdictEq (hv.symm.trans rfl)]
    exact ⟨.inr (.inl rfl), rfl⟩
  have hn (a b : Term) : t ≠ eoApp2 .re_concat a b := by
    cases ht with
    | list => cases k <;> first | contradiction | simp [acList, chain_cons, Binary.op, eoApp2]
    | _ => simp [eoApp2]
  rw [eoApp2] at hw ⊢
  rw [__re_concat_merge.eq_5 _ _ _ ht.live hn he]
  refine ⟨.inl (.binary _ _), ?_⟩
  rw [__re_nullable.eq_9, hv, hw]
  cases v <;> rfl

theorem mergeStep {k : Binary} (hk : k ≠ .concat) {x y : Term} {d v w : Residual}
    (hx : Represents x d) (hy : Folded k y w) (h : d.merge? k w = some v) :
    Folded k (__re_ac_merge (.UOp k.op) x y) v := by
  cases d with
  | empty =>
    change x = _ at hx
    subst x
    cases k with
    | concat => contradiction
    | union => cases h; rw [Binary.op, __re_ac_merge.eq_4 _ hy.1.live]; exact hy
    | inter => cases h; rw [Binary.op, __re_ac_merge.eq_5 _ hy.1.live]; exact ⟨.empty, rfl⟩
  | operand j u =>
    rw [Residual.merge?] at h
    split at h
    · contradiction
    rename_i hj
    cases h
    exact mergeOperand hk (by simpa using hj) hx.1 hx.2 ⟨hy.1, hy.2.test⟩
  | composite => contradiction

theorem mergeNil (k : Binary) (hk : k ≠ .concat) (c : Nat) :
    Folded k (__derivative (.String [c]) (encode k.nil)) (.identity k) := by
  cases k with
  | concat => contradiction
  | inter => exact ⟨.all, .op _ (by decide), rfl⟩
  | union => exact ⟨.empty, rfl⟩

private theorem concatResidual {d : Regex} {x y : Term} {tail : Thunk (Option Verdict)} {a : Residual}
    (ht : ∀ b, tail.get = some b → __re_nullable (eoApp2 .re_concat x y) = b.eo)
    (h : Residual.concat? d tail = some a) :
    Represents (__re_concat_merge (encode d) (eoApp2 .re_concat x y)) a ∧
    (Operand .concat (__re_concat_merge (encode d) (eoApp2 .re_concat x y)) ∨
      __re_concat_merge (encode d) (eoApp2 .re_concat x y) = .UOp .re_none) := by
  unfold Residual.concat? at h
  split at h
  · rename_i he
    cases h
    rw [beq_iff_eq.mp he, encode, __re_concat_merge.eq_4 _ (by simp [eoApp2])]
    exact ⟨rfl, .inr rfl⟩
  rename_i he
  split at h
  · contradiction
  rename_i hh
  have hm : encode d ≠ .UOp .re_none := fun e => he (beq_iff_eq.mpr (encode_inj e))
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hv := ht b hb
  rw [eoApp2] at hv ⊢
  rw [__re_concat_merge.eq_5 _ _ _ (encode_ne d) (noHead (Bool.eq_false_iff.mpr hh)) hm]
  refine ⟨⟨.binary _ _, ?_⟩, .inl (.binary _ _)⟩
  rw [__re_nullable.eq_9, nullableSound, hv]
  cases b <;> rfl

def ConcatOk (c : Nat) (t : Term) (r : ConcatResult) : Prop :=
  Represents (__derivative (.String [c]) t) r.residual ∧
  UnionShape (__derivative (.String [c]) t) ∧
  ∀ b, r.nullable.get = some b → __re_nullable t = b.eo

theorem concatStepOk {c : Nat} {a : Regex} {x y : Term} {r : ConcatResult}
    {tail : Thunk (Option Verdict)} {skip : Unit → Option ConcatResult}
    (ht : ∀ b, tail.get = some b → __re_nullable (eoApp2 .re_concat x y) = b.eo)
    (hs : ∀ s, skip () = some s → ConcatOk c (eoApp2 .re_concat x y) s)
    (h : concatStep? c a tail skip = some r) :
    ConcatOk c (eoApp2 .re_concat (encode a) (eoApp2 .re_concat x y)) r := by
  unfold concatStep? at h
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  unfold ConcatOk
  rw [eoApp2, __derivative.eq_3 _ _ _ (by simp), __re_nullable.eq_9, nullableSound, deriveSound c hd]
  split at h
  · rename_i hn
    obtain ⟨s, hskip, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hr, hu, hv⟩ := hs s hskip
    obtain ⟨ha, hy⟩ := concatResidual hv hl
    rw [hn, eo_ite_true]
    have hm := unionSuffix hu hy hr.test ha.test
    refine ⟨?_, hm.1, ?_⟩
    · generalize s.residual = u at hr hm ⊢
      cases u with
      | empty =>
        change __derivative _ _ = _ at hr
        have live := hy.elim Operand.live (by intro he; rw [he]; simp)
        rw [hr, __re_ac_merge.eq_4 _ live]
        exact ha
      | operand | composite => exact hm.2
    · intro b hb
      rw [hv b hb]
      cases b <;> rfl
  · rename_i hn
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨ha, hy⟩ := concatResidual ht hl
    rw [Bool.eq_false_iff.mpr hn, eo_ite_false]
    refine ⟨ha, hy.imp_right (by intro he; rw [he]; exact .empty), ?_⟩
    intro b hb
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [ht w hw]
    cases w <;> rfl

private theorem concatResultOk {c : Nat} {xs : List Node} {r : ConcatResult}
    (h : concatResult? c xs = some r) :
    ConcatOk c (AciProof.chain .re_concat (.Apply (.UOp .str_to_re) (.String []))
      (xs.map Node.toEo)) r := by
  induction xs generalizing r with
  | nil => simp [concatResult?] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [concatResult?] at h
    | cons y ys =>
      rw [concatResult?] at h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      rw [List.map_cons, chain_cons, decodeEo ha, List.map_cons, chain_cons]
      refine concatStepOk ?_ ?_ h
      · intro b hb
        have e := suffixNullable_sound hb
        rw [List.map_cons, chain_cons] at e
        exact e
      · intro s hs
        have e := ih hs
        rw [List.map_cons, chain_cons] at e
        exact e

private theorem mergeNodes {k : Binary} (hk : k ≠ .concat) (c : Nat) {xs : List Node}
    {ds : List Residual} {v : Residual} (hm : xs.mapM (residual? c) = some ds)
    (ih : ∀ x ∈ xs, ∀ d, residual? c x = some d → Represents (__derivative (.String [c]) x.toEo) d)
    (hv : mergeTests? k ds = some v) :
    Folded k (__derivative (.String [c]) (AciProof.chain k.op (encode k.nil) (xs.map Node.toEo))) v := by
  induction xs generalizing ds v with
  | nil => cases hm; cases hv; exact mergeNil k hk c
  | cons x xs next =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
    obtain ⟨d, hd, ds, hs, rfl⟩ := hm
    rw [mergeTests?] at hv
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
    have hl := ih x (by simp) d hd
    have hr := next hs (fun y hy => ih y (List.mem_cons_of_mem _ hy)) hw
    rw [List.map_cons, chain_cons]
    have deriv (x y : Term) : __derivative (.String [c]) (.Apply (.Apply (.UOp k.op) x) y) =
        __re_ac_merge (.UOp k.op) (__derivative (.String [c]) x) (__derivative (.String [c]) y) := by
      cases k <;> first | contradiction | rfl
    rw [deriv]
    exact mergeStep hk hl hr hv

private theorem mergeArray {k : Binary} (hk : k ≠ .concat) {kind : Kind}
    (shape : kind.eoShape = .rightAssocNil k.op (.const (encode k.nil))) (c : Nat)
    {cs : Array Node} {d : Residual}
    (ih : ∀ x, sizeOf x < sizeOf (Node.app (.kind kind) cs) →
      ∀ {a}, residual? c x = some a → Represents (__derivative (.String [c]) x.toEo) a)
    (h : (do
      if cs.size < 2 then none
      let ds ← cs.attach.toList.mapM fun x => residual? c x.1
      mergeTests? k ds) = some d) :
    Represents (__derivative (.String [c]) (Node.app (.kind kind) cs).toEo) d := by
  split at h
  · contradiction
  rename_i hn
  obtain ⟨ds, hm, h⟩ := Option.bind_eq_some_iff.mp h
  rw [toEo_chain_const shape (by omega)]
  have hmap : (cs.attach.toList.mapM (fun x => residual? c x.1)) = cs.toList.mapM (residual? c) := by
    calc
      _ = cs.attach.toList.unattach.mapM (residual? c) := (List.mapM_unattach (f := residual? c)).symm
      _ = _ := by simp [Array.toList_attach]
  rw [hmap] at hm
  refine (mergeNodes hk c hm ?_ h).2
  intro x hx a ha
  exact ih x (by
    have hsize := Array.sizeOf_lt_of_mem (show x ∈ cs by simpa using hx)
    simp [Node.app.sizeOf_spec]
    omega) ha

private theorem residual_sound (c : Nat) (n : Node) {d : Residual} (h : residual? c n = some d) :
    Represents (__derivative (.String [c]) n.toEo) d := by
  revert d
  apply (measure sizeOf).wf.induction n
  intro n ih d h
  rw [residual?.eq_def] at h
  split at h
  · rename_i r
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [toEo_spine1 (op := .re_comp) rfl, __derivative.eq_5 _ _ (by simp)]
    exact (ih r (by change sizeOf r < sizeOf (mkNode .REGEXP_COMPLEMENT #[r]); simp [mkNode]; omega) ha).neg
  · rename_i r
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [toEo_spine1 (op := .re_mult) rfl, __derivative.eq_6 _ _ (by simp)]
    exact Represents.star _ (ih r (by
      change sizeOf r < sizeOf (mkNode .REGEXP_STAR #[r]); simp [mkNode]; omega) ha)
  · rename_i x y xs
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [toEo_chain_const (op := .re_concat) (e := .Apply (.UOp .str_to_re) (.String [])) rfl (by simp)]
    exact (concatResultOk hr).1
  · exact mergeArray (k := .union) (by decide) rfl c ih h
  · exact mergeArray (k := .inter) (by decide) rfl c ih h
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [decodeEo ha, deriveSound c hu]
    exact ofRegex_sound _

theorem partialChar_sound (c : Nat) (n : Node) {v : Verdict} (h : partialChar? c n = some v) :
    __re_nullable (__derivative (.String [c]) n.toEo) = v.eo := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (residual_sound c n ha).test

private theorem singleEval {n : Node} {b : Bool} (hs : single? n = some (.value b)) :
    __eo_prog_str_in_re_eval (eqFormula n (mkBool b)) = eqFormula n (mkBool b) := by
  unfold single? at hs
  split at hs
  · rename_i c r
    rw [eqFormula, toEo_spine2 (op := .str_in_re) rfl, Node.toEo, Const.toEo, mkBool,
      Node.toEo, Const.toEo, eoApp2, __eo_prog_str_in_re_eval.eq_1,
      show __eo_is_str (.String [c]) = .Boolean true from rfl,
      requires_true, flatten [c] (by simp), charEval, partialChar_sound c r hs, Verdict.eo,
      requires_self (by simp)]
  · contradiction

/-- Every skipped membership check gets stuck at the first derivative,
independently of the proposed answer. -/
theorem blocked_stuck {n : Node} (h : blocked n = true) (m : Node) :
    __eo_prog_str_in_re_eval (eqFormula n m) = .Stuck := by
  unfold blocked at h
  split at h
  · rename_i c cs r
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    have hd := derivative_stuck c hr
    have he : r.toEo ≠ .UOp .re_none := by
      intro he
      rw [he] at hd
      change Term.UOp .re_none = .Stuck at hd
      cases hd
    have hf : __str_eval_str_in_re_rec (ofWord (c :: cs)) r.toEo = .Stuck := by
      by_cases hs : r.toEo = .Stuck
      · rw [hs]; rfl
      rw [show ofWord (c :: cs) = eoApp2 .str_concat (.String [c]) (ofWord cs) from rfl, eoApp2,
        __str_eval_str_in_re_rec.eq_5 _ _ _ hs he, hd, __str_eval_str_in_re_rec.eq_2 _ (word_ne _)]
    rw [eqFormula, toEo_spine2 (op := .str_in_re) rfl, Node.toEo, Const.toEo, eoApp2,
      __eo_prog_str_in_re_eval.eq_1, show __eo_is_str (.String (c :: cs)) = .Boolean true from rfl,
      requires_true, flatten (c :: cs) (of_decide_eq_true hl), hf]
    cases m.toEo <;> rfl
  · contradiction

private theorem eval {n m : Node} {input : List Nat × Regex} (hi : input? n = some input)
    (h : check input n m = true) : __eo_prog_str_in_re_eval (eqFormula n m) = eqFormula n m := by
  obtain ⟨hg, ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl, _ht⟩ := Bool.and_eq_true_iff.mp hg
  unfold input? at hi
  split at hi
  · rename_i w re
    cases hr : decode? re with
    | none => simp [hr] at hi
    | some r =>
      have hi' : (w, r) = input := by simpa [hr] using hi
      subst input
      change ((accepts? w r).map mkBool == some m) = true at ha
      cases hb : accepts? w r with
      | none => simp [hb] at ha
      | some b =>
        have hm : mkBool b = m := by simpa [hb, beq_iff_eq] using ha
        subst m
        let p := mkNode .STRING_IN_REGEXP #[.const (.string w), re]
        have hp : p.toEo = eoApp2 .str_in_re (.String w) re.toEo := by
          rw [show p.toEo = _ from toEo_k2 (op := .str_in_re) rfl _ _, toEo, Const.toEo]
          rfl
        have hf : (mkBool b).toEo = .Boolean b := by rw [mkBool, toEo, Const.toEo]
        change __eo_prog_str_in_re_eval (eqFormula p (mkBool b)) = eqFormula p (mkBool b)
        simp only [eqFormula, hp, hf, eoApp2]
        rw [__eo_prog_str_in_re_eval.eq_1, show __eo_is_str (.String w) = .Boolean true from rfl,
          requires_true, flatten w (of_decide_eq_true hl), decodeEo hr, acceptsSound hb, requires_self (by simp)]
  · cases hi

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (ReAtom.cmds n m) n m := by
  have ⟨ht, he⟩ : (eqNode n m).smtTypeF = .Bool ∧
      __eo_prog_str_in_re_eval (eqFormula n m) = eqFormula n m := by
    rcases h with ⟨input, hi, h⟩ | ⟨b, hs, rfl, ht⟩
    · exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2, eval hi h⟩
    · exact ⟨ht, singleEval hs⟩
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact (smtTypeF_eq _).symm.trans ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) he hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReComposite
