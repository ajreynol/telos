import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.Multiset
import TelosProofs.Core.Theory.Strings.WordChain
import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Strings.StrSplit
import TelosProofs.Core.Theory.Arith.ArithRed
import Std.Data.HashMap.Lemmas
import Batteries.Data.List.Perm

/-! The native deficit check implies that CPC's list erasures find a missing character. -/

open Eo Smtm SmtEval

namespace Telos.StrMultiset

open Node Template AciProof ArithRedProof QuantBinderProof WordChain

def Atom.term : Atom → Term
  | .char c => .String [c]
  | .opaque n => n.toEo

private def Atom.opaque? : Atom → Bool
  | .char _ => false
  | .opaque _ => true

private def stringTy : Term := .Apply (.UOp .Seq) (.UOp .Char)

def Atom.Good : Atom → Prop
  | .char c => termTy (.String [c]) = .Seq .Char
  | .opaque n => n.smtType = .Seq .Char ∧ ∀ w, n.toEo ≠ .String w

theorem Atom.ty {a : Atom} (h : a.Good) : termTy a.term = .Seq .Char := by
  cases a
  · exact h
  · exact h.1

private theorem notStuckOfTy {t : Term} (h : termTy t = .Seq .Char) : t ≠ .Stuck := by
  intro hs
  rw [hs, termTy_stuck] at h
  cases h

private theorem typeString [LogosFacts] {t : Term} (h : termTy t = .Seq .Char) : __eo_typeof t = stringTy := by
  apply LogosFacts.eo_typeof_of_smt
  · change termTy t ≠ .None
    rw [h]
    decide
  · exact LogosFacts.seq_type_wf (__eo_to_smt t) .Char (by change termTy t ≠ _; rw [h]; decide) h
  · exact h

private theorem countMap (as : List Atom) (a : Atom) : (counts as).getD a 0 = as.count a := by
  have go (as : List Atom) (m : Std.HashMap Atom Nat) :
      (as.foldl (fun m b => m.insert b (m.getD b 0 + 1)) m).getD a 0 = m.getD a 0 + as.count a := by
    induction as generalizing m with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.count_cons]
      by_cases h : b = a <;> simp [h, Ne.symm, Nat.add_assoc, Nat.add_comm]
  exact (go as {}).trans (by simp)

private theorem charCount {as : List Atom} (h : ∀ a ∈ as, a.Good) (c : Nat) :
    (as.map Atom.term).count (.String [c]) = as.count (.char c) := by
  simp only [List.count, List.countP_map, Function.comp_def]
  apply List.countP_congr
  intro a ha
  cases a with
  | char d => simp [Atom.term, beq_iff_eq]
  | «opaque» n =>
    have hn := (h (.opaque n) ha).2 [c]
    simp [Atom.term, beq_iff_eq, hn]

private theorem opaqueCount (hs : List Atom) (t : Term) (ht : ∀ c, t ≠ .String [c]) :
    ((hs.filter Atom.opaque?).map Atom.term).count t = (hs.map Atom.term).count t := by
  simp only [List.count, List.countP_map, Function.comp_def, List.countP_filter]
  apply List.countP_congr
  intro a _
  cases a with
  | char c => simp [Atom.opaque?, Atom.term, beq_iff_eq, Ne.symm (ht c)]
  | «opaque» n => simp [Atom.opaque?]

private theorem qualified (hs ns : List Atom) (h : hasDeficit hs ns = true)
    (hg : ∀ a ∈ hs ++ ns, a.Good) :
    (∃ c, (hs.map Atom.term).count (.String [c]) < (ns.map Atom.term).count (.String [c])) ∧
    ∀ t, (∀ c, t ≠ .String [c]) → (hs.map Atom.term).count t ≤ (ns.map Atom.term).count t := by
  obtain ⟨ho, hc⟩ := Bool.and_eq_true_iff.mp h
  have hgH (a) (ha : a ∈ hs) := hg a (List.mem_append_left _ ha)
  have hgN (a) (ha : a ∈ ns) := hg a (List.mem_append_right _ ha)
  constructor
  · obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hc
    cases a with
    | char c =>
      refine ⟨c, ?_⟩
      rw [charCount hgH, charCount hgN]
      change decide ((counts hs).getD (.char c) 0 < (counts ns).getD (.char c) 0) = true at ha
      simpa only [decide_eq_true_eq, countMap] using ha
    | «opaque» n => cases ha
  · intro t ht
    rw [← opaqueCount hs t ht, ← opaqueCount ns t ht]
    have hsub : List.Subperm (hs.filter Atom.opaque?) (ns.filter Atom.opaque?) := by
      apply List.subperm_ext_iff.mpr
      intro a ha
      obtain ⟨ham, haw⟩ := List.mem_filter.mp ha
      cases a with
      | char c => cases haw
      | «opaque» n =>
        have hcount := List.all_eq_true.mp ho (.opaque n) ham
        change decide ((counts hs).getD (.opaque n) 0 ≤ (counts ns).getD (.opaque n) 0) = true at hcount
        rw [List.count_filter haw, List.count_filter haw]
        simpa only [decide_eq_true_eq, countMap] using hcount
    obtain ⟨ws, hw₁, hw₂⟩ := hsub
    exact (show List.Subperm ((hs.filter Atom.opaque?).map Atom.term) ((ns.filter Atom.opaque?).map Atom.term) from
      ⟨ws.map Atom.term, hw₁.map _, hw₂.map _⟩).count_le t

private def typedNil : Term := .Apply (.UOp ._at__at_TypedList_nil) stringTy

private def typedList (xs : List Term) : Term := chain ._at__at_TypedList_cons typedNil xs

private def strList (xs : List Term) : Term := chain .str_concat WordChain.empty xs

private theorem typedOp : ListOp ._at__at_TypedList_cons typedNil :=
  ⟨rfl, fun _ _ _ => rfl, by simp [typedNil], by simp [typedNil]⟩

private theorem typedNe (xs : List Term) : typedList xs ≠ .Stuck := chain_ne typedOp _

private theorem typedInj {xs ys : List Term} (h : typedList xs = typedList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [typedList, typedNil, chain, eoRightAssocNil, eoApp2]
  | cons x xs ih =>
    cases ys with
    | nil => simp [typedList, typedNil, chain, eoRightAssocNil, eoApp2] at h
    | cons y ys =>
      change Term.Apply (Term.Apply (.UOp ._at__at_TypedList_cons) x) (typedList xs) =
        Term.Apply (Term.Apply (.UOp ._at__at_TypedList_cons) y) (typedList ys) at h
      simp only [Term.Apply.injEq, true_and] at h
      rw [h.1, ih h.2]

private theorem typedErase {a : Term} (ha : a ≠ .Stuck) (xs : List Term)
    (hx : ∀ x ∈ xs, x ≠ .Stuck) :
    __eo_list_erase (.UOp ._at__at_TypedList_cons) (typedList xs) a = typedList (xs.erase a) := by
  rw [__eo_list_erase, show __eo_is_list _ (typedList xs) = .Boolean true from is_list typedOp _, requires_true]
  induction xs with
  | nil => rw [show ([] : List Term).erase a = [] from rfl]; exact
      __eo_list_erase_rec.eq_4 _ _ (typedNe []) (by simp [typedList, typedNil, chain, eoRightAssocNil]) ha
  | cons x xs ih =>
    change __eo_list_erase_rec (.Apply (.Apply (.UOp ._at__at_TypedList_cons) x) (typedList xs)) a = _
    rw [__eo_list_erase_rec.eq_3 _ _ _ _ ha, eo_eq (hx x (by simp)) ha, ih (fun y hy => hx y (by simp [hy])),
      List.erase_cons]
    by_cases he : x = a
    · rw [decide_eq_true he.symm, eo_ite_true, ite_eq_left (beq_iff_eq.mpr he)]
    · rw [decide_eq_false (Ne.symm he), eo_ite_false,
        ite_eq_right (show ¬ (x == a) = true by simpa only [beq_iff_eq] using he), mk_apply (by simp) (typedNe _)]
      rfl

private def subtract (xs : List Term) (nr : List Term) : List Term → List Term × List Term
  | [] => (xs, nr)
  | a :: as => subtract (xs.erase a) (if a ∈ xs then nr else a :: nr) as

private theorem subtractCounts (xs nr as : List Term) (a : Term) :
    (subtract xs nr as).1.count a = xs.count a - as.count a ∧
      (subtract xs nr as).2.count a = nr.count a + (as.count a - xs.count a) := by
  induction as generalizing xs nr with
  | nil => simp [subtract]
  | cons b bs ih =>
    rw [subtract, List.count_cons]
    obtain ⟨hx, hn⟩ := ih (xs.erase b) (if b ∈ xs then nr else b :: nr)
    rw [hx, hn, List.count_erase]
    by_cases h : b = a
    · subst b
      by_cases hp : a ∈ xs
      · have ht := List.count_pos_iff.mpr hp
        simp only [beq_self_eq_true, ite_true, ite_eq_left hp]
        omega
      · have hz := List.count_eq_zero_of_not_mem hp
        simp only [beq_self_eq_true, ite_true, ite_eq_right hp, List.count_cons, hz]
        omega
    · simp only [beq_iff_eq, h, ite_false]
      by_cases hm : b ∈ xs <;> simp [h, hm]

private def StringTerms (xs : List Term) : Prop := ∀ x ∈ xs, termTy x = .Seq .Char

private theorem subtractTypes (xs nr as : List Term) (hx : StringTerms xs) (hr : StringTerms nr)
    (ha : StringTerms as) : StringTerms (subtract xs nr as).1 ∧ StringTerms (subtract xs nr as).2 := by
  induction as generalizing xs nr with
  | nil => exact ⟨hx, hr⟩
  | cons a as ih =>
    rw [subtract]
    refine ih _ _ (fun t ht => hx t (List.erase_sublist.subset ht)) ?_ (fun t ht => ha t (by simp [ht]))
    split
    · exact hr
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · exact ha _ (by simp)
      · exact hr _ hm

private theorem strictEval (xs nr as : List Term) (hx : StringTerms xs) (ha : StringTerms as) :
    __str_is_multiset_subset_strict (strList as) (typedList xs) (typedList nr) =
    __str_is_multiset_subset_strict_done (typedList (subtract xs nr as).1) (typedList (subtract xs nr as).2) := by
  induction as generalizing xs nr with
  | nil =>
    change __str_is_multiset_subset_strict WordChain.empty (typedList xs) (typedList nr) = _
    rw [__str_is_multiset_subset_strict.eq_5 _ _ _ (by simp) (by simp) (typedNe _) (typedNe _),
      show __str_is_empty WordChain.empty = .Boolean true from rfl, eo_ite_true]
    rfl
  | cons a as ih =>
    have ha' := notStuckOfTy (ha a (by simp))
    change __str_is_multiset_subset_strict (.Apply (.Apply (.UOp .str_concat) a) (strList as))
      (typedList xs) (typedList nr) = _
    rw [__str_is_multiset_subset_strict.eq_4 _ _ _ _ (typedNe _) (typedNe _),
      typedErase ha' xs (fun t ht => notStuckOfTy (hx t ht)), eo_eq (typedNe _) (typedNe _), subtract]
    by_cases he : a ∈ xs
    · have hn : typedList (xs.erase a) ≠ typedList xs := by
        intro hh
        have hl := congrArg List.length (typedInj hh)
        rw [List.length_erase_of_mem he] at hl
        have hpos := List.length_pos_of_mem he
        omega
      rw [decide_eq_false hn, eo_ite_false, ite_eq_left he]
      exact ih _ _ (fun t ht => hx t (List.erase_sublist.subset ht)) (fun t ht => ha t (by simp [ht]))
    · have hn : xs.erase a = xs := List.erase_of_not_mem he
      rw [congrArg typedList hn, decide_eq_true rfl, eo_ite_true, ite_eq_right he, hn]
      exact ih xs (a :: nr) hx (fun t ht => ha t (by simp [ht]))

private def literal : Term → Bool
  | .String _ => true
  | _ => false

private theorem isLiteral (t : Term) : __eo_is_str t = .Boolean (literal t) := by
  cases t <;> rfl

private theorem distinctEval (s : Term) (hs : s ≠ .Stuck) (xs : List Term)
    (hx : ∀ x ∈ xs, ∃ c, x = Term.String [c]) :
    __are_distinct_terms_list_rec s (typedList xs) stringTy =
      .Boolean (xs.all fun x => !(x == s) && literal s) := by
  induction xs with
  | nil =>
    change __are_distinct_terms_list_rec s (.Apply (.UOp ._at__at_TypedList_nil) stringTy) stringTy = _
    rw [__are_distinct_terms_list_rec.eq_4 _ _ _ hs (by simp [stringTy]), eo_eq_self (by simp [stringTy]),
      requires_true]
    rfl
  | cons a as ih =>
    obtain ⟨c, rfl⟩ := hx a (by simp)
    change __are_distinct_terms_list_rec s (.Apply (.Apply (.UOp ._at__at_TypedList_cons) (.String [c]))
      (typedList as)) stringTy = _
    have hd : __are_distinct_terms_type s (.String [c]) stringTy =
        __eo_and (__eo_is_str s) (__eo_is_str (.String [c])) :=
      __are_distinct_terms_type.eq_6 _ _ hs (by simp)
    rw [__are_distinct_terms_list_rec.eq_3 _ _ _ _ hs (by simp [stringTy]), eo_eq hs (by simp),
      hd, isLiteral s, show __eo_is_str (.String [c]) = .Boolean true from rfl, ih (fun y hy => hx y (by simp [hy]))]
    by_cases hc : Term.String [c] = s <;> cases hl : literal s <;>
      simp [hc, __eo_and, native_and, __eo_ite, native_ite, native_teq]

private theorem doneTrue [LogosFacts] (xs nr : List Term) (c : Nat) (hc : Term.String [c] ∈ nr)
    (hAbs : Term.String [c] ∉ xs) (hx : ∀ x ∈ xs, ∃ d, x = Term.String [d]) (hr : StringTerms nr) :
    __str_is_multiset_subset_strict_done (typedList xs) (typedList nr) = .Boolean true := by
  induction nr with
  | nil => simp at hc
  | cons a as ih =>
    have ha := hr a (by simp)
    change __str_is_multiset_subset_strict_done (typedList xs)
      (.Apply (.Apply (.UOp ._at__at_TypedList_cons) a) (typedList as)) = _
    rw [__str_is_multiset_subset_strict_done.eq_3 _ _ _ (typedNe _), typeString ha,
      distinctEval a (notStuckOfTy ha) xs hx]
    rcases List.mem_cons.mp hc with he | hm
    · subst a
      have hh : (xs.all fun x => !(x == Term.String [c]) && literal (.String [c])) = true := by
        apply List.all_eq_true.mpr
        intro x hx'
        have hne : x ≠ .String [c] := by intro he; subst x; exact hAbs hx'
        simp [literal, beq_false_of_ne hne]
      rw [hh]
      rfl
    · obtain ⟨lenOne, hlen⟩ : ∃ b, __eo_is_eq (__str_value_len a) (.Numeral 1) = .Boolean b := ⟨_, rfl⟩
      rw [hlen, ih hm (fun t ht => hr t (by simp [ht]))]
      cases lenOne <;> cases (xs.all fun x => !(x == a) && literal a) <;> rfl

private theorem strict_of_deficit [LogosFacts] (hs ns : List Atom) (hg : ∀ a ∈ hs ++ ns, a.Good)
    (h : hasDeficit hs ns = true) :
    __str_is_multiset_subset_strict (strList (ns.map Atom.term)) (typedList (hs.map Atom.term))
      typedNil = .Boolean true := by
  obtain ⟨⟨c, hc⟩, ho⟩ := qualified hs ns h hg
  let xs := hs.map Atom.term
  let as := ns.map Atom.term
  have hx : StringTerms xs := fun t ht => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact Atom.ty (hg a (List.mem_append_left _ ha))
  have ha : StringTerms as := fun t ht => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact Atom.ty (hg a (List.mem_append_right _ ha))
  change __str_is_multiset_subset_strict (strList as) (typedList xs) (typedList []) = _
  rw [strictEval xs [] as hx ha]
  have hRec := subtractCounts xs [] as (.String [c])
  have hNone : Term.String [c] ∉ (subtract xs [] as).1 := by
    apply List.count_eq_zero.mp
    rw [hRec.1]
    exact Nat.sub_eq_zero_of_le (Nat.le_of_lt hc)
  have hMiss : Term.String [c] ∈ (subtract xs [] as).2 := by
    apply List.count_pos_iff.mp
    rw [hRec.2, List.count_nil, Nat.zero_add]
    exact Nat.sub_pos_of_lt hc
  refine doneTrue _ _ c hMiss hNone ?_ (subtractTypes xs [] as hx (by simp [StringTerms]) ha).2
  intro t ht
  by_contra hn
  push Not at hn
  have hh : 0 < (subtract xs [] as).1.count t := List.count_pos_iff.mpr ht
  rw [(subtractCounts xs [] as t).1, Nat.sub_eq_zero_of_le (ho t hn)] at hh
  cases hh

/-! ## Relating the decoded atoms to CPC's lists -/

private def Describes (over : Bool) (t : Term) (as : List Atom) : Prop :=
  (∀ a ∈ as, a.Good) ∧
    if over then __str_multiset_overapprox t = typedList (as.map Atom.term)
    else
      __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) t) = strList (as.map Atom.term) ∧
      ∀ tail ts, __str_flatten tail = strList ts →
        __str_flatten (eoApp2 .str_concat t tail) = strList (as.map Atom.term ++ ts)

private theorem stringOfCheck {n : Node} (h : isString n = true) : termTy n.toEo = .Seq .Char :=
  checkedType_sound (t := .string) (beq_iff_eq.mp h)

private def head : Term → Term
  | .Apply f _ => head f
  | t => t

private def GoodHead (over : Bool) : Term → Prop
  | .UConst .. | .Var .. | .UOp2 .. | .UOp3 .. | .DtSel .. => True
  | .UOp op => op ≠ .str_concat ∧ (over = true → op ≠ .str_substr ∧ op ≠ .str_replace)
  | _ => False

private theorem headFold (t : Term) (xs : List Term) : head (xs.foldl Term.Apply t) = head t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a as ih => exact ih (.Apply t a)

private theorem opaqueKindShape {over : Bool} {k : Kind} (h : opaqueKind over k = true) :
    ∃ op arity, k.eoShape = .spine (.UOp op) arity ∧ GoodHead over (.UOp op) := by
  cases k <;> simp [opaqueKind] at h
  all_goals refine ⟨_, _, rfl, ?_⟩; simp_all [GoodHead]

private theorem opaqueSpine {over : Bool} {op : Term} {arity : Arity} {xs : List Term}
    (h : GoodHead over (head op)) (ht : termTy ((AppShape.spine op arity).toEo xs) = .Seq .Char) :
    GoodHead over (head ((AppShape.spine op arity).toEo xs)) := by
  rw [AppShape.toEo] at ht ⊢
  split at ht
  next hau => rw [ite_eq_left hau, headFold]; exact h
  next => rw [termTy_stuck] at ht; cases ht

private theorem skolemHead (over : Bool) (id : SkolemId) (xs : List Term)
    (ht : termTy (id.toEo xs) = .Seq .Char) : GoodHead over (head (id.toEo xs)) := by
  cases id <;> simp only [SkolemId.toEo, SkolemId.eoShape] at ht ⊢
  all_goals first
    | (exact opaqueSpine (by simp [head, GoodHead]) ht)
    | (split at ht <;> first | trivial | contradiction | (simp [AppShape.toEo, termTy_stuck] at ht))

private theorem opaqueHead {over : Bool} {n : Node} (h : opaqueNode over n = true)
    (ht : termTy n.toEo = .Seq .Char) : GoodHead over (head n.toEo) := by
  unfold opaqueNode at h
  split at h
  · rw [toEo]; trivial
  · rw [toEo]; trivial
  · rw [toEo] at ht ⊢
    exact skolemHead over _ _ ht
  · rename_i k cs
    obtain ⟨op, arity, hs, hh⟩ := opaqueKindShape h
    rw [toEo_app, Op.eoShape, hs] at ht ⊢
    exact opaqueSpine hh ht
  · rw [toEo_app, Op.eoShape, toEo, nodeEoShape] at ht ⊢
    simp only [isFnSkolemTerm, Bool.false_eq_true, ite_false] at ht ⊢
    exact opaqueSpine trivial ht
  · rw [toEo_app, Op.eoShape, toEo, nodeEoShape] at ht ⊢
    simp only [isFnSkolemTerm, Bool.false_eq_true, ite_false] at ht ⊢
    exact opaqueSpine trivial ht
  · rw [toEo_app, Op.eoShape, toEo, Const.toEo, nodeEoShape] at ht ⊢
    exact opaqueSpine trivial ht
  · cases h

private theorem noString {over : Bool} {t : Term} (h : GoodHead over (head t)) (w : List Nat) : t ≠ .String w := by
  intro ht
  rw [ht] at h
  exact h

private theorem noConcat {over : Bool} {t : Term} (h : GoodHead over (head t)) (a b : Term) :
    t ≠ eoApp2 .str_concat a b := by
  intro ht
  rw [ht] at h
  exact h.1 rfl

private theorem noSubstr {t : Term} (h : GoodHead true (head t)) (a b c : Term) :
    t ≠ .Apply (eoApp2 .str_substr a b) c := by
  intro ht
  rw [ht] at h
  exact (h.2 rfl).1 rfl

private theorem noReplace {t : Term} (h : GoodHead true (head t)) (a b c : Term) :
    t ≠ .Apply (eoApp2 .str_replace a b) c := by
  intro ht
  rw [ht] at h
  exact (h.2 rfl).2 rfl

private theorem notEmpty {over : Bool} {t : Term} (h : GoodHead over (head t)) (ht : t ≠ .Stuck) :
    __str_is_empty t = .Boolean false := by
  unfold __str_is_empty
  split
  · exact False.elim (ht rfl)
  · exact False.elim h
  · exact False.elim h
  · rfl

private theorem notStringNil {over : Bool} {t : Term} (h : GoodHead over (head t)) (ht : t ≠ .Stuck) :
    __eo_is_list_nil (.UOp .str_concat) t = .Boolean false := by
  rw [__eo_is_list_nil.eq_15 _ ht, __eo_is_list_nil_str_concat.eq_3 _ ht (by intro T hT; rw [hT] at h; exact h),
    eo_eq ht (by simp), decide_eq_false (Ne.symm (noString h []))]

private theorem notList {over : Bool} {t : Term} (h : GoodHead over (head t)) (ht : t ≠ .Stuck) :
    __eo_is_list (.UOp .str_concat) t = .Boolean false := by
  rw [__eo_is_list.eq_3 _ _ (by simp) ht]
  have hg : __eo_get_nil_rec (.UOp .str_concat) t = .Stuck := by
    unfold __eo_get_nil_rec
    split
    · contradiction
    · exact False.elim (ht rfl)
    · rename_i f x y _
      have hf : f ≠ .UOp .str_concat := by intro he; subst f; exact h.1 rfl
      simp [__eo_requires, native_ite, native_teq, Ne.symm hf]
    · rw [notStringNil h ht]
      rfl
  rw [hg]
  rfl

theorem opaqueGood {n : Node} (h : opaqueNode false n = true) (ht : isString n = true) :
    (Atom.opaque n).Good :=
  ⟨stringOfCheck ht, noString (opaqueHead h (stringOfCheck ht))⟩

theorem opaqueLengthCode {n : Node} (h : (Atom.opaque n).Good) :
    __eo_len n.toEo = .Stuck ∧ __eo_to_z n.toEo = .Stuck := by
  obtain ⟨ty, hn⟩ := h
  change termTy n.toEo = _ at ty
  generalize he : n.toEo = t at ty ⊢
  cases t <;> try exact ⟨rfl, rfl⟩
  all_goals first
    | (rw [termTy_numeral] at ty; cases ty)
    | (rw [termTy_rational] at ty; cases ty)
    | exact (hn _ he).elim
    | (rw [termTy_binary, native_ite] at ty; split at ty <;> cases ty)

theorem symbolicTests {n : Node} (h : symbolicWord n = true) :
    __eo_len n.toEo = .Stuck ∧ __eo_to_z n.toEo = .Stuck := by
  unfold symbolicWord at h
  split at h
  · rename_i cs
    have hs := of_decide_eq_true h
    rw [toEo_ra (op := .str_concat) (nil := .typed) rfl hs]
    cases he : cs.toList with
    | nil => simp [show cs = #[] by simpa using he] at hs
    | cons => exact ⟨rfl, rfl⟩
  · obtain ⟨ho, ht⟩ := Bool.and_eq_true_iff.mp h
    exact opaqueLengthCode (opaqueGood ho ht)

private theorem opaqueIntro [LogosFacts] {n : Node} (h : opaqueNode false n = true)
    (ht : termTy n.toEo = .Seq .Char) :
    __eo_list_singleton_intro (.UOp .str_concat) n.toEo = strList [n.toEo] := by
  rw [__eo_list_singleton_intro, notList (opaqueHead h ht) (notStuckOfTy ht), eo_ite_false, typeString ht]
  rfl

private theorem opaqueDesc [LogosFacts] (over : Bool) (n : Node) (h : opaqueNode over n = true)
    (ht : termTy n.toEo = .Seq .Char) : Describes over n.toEo [.opaque n] := by
  have hh := opaqueHead h ht
  have hn := notStuckOfTy ht
  have he := typeString ht
  have hns := notEmpty hh hn
  have hword : __eo_is_str n.toEo = .Boolean false := by
    have hl : literal n.toEo = false := by
      generalize e : n.toEo = t
      cases t <;> try rfl
      exact False.elim (noString hh _ e)
    rw [isLiteral, hl]
  have hAtom : (Atom.opaque n).Good := ⟨ht, noString hh⟩
  refine ⟨by simpa using hAtom, ?_⟩
  cases over
  · have hPush (tail : Term) (ts : List Term) (htail : __str_flatten tail = strList ts) :
        __str_flatten (eoApp2 .str_concat n.toEo tail) = strList (n.toEo :: ts) := by
      rw [eoApp2, __str_flatten.eq_3 _ _ (noConcat hh), hword, eo_ite_false, htail,
        mk_apply (by simp) (show strList ts ≠ .Stuck from chain_ne WordChain.listOp ts)]
      rfl
    change __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) n.toEo) = strList [n.toEo] ∧ _
    constructor
    · rw [opaqueIntro h ht]
      exact hPush _ [] rfl
    · exact hPush
  · change __str_multiset_overapprox n.toEo = typedList [n.toEo]
    rw [__str_multiset_overapprox.eq_5 _ hn (noConcat hh) (noSubstr hh) (noReplace hh),
      hns, eo_ite_false, hword, eo_ite_false, he]
    rfl

/-- An opaque string forms one component both before and after CPC flattening. -/
theorem opaqueSingleton [LogosFacts] {n : Node} (h : opaqueNode false n = true) (ht : isString n = true) :
    __eo_list_singleton_intro (.UOp .str_concat) n.toEo = strList [n.toEo] ∧
      __str_flatten (strList [n.toEo]) = strList [n.toEo] := by
  have he := opaqueIntro h (stringOfCheck ht)
  exact ⟨he, he ▸ (opaqueDesc false n h (stringOfCheck ht)).2.1⟩

private theorem overWord (w : List Nat) : __str_multiset_overapprox_word (ofWord w) =
    typedList (w.map fun c => .String [c]) := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change __str_multiset_overapprox_word (eoApp2 .str_concat (.String [c]) (ofWord cs)) = _
    rw [eoApp2, __str_multiset_overapprox_word.eq_2, ih, mk_apply (by simp) (typedNe _)]
    rfl

private theorem wordDesc (over : Bool) (w : List Nat) (hl : (w.length : Int) < 4294967296)
    (ht : termTy (.String w) = .Seq .Char) : Describes over (.String w) (w.map Atom.char) := by
  have hGood : ∀ a ∈ w.map Atom.char, a.Good := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have hw : native_string_valid w = true := by rw [termTy_string, native_ite] at ht; split at ht <;> simp_all
    have hC := List.all_eq_true.mp hw c hc
    change termTy (.String [c]) = _
    rw [termTy_string]
    change native_ite (native_char_valid c && true) _ _ = _
    rw [hC]
    rfl
  refine ⟨hGood, ?_⟩
  cases over
  · change __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (.String w)) =
        strList ((w.map Atom.char).map Atom.term) ∧ _
    simp only [List.map_map, Function.comp_def, Atom.term]
    exact ⟨flatten w hl, fun tail ts h => flattenCons w hl tail ts h⟩
  · change __str_multiset_overapprox (.String w) = typedList ((w.map Atom.char).map Atom.term)
    cases w with
    | nil => rfl
    | cons c cs =>
      rw [__str_multiset_overapprox.eq_5 _ (by simp) (by simp) (by simp) (by simp),
        show __str_is_empty (.String (c :: cs)) = .Boolean false from rfl, eo_ite_false,
        show __eo_is_str (.String (c :: cs)) = .Boolean true from rfl, eo_ite_true, flatten _ hl, overWord]
      simp only [List.map_map, Function.comp_def, Atom.term]

private theorem typedAppend (xs ys : List Term) :
    __eo_list_concat (.UOp ._at__at_TypedList_cons) (typedList xs) (typedList ys) = typedList (xs ++ ys) := by
  unfold typedList
  rw [__eo_list_concat, get_nil typedOp, get_nil typedOp, eo_eq_self (by simp [typedNil]), requires_true,
    concat_rec typedOp]

private theorem descChain {over : Bool} {ts : List Term} {as : List (List Atom)}
    (h : List.Forall₂ (Describes over) ts as) :
    (∀ a ∈ as.flatten, a.Good) ∧
      (if over then __str_multiset_overapprox (strList ts) = typedList (as.flatten.map Atom.term)
        else __str_flatten (strList ts) = strList (as.flatten.map Atom.term)) := by
  induction h with
  | nil =>
    refine ⟨by simp, ?_⟩
    cases over <;> rfl
  | @cons t bs ts as hb ht ih =>
    obtain ⟨hg, hl⟩ := ih
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with hm | hm
      · exact hb.1 a hm
      · exact hg a hm
    · cases over
      · change __str_flatten (eoApp2 .str_concat t (strList ts)) = strList ((bs ++ as.flatten).map Atom.term)
        rw [List.map_append]
        exact hb.2.2 _ _ hl
      · change __str_multiset_overapprox (eoApp2 .str_concat t (strList ts)) =
          typedList ((bs ++ as.flatten).map Atom.term)
        rw [List.map_append, eoApp2, __str_multiset_overapprox.eq_2, hb.2, hl, typedAppend]

private theorem catDesc {over : Bool} {cs : Array Node} {as : List (List Atom)} (hs : 2 ≤ cs.size)
    (ht : termTy (Node.app (.kind .STRING_CONCAT) cs).toEo = .Seq .Char)
    (h : List.Forall₂ (Describes over) (cs.toList.map Node.toEo) as) :
    Describes over (Node.app (.kind .STRING_CONCAT) cs).toEo as.flatten := by
  have hcat := (toEo_chain (k := .STRING_CONCAT) (op := .str_concat) (nil := .typed)
    (e := WordChain.empty) (R := fun t => termTy t = .Seq .Char) rfl
    (fun x hx => by rw [Nil.eval, typedNil_eq, hx]; rfl)
    (fun x y hx => by rw [termTy_str_concat] at hx; exact StrSplitProof.seq_op_2_char hx) hs ht).1
  rw [hcat]
  obtain ⟨hg, hf⟩ := descChain h
  refine ⟨hg, ?_⟩
  cases over
  · let xs := cs.toList.map Node.toEo
    have hn : xs ≠ [] := by
      intro he
      have he' := congrArg List.length he
      simp only [xs, List.length_map, Array.length_toList, List.length_nil] at he'
      omega
    change __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) (strList xs)) = _ ∧ _
    constructor
    · rw [__eo_list_singleton_intro, show __eo_is_list (.UOp .str_concat) (strList xs) = .Boolean true from
        is_list WordChain.listOp xs, eo_ite_true]
      exact hf
    · intro tail ws hw
      change __str_flatten (eoApp2 .str_concat (strList xs) tail) = _
      have he : __str_flatten (strList xs) = strList (as.flatten.map Atom.term) := hf
      cases hxs : xs with
      | nil => exact False.elim (hn hxs)
      | cons t ts =>
        rw [hxs] at he
        change __str_flatten (eoApp2 .str_concat (eoApp2 .str_concat t (strList ts)) tail) = _
        rw [eoApp2, eoApp2, __str_flatten.eq_2,
          show __str_flatten (.Apply (.Apply (.UOp .str_concat) t) (strList ts)) = _ from he, hw]
        exact appendChains _ _
  · exact hf

private theorem collectDesc {over : Bool} {xs : List Node} {tail out : List Atom}
    (h : xs.foldrM (atomsInto? over) tail = some out)
    (ih : ∀ x ∈ xs, ∀ rest result, atomsInto? over x rest = some result →
      ∃ bs, result = bs ++ rest ∧ Describes over x.toEo bs) :
    ∃ as, out = as.flatten ++ tail ∧ List.Forall₂ (Describes over) (xs.map Node.toEo) as := by
  induction xs generalizing out with
  | nil => cases h; exact ⟨[], rfl, .nil⟩
  | cons x xs next =>
    cases ht : xs.foldrM (atomsInto? over) tail with
    | none => simp [List.foldrM_cons, ht] at h
    | some rest =>
      have hx : atomsInto? over x rest = some out := by simpa [List.foldrM_cons, ht] using h
      obtain ⟨bs, hb, hd⟩ := ih x (by simp) _ _ hx
      obtain ⟨bss, hr, hs⟩ := next ht fun y hy => ih y (by simp [hy])
      exact ⟨bs :: bss, by simp [hb, hr, List.append_assoc], .cons hd hs⟩

private theorem atomsIntoDesc [LogosFacts] (over : Bool) (n : Node) (tail out : List Atom)
    (h : atomsInto? over n tail = some out) :
    ∃ as, out = as ++ tail ∧ Describes over n.toEo as := by
  revert tail out
  apply (measure sizeOf).wf.induction n
  intro t ih tail out h
  rw [atomsInto?.eq_def] at h
  split at h
  · rename_i w
    split at h
    next hw =>
      cases h
      obtain ⟨hl, ht⟩ := Bool.and_eq_true_iff.mp hw
      have hty := stringOfCheck ht
      rw [toEo, Const.toEo] at hty ⊢
      exact ⟨_, rfl, wordDesc over w (of_decide_eq_true hl) hty⟩
    next => cases h
  · rename_i cs
    split at h
    next hc =>
      obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hc
      have hMap : (cs.attach.toList.foldrM (fun c rest => atomsInto? over c.1 rest) tail) =
          cs.toList.foldrM (atomsInto? over) tail := by
        calc
          _ = cs.attach.toList.unattach.foldrM (atomsInto? over) tail :=
            (List.foldrM_unattach (f := atomsInto? over)).symm
          _ = _ := by simp [Array.toList_attach]
      rw [hMap] at h
      have hRec (x : Node) (hx : x ∈ cs.toList) (rest result : List Atom)
          (hr : atomsInto? over x rest = some result) :=
        ih x (by
          have hm : x ∈ cs := by simpa using hx
          have hsz := Array.sizeOf_lt_of_mem hm
          change sizeOf x < sizeOf (Node.app (.kind .STRING_CONCAT) cs)
          simp [Node.app.sizeOf_spec]
          omega) rest result hr
      obtain ⟨bs, he, hd⟩ := collectDesc h hRec
      exact ⟨bs.flatten, he, catDesc (of_decide_eq_true hs) (stringOfCheck ht) hd⟩
    next => cases h
  · rename_i s i l
    cases over
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h
      next ht =>
        cases h
        exact ⟨_, rfl, opaqueDesc false _ rfl (stringOfCheck ht)⟩
      next => cases h
    · obtain ⟨bs, he, hh⟩ := ih s (by
        change sizeOf s < sizeOf (Node.app (.kind .STRING_SUBSTR) #[s, i, l])
        simp [Node.app.sizeOf_spec]; omega) tail out h
      refine ⟨bs, he, hh.1, ?_⟩
      change __str_multiset_overapprox (mkNode .STRING_SUBSTR #[s, i, l]).toEo = _
      rw [toEo_k3 (op := .str_substr) rfl, __str_multiset_overapprox.eq_3]
      exact hh.2
  · rename_i s q r
    cases over
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h
      next ht =>
        cases h
        exact ⟨_, rfl, opaqueDesc false _ rfl (stringOfCheck ht)⟩
      next => cases h
    · cases hr : atomsInto? true r tail with
      | none => simp [hr] at h
      | some rest =>
        have hs : atomsInto? true s rest = some out := by simpa [hr] using h
        obtain ⟨ss, he, hS⟩ := ih s (by
          change sizeOf s < sizeOf (Node.app (.kind .STRING_REPLACE) #[s, q, r])
          simp [Node.app.sizeOf_spec]; omega) rest out hs
        obtain ⟨rs, ht, hR⟩ := ih r (by
          change sizeOf r < sizeOf (Node.app (.kind .STRING_REPLACE) #[s, q, r])
          simp [Node.app.sizeOf_spec]; omega) tail rest hr
        refine ⟨ss ++ rs, by rw [he, ht, List.append_assoc], ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hS.1 x hx
          · exact hR.1 x hx
        · change __str_multiset_overapprox (mkNode .STRING_REPLACE #[s, q, r]).toEo = _
          rw [toEo_k3 (op := .str_replace) rfl, __str_multiset_overapprox.eq_4, hS.2, hR.2,
            List.map_append, typedAppend]
  · split at h
    next ht =>
      cases h
      obtain ⟨hn, hType⟩ := Bool.and_eq_true_iff.mp ht
      exact ⟨_, rfl, opaqueDesc over _ hn (stringOfCheck hType)⟩
    next => cases h

private theorem atomsDesc [LogosFacts] (over : Bool) (n : Node) (as : List Atom)
    (h : atoms? over n = some as) : Describes over n.toEo as := by
  obtain ⟨bs, he, hd⟩ := atomsIntoDesc over n [] as h
  simpa [he] using hd

theorem flattenAtoms [LogosFacts] {n : Node} {as : List Atom} (h : atoms? false n = some as) :
    (∀ a ∈ as, a.Good) ∧ __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) n.toEo) =
      chain .str_concat WordChain.empty (as.map Atom.term) :=
  ⟨(atomsDesc false n as h).1, (atomsDesc false n as h).2.1⟩

private theorem eval [LogosFacts] {n m : Node} (h : Ok n m) :
    __eo_prog_str_ctn_multiset_subset (eqFormula n m) = eqFormula n m := by
  unfold Ok check at h
  split at h
  · rename_i hay needle
    have hAtoms : (match atoms? true hay, atoms? false needle with
      | some as, some bs => hasDeficit as bs
      | _, _ => false) = true := (Bool.and_eq_true_iff.mp h).2
    have hchecks := (Bool.and_eq_true_iff.mp h).1
    obtain ⟨hbase, _⟩ := Bool.and_eq_true_iff.mp hchecks
    obtain ⟨hm, ht⟩ := Bool.and_eq_true_iff.mp hbase
    obtain rfl := beq_iff_eq.mp hm
    cases hs : atoms? true hay with
    | none => simp [hs] at hAtoms
    | some as =>
      cases hn : atoms? false needle with
      | none => simp [hs, hn] at hAtoms
      | some bs =>
        have hd : hasDeficit as bs = true := by simpa only [hs, hn] using hAtoms
        have hA := atomsDesc true hay as hs
        have hB := atomsDesc false needle bs hn
        have hg (a) (ha : a ∈ as ++ bs) := (List.mem_append.mp ha).elim (hA.1 a) (hB.1 a)
        have hC := strict_of_deficit as bs hg hd
        let p := mkNode .STRING_CONTAINS #[hay, needle]
        change __eo_prog_str_ctn_multiset_subset (eqFormula p mkFalse) = eqFormula p mkFalse
        have hp : p.toEo = eoApp2 .str_contains hay.toEo needle.toEo := toEo_k2 rfl _ _
        have hf : mkFalse.toEo = .Boolean false := by change (Node.const (.boolean false)).toEo = _; rw [toEo, Const.toEo]
        simp only [eqFormula, hp, hf, eoApp2]
        rw [__eo_prog_str_ctn_multiset_subset.eq_1, hA.2, hB.2.1, typeString (stringOfCheck ht)]
        change __eo_requires (__str_is_multiset_subset_strict (strList (bs.map Atom.term))
          (typedList (as.map Atom.term)) typedNil) (.Boolean true) _ = _
        rw [hC, requires_true]
  · cases h

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (cmds n m) n m := by
  have ht : (eqNode n m).checkedBool = true := by
    unfold Ok check at h
    split at h
    · have ha := (Bool.and_eq_true_iff.mp h).1
      exact (Bool.and_eq_true_iff.mp ha).2
    · cases h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval h) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.StrMultiset
