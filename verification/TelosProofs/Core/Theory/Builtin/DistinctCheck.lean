import Telos.Core.Theory.Builtin.DistinctCheck
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Bv.BvConvert

/-! CPC accepts the cardinality and primitive literal checks for `distinct`. -/

open Eo Smtm SmtEval

namespace Telos.DistinctCheck

open Node Template AciProof

private abbrev nilT (T : Term) := Term.Apply (.UOp ._at__at_TypedList_nil) T
private abbrev listT (T : Term) := chain ._at__at_TypedList_cons (nilT T)

private theorem listOp (T : Term) : ListOp ._at__at_TypedList_cons (nilT T) :=
  ⟨rfl, fun _ _ _ => rfl, by simp [nilT], by simp [nilT]⟩

private theorem listLength (T : Term) (xs : List Term) :
    __eo_list_len (.UOp ._at__at_TypedList_cons) (listT T xs) = .Numeral (xs.length : Int) := by
  rw [__eo_list_len, is_list (listOp T), requires_true]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change __eo_add (.Numeral 1) (__eo_list_len_rec (listT T xs)) = _
    rw [ih]
    change Term.Numeral (1 + (xs.length : Int)) = .Numeral (↑(xs.length+1) : Int)
    rw [Int.natCast_add, Int.add_comm]
    rfl

private theorem bvCard (w : Nat) (hw : (w : Int) < 4294967296) :
    __compute_card (.Apply (.UOp .BitVec) (.Numeral (w : Int))) = .Numeral (2 ^ w) := by
  have hn : __eo_is_neg (.Numeral (w : Int)) = .Boolean false := by
    simp [__eo_is_neg, native_zlt, SmtEval.native_zlt]
  rw [__compute_card, show __eo_is_z (.Numeral (w : Int)) = .Boolean true from rfl, eo_ite_true,
    hn, eo_ite_false, BvConvertProof.powTwo (Int.natCast_nonneg w) hw, Int.toNat_natCast]

private theorem card [LogosFacts] {x : Node} {k : Nat} {T : TypeNode}
    (hx : x.checkedType = some T) (h : tooMany k T = true) :
    x.smtTypeF ≠ .None ∧
    __eo_gt (.Numeral (k : Int)) (__compute_card (__eo_typeof x.toEo)) = .Boolean true := by
  rw [smtTypeF_eq]
  have ht := checkedType_sound hx
  unfold tooMany at h
  split at h
  next =>
    change x.smtType = .Bool at ht
    rw [ht, LogosFacts.eo_typeof_bool _ ht]
    refine ⟨by simp, ?_⟩
    change Term.Boolean (decide ((2 : Int) < k)) = _
    simp only [decide_eq_true_eq] at h
    simp [show (2 : Int) < k by omega]
  next w =>
    change x.smtType = .BitVec w at ht
    rw [ht, Template.typeof_bv (t := x.toEo) (w := w) ht]
    refine ⟨by simp, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hw : (w : Int) < 4294967296 := Int.ofNat_lt.mpr h.1.2
    have hk : (2 : Int) ^ w < (k : Int) := by exact_mod_cast h.2
    rw [bvCard w hw]
    exact congrArg Term.Boolean (decide_eq_true hk)
  next => contradiction

/-- The literal forms recognized by CPC at each element type. -/
private inductive Lit : Term → Term → Prop
  | boolean (b : Bool) : Lit .Bool (.Boolean b)
  | integer (n : Int) : Lit (.UOp .Int) (.Numeral n)
  | rational (q : Rat) : Lit (.UOp .Real) (.Rational q)
  | string (s : List Nat) : Lit (.Apply (.UOp .Seq) (.UOp .Char)) (.String s)
  | binary (w v : Int) : Lit (.Apply (.UOp .BitVec) (.Numeral w)) (.Binary w v)

private theorem Lit.facts {T x : Term} (h : Lit T x) :
    T ≠ .Stuck ∧ __eo_typeof T = .Type ∧ x ≠ .Stuck ∧ __eo_typeof x = T := by
  cases h <;> exact ⟨by simp, rfl, by simp, rfl⟩

private theorem Lit.pair {T x y : Term} (hx : Lit T x) (hy : Lit T y) :
    __are_distinct_terms_type x y T = .Boolean true := by
  cases hx <;> cases hy <;> rw [__are_distinct_terms_type] <;> first | rfl | simp

private def decode : Term → Node
  | .Boolean b => .const (.boolean b)
  | .Numeral n => .const (.integer n)
  | .Rational q => .const (.rational q)
  | .String s => .const (.string s)
  | .Binary w v => .const (.bitVector w v)
  | _ => mkFalse

private theorem litOf {T : TypeNode} {x : Node} (h : literalType x = some T) :
    Lit (TypeNode.eoOfSmt T.asTy) x.toEo ∧ decode x.toEo = x := by
  unfold literalType at h
  split at h <;> try contradiction
  all_goals
    cases h
    simp [Node.toEo, Const.toEo, TypeNode.eoOfSmt, TypeNode.ofSmt, TypeNode.toEo, TypeNode.asTy, decode]
    constructor

private theorem literals_spec {T : TypeNode} {xs : List Node} {seen : Std.HashSet Key}
    (h : literals T xs seen = true) :
    (∀ x ∈ xs.map Node.toEo, Lit (TypeNode.eoOfSmt T.asTy) x) ∧
    (xs.map Node.toEo).Nodup ∧ ∀ x ∈ xs.map Node.toEo, seen.contains ⟨decode x⟩ = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [literals, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨hx, hd⟩ := litOf h.1.1
    obtain ⟨hl, hn, hs⟩ := ih h.2
    rw [List.map_cons]
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨hx, hl⟩
    · intro he
      simpa [hd] using hs x.toEo he
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa [hd] using h.1.2
      · have := hs y hy
        simp_all

private theorem listType {T : Term} (ht : T ≠ .Stuck) (hT : __eo_typeof T = .Type)
    (xs : List Term) (h : ∀ x ∈ xs, Lit T x) :
    __eo_typeof (listT T xs) = .Apply (.UOp ._at__at_TypedList) T := by
  induction xs with
  | nil =>
    change __eo_typeof__at__at_TypedList_nil (__eo_typeof T) T = _
    simp [hT, __eo_typeof__at__at_TypedList_nil]
  | cons x xs ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.mp h
    change __eo_typeof__at__at_TypedList_cons (__eo_typeof x) (__eo_typeof (listT T xs)) = _
    rw [hx.facts.2.2.2, ih hl]
    simp [__eo_typeof__at__at_TypedList_cons, eo_eq ht ht, requires_true]

private theorem distinctFrom {T x : Term} (hx : Lit T x) (xs : List Term)
    (h : ∀ y ∈ xs, Lit T y) (hn : x ∉ xs) :
    __are_distinct_terms_list_rec x (listT T xs) T = .Boolean true := by
  obtain ⟨ht, _, hxs, _⟩ := hx.facts
  induction xs with
  | nil =>
    simp [listT, chain, eoRightAssocNil, nilT, __are_distinct_terms_list_rec,
      eo_eq ht ht, requires_true]
  | cons y ys ih =>
    obtain ⟨hy, hl⟩ := List.forall_mem_cons.mp h
    have hne : y ≠ x := fun he => hn (List.mem_cons.mpr (.inl he.symm))
    have hi := ih hl (fun he => hn (List.mem_cons.mpr (.inr he)))
    rw [listT, chain_cons, __are_distinct_terms_list_rec.eq_3 _ _ _ _ hxs ht,
      eo_eq hxs hy.facts.2.2.1, decide_eq_false hne, eo_ite_false, hx.pair hy, eo_ite_true]
    exact hi

private theorem distinctList {T : Term} (ht : T ≠ .Stuck) (xs : List Term)
    (h : ∀ x ∈ xs, Lit T x) (hn : xs.Nodup) :
    __are_distinct_terms_list (listT T xs) T = .Boolean true := by
  induction xs with
  | nil =>
    simp [listT, chain, eoRightAssocNil, nilT, __are_distinct_terms_list, eo_eq ht ht, eo_ite_true]
  | cons x xs ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    rw [listT, chain_cons, __are_distinct_terms_list, __eo_l_1___are_distinct_terms_list.eq_2 _ _ _ ht,
      distinctFrom hx xs hl hnot, eo_ite_true]
    · exact ih hl hnd
    all_goals simp [ht]

private theorem distinctEo (x y : Node) (xs : List Node) (ht : x.smtTypeF ≠ .None) :
    (Node.app (.kind .DISTINCT) ⟨x :: y :: xs⟩).toEo =
      .Apply (.UOp .distinct) (listT (TypeNode.eoOfSmt x.smtTypeF) ((x :: y :: xs).map Node.toEo)) := by
  rw [smtTypeF_eq] at ht ⊢
  change __smtx_typeof (__eo_to_smt x.toEo) ≠ .None at ht
  simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, eoApp1, smtType, typedNil,
    typedNilOfType, ht, listT, chain, nilT, Node.toSmt]

private theorem firstType (T t : Term) (ts : List Term) :
    __assoc_nil_nth_type (.UOp ._at__at_TypedList_cons) (listT T (t :: ts)) (.Numeral 0) =
      __eo_typeof t := by
  rw [listT, chain_cons, __assoc_nil_nth_type] <;> simp [__eo_eq, native_teq, eo_ite_true]

private theorem cardStep [LogosFacts] {x y : Node} {xs : List Node}
    {T : TypeNode} (hx : x.checkedType = some T) (h : tooMany (x :: y :: xs).length T = true) :
    let n := Node.app (.kind .DISTINCT) ⟨x :: y :: xs⟩
    __eo_prog_distinct_card_conflict (eqFormula n mkFalse) = eqFormula n mkFalse := by
  obtain ⟨ht, hc⟩ := card hx h
  dsimp only [eqFormula, eoApp2]
  rw [distinctEo x y xs ht, show mkFalse.toEo = .Boolean false by rw [mkFalse, Node.toEo]; rfl,
    __eo_prog_distinct_card_conflict, listLength, List.length_map, List.map_cons, firstType,
    hc, requires_true]

private theorem trueStep {x y : Node} {xs : List Node}
    {T : TypeNode} (hx : x.checkedType = some T) (h : literals T (x :: y :: xs) {} = true) :
    let n := Node.app (.kind .DISTINCT) ⟨x :: y :: xs⟩
    __eo_prog_distinct_true (eqFormula n mkTrue) = eqFormula n mkTrue := by
  obtain ⟨hl, hn, _⟩ := literals_spec h
  have hT : x.smtTypeF ≠ .None := checked_ne_none (by simp [hx])
  obtain ⟨ht, hty, _, _⟩ := (hl x.toEo (by simp)).facts
  dsimp only [eqFormula, eoApp2]
  rw [distinctEo x y xs hT, checked_smtTypeF hx, show mkTrue.toEo = .Boolean true by rw [mkTrue, Node.toEo]; rfl,
    __eo_prog_distinct_true, listType ht hty _ hl, __typed_list_element_type,
    distinctList ht _ hl hn, requires_true]

theorem provesEq [LogosFacts] {b : Bool} {n m : Node} (h : check b n m = true) :
    ProvesEq (.cons (.step (if b then .distinct_true else .distinct_card_conflict)
      (.cons (eqFormula n m) .nil) .nil) .nil) n m := by
  unfold check at h
  split at h
  next x y xs =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, rfl⟩, he⟩ := h
    rw [Option.any_eq_true] at hs
    obtain ⟨T, hx, hs⟩ := hs
    have hb : HasBoolType (eqFormula (.app (.kind .DISTINCT) ⟨x :: y :: xs⟩) (.const (.boolean b))) := by
      rw [← toEo_eq]
      exact checkedBool_sound he
    refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩ (hr := by cases b <;> rfl)) ?_ hb
    · rw [eoHasSmtTranslation, hb]; simp
    · cases b
      · exact cardStep (x := x) (y := y) (xs := xs) hx hs
      · exact trueStep (x := x) (y := y) (xs := xs) hx hs
  next => contradiction

end Telos.DistinctCheck
