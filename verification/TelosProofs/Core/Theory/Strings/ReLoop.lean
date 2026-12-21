import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReLoop
import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! Logos accepts the native expansion of bounded regular-expression loops. -/

open Eo Smtm SmtEval

namespace Telos.ReLoop

open Node AciProof QuantBinderProof

private abbrev emp : Term := .Apply (.UOp .str_to_re) (.String [])
private abbrev nilUnion : Term := .UOp .re_none
private abbrev nilInts : Term := .Apply (.UOp ._at__at_TypedList_nil) (.UOp .Int)
private abbrev zero : Term := .Numeral 0

theorem concatList : ListOp .re_concat emp :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

theorem unionList : ListOp .re_union nilUnion :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

theorem intsList : ListOp ._at__at_TypedList_cons nilInts :=
  ⟨rfl, fun _ _ _ => rfl, by simp, by simp⟩

/-- Repeat an operand with its operator's nil terminator. -/
theorem listRepeat {f : UserOp} {x e : Term} (hx : x ≠ .Stuck) (he : __eo_nil (.UOp f) (__eo_typeof x) = e)
    (hop : ListOp f e) {i : Int} (hi : 0 ≤ i) (hlim : i < 4294967296) :
    __eo_list_repeat (.UOp f) x (.Numeral i) = chain f e (List.replicate i.toNat x) := by
  rw [__eo_list_repeat.eq_3 _ _ _ (by simp) hx]
  have hlo : native_zleq 0 i = true := decide_eq_true hi
  have hlt : native_zlt i 4294967296 = true := decide_eq_true hlim
  rw [hlo, hlt]
  change __eo_list_repeat_rec (.UOp f) x i.toNat = _
  generalize i.toNat = n
  induction n with
  | zero => rw [__eo_list_repeat_rec.eq_4 _ _ _ (by simp) hx (by simp), he]; rfl
  | succ n ih =>
    rw [__eo_list_repeat_rec.eq_3 _ _ _ (by simp) hx, ih, mk_apply (by simp) (chain_ne hop _)]
    rfl

private theorem catEo (r : Node) (i : Nat) :
    (copies r i).toEo = form .re_concat emp (List.replicate i r.toEo) := by
  rcases i with _ | ⟨_ | i⟩
  · rw [copies, epsilon, mkNode, toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo, form, chain, eoRightAssocNil]
  · rfl
  · rw [copies, mkNode, toEo_app]
    have hh : 2 ≤ (List.replicate (i + 2) r.toEo).length := by simp
    have hf : form .re_concat emp (List.replicate (i + 2) r.toEo) =
        chain .re_concat emp (List.replicate (i + 2) r.toEo) := by
      simp only [List.replicate_succ, form]
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, List.map_replicate,
      ite_eq_left hh, Nil.eval, hf, chain]

private theorem expandEo (r : Node) (l d : Nat) :
    (expand r l d).toEo = form .re_union nilUnion
      ((List.range' l (d + 1)).map fun i => form .re_concat emp (List.replicate i r.toEo)) := by
  cases d with
  | zero =>
    rw [expand, catEo]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, form]
  | succ d =>
    rw [expand, mkNode, toEo_app]
    have hh : 2 ≤ (((List.range' l (d + 2)).map (copies r)).map Node.toEo).length := by simp
    rw [Op.eoShape, Kind.eoShape, AppShape.toEo]
    change (if 2 ≤ (((List.range' l (d + 2)).map (copies r)).map Node.toEo).length then _ else _) = _
    rw [ite_eq_left hh]
    simp only [Nil.eval, List.map_map, Function.comp_def, catEo, List.range'_succ, List.map_cons, form, chain]

private theorem expansion (r : Term) (hr : r ≠ .Stuck) (l d : Nat) :
    __str_mk_re_loop_elim_rec
      (chain ._at__at_TypedList_cons nilInts (List.replicate d zero)) r
      (chain .re_concat emp (List.replicate l r)) =
    chain .re_union nilUnion ((List.range' l (d + 1)).map fun i =>
      form .re_concat emp (List.replicate i r)) := by
  have hn : ∀ i, form .re_concat emp (List.replicate i r) ≠ .Stuck := by
    intro i
    rcases i with _ | ⟨_ | i⟩
    · exact concatList.ne
    · exact hr
    · simp [List.replicate_succ, form, chain, eoRightAssocNil, eoApp2]
  induction d generalizing l with
  | zero =>
    change __str_mk_re_loop_elim_rec nilInts r _ = _
    rw [__str_mk_re_loop_elim_rec.eq_3 _ _ hr (chain_ne concatList _), singleton_elim concatList,
      mk_apply (by simp) (hn l), mk_apply (by simp) unionList.ne]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, chain, eoRightAssocNil, eoApp2]
  | succ d ih =>
    simp only [List.replicate_succ (n := d), chain_cons]
    rw [__str_mk_re_loop_elim_rec.eq_4 _ _ _ hr (chain_ne concatList _), singleton_elim concatList,
      mk_apply (by simp) (hn l)]
    change __eo_mk_apply _ (__str_mk_re_loop_elim_rec _ r
      (chain .re_concat emp (List.replicate (l + 1) r))) = _
    rw [ih (l + 1), mk_apply (by simp) (chain_ne unionList _), List.range'_succ (s := l) (n := d + 1),
      List.map_cons, chain_cons]

theorem loopEo (r : Node) (l u : Int) :
    (mkIndexedNode .REGEXP_LOOP #[l,u] #[r]).toEo =
      .Apply (.UOp2 .re_loop (.Numeral l) (.Numeral u)) r.toEo := by
  simp [mkIndexedNode, toEo_app, Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts]

private theorem eval [LogosFacts] {n m : Node} (h : rhs? n = some m) (hm : m.toEo ≠ .Stuck) :
    __eo_prog_re_loop_elim (eqFormula n m) = eqFormula n m := by
  unfold rhs? at h
  split at h
  · rename_i l u r
    dsimp only at h
    split at h
    next hs =>
      cases h
      simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨hl, hd⟩, hlim⟩, hbound⟩, ht⟩ := hs
      have ht : r.smtTypeF = .RegLan := checked_smtTypeF ht
      have hr := Template.toEo_ne_stuck (by rw [ht]; decide)
      have htype : __eo_typeof r.toEo = .UOp .RegLan := typeof_reglan (by rw [termTy_toEo, ← smtTypeF_eq, ht])
      change __eo_prog_re_loop_elim (eqFormula (mkIndexedNode .REGEXP_LOOP #[l,u] #[r])
        (expand r l.toNat (u-l).toNat)) = _
      rw [eqFormula, loopEo, eoApp2, __eo_prog_re_loop_elim.eq_1]
      have ha : __eo_add (__eo_neg (.Numeral l)) (.Numeral u) = .Numeral (u-l) := by
        change Term.Numeral (-l + u) = _
        rw [Int.add_comm, ← Int.sub_eq_add_neg]
      have hn : __eo_is_neg (.Numeral (u-l)) = .Boolean false := by
        simp [__eo_is_neg, native_zlt, Int.not_lt.mpr hd]
      rw [ha, hn, requires_self (by simp)]
      rw [listRepeat (x := zero) (e := nilInts) (by simp) rfl intsList hd hbound,
        listRepeat hr (by rw [htype]; rfl) concatList hl hlim, expansion _ hr, singleton_elim unionList,
        ← expandEo, requires_self hm]
      change _ = eqFormula (mkIndexedNode .REGEXP_LOOP #[l,u] #[r]) _
      rw [eqFormula, loopEo]
      rfl
    next => cases h
  · cases h

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (cmds n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← Template.toEo_eq]
    exact checkedBool_sound ht
  have hm : m.toEo ≠ .Stuck := by
    rw [HasBoolType, typeof_eqFormula] at hb
    obtain ⟨hn, he⟩ := (typeof_eq_eq_bool_iff _ _).mp hb
    exact Template.toEo_ne_stuck (by rw [smtTypeF_eq, ← he]; exact hn)
  refine Template.provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval (beq_iff_eq.mp hs) hm) hb
  rw [eoHasSmtTranslation, hb]
  simp

end Telos.ReLoop
