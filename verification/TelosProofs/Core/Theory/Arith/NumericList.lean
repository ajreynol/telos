import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Arith.NumericList
import TelosProofs.Core.Congruence
import TelosProofs.Core.Step.Lemma
import TelosProofs.Core.Theory.Quantifiers.BinderList

/-! The selected operand and the two lists around it reconstruct the
original sum or product. The CPC premises justify the new expression. -/

open Eo Smtm SmtEval

namespace Telos.NumericList

open Node Template AciProof QuantBinderProof

private abbrev tail (op : UserOp) (T : SmtType) (xs : List Node) :=
  chain op (typedNilOfType op T) (xs.map Node.toEo)

private structure Spec (k : Kind) (op : UserOp) (T : SmtType) : Prop where
  shape : k.eoShape = .rightAssocNil op .typed
  list : ListOp op (typedNilOfType op T)
  valid : T ≠ .None
  nil : termTy (typedNilOfType op T) = T
  cons : ∀ a b, termTy a = T → termTy b = T → termTy (eoApp2 op a b) = T

private def arithOp (mul : Bool) := if mul then UserOp.mult else UserOp.plus

private theorem arithSpec (mul : Bool) : Spec (arithKind mul) (arithOp mul) .Int := by
  refine ⟨by cases mul <;> rfl, ⟨?_, ?_, ?_, ?_⟩, by simp, ?_, ?_⟩
  · cases mul <;> simp [arithOp, typedNilOfType, __eo_is_list_nil, __eo_is_list_nil_plus,
      __eo_is_list_nil_mult, __eo_to_q, __eo_is_eq, native_to_real, native_mk_rational,
      native_teq, native_not, native_and]
  · intro g x y; cases mul <;> rfl
  · cases mul <;> simp [arithOp, typedNilOfType]
  · cases mul <;> simp [arithOp, typedNilOfType]
  · cases mul <;> simp [arithOp, typedNilOfType, termTy_numeral]
  · intro a b ha hb
    cases mul <;> simp [arithOp, eoApp2, termTy_plus, termTy_mult, ha, hb] <;> rfl

private theorem bvSpec (w : Nat) : Spec .BITVECTOR_ADD .bvadd (.BitVec w) := by
  refine ⟨rfl, ⟨rfl, fun _ _ _ => rfl, by simp [typedNilOfType], by simp [typedNilOfType]⟩, by simp, ?_, ?_⟩
  · simp [typedNilOfType, termTy_binary, native_and, native_zleq, native_zeq, native_ite,
      native_mod_total, native_int_to_nat]
  · intro a b ha hb
    rw [eoApp2, termTyG_bvadd, ha, hb]
    simp [__smtx_typeof_bv_op_2, native_nateq, native_ite]

variable {k : Kind} {op : UserOp} {T : SmtType}

private theorem Spec.translatable (h : Spec k op T) {xs : List Node}
    (ht : ∀ x ∈ xs, x.smtType = T) : eoHasSmtTranslation (tail op T xs) := by
  have he : termTy (tail op T xs) = T := by
    induction xs with
    | nil => exact h.nil
    | cons x xs ih => exact h.cons _ _ (ht x (by simp)) (ih fun y hy => ht y (by simp [hy]))
  show termTy _ ≠ .None
  rw [he]
  exact h.valid

private theorem Spec.toEo (h : Spec k op T) {xs : List Node} (hl : 2 ≤ xs.length)
    (ht : ∀ x ∈ xs, x.smtType = T) : (mkNode k xs.toArray).toEo = tail op T xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · simp at hl
  · simp at hl
  · rw [mkNode, toEo_app, Op.eoShape, h.shape]
    change eoRightAssocNil op (typedNil op x.toEo) _ = _
    rw [typedNil_eq, termTy_toEo, ht x (by simp)]
    rfl

private theorem Spec.append (h : Spec k op T) (xs ys : List Node) :
    __eo_list_concat (.UOp op) (tail op T xs) (tail op T ys) = tail op T (xs ++ ys) := by
  unfold tail
  rw [__eo_list_concat, get_nil h.list, get_nil h.list, eo_eq_self h.list.ne, requires_true,
    concat_rec h.list, List.map_append]

private theorem Spec.insert (h : Spec k op T) (xs : List Node) (a : Node) (ys : List Node) :
    __eo_list_concat (.UOp op) (tail op T xs) (.Apply (.Apply (.UOp op) a.toEo) (tail op T ys)) =
      tail op T (xs ++ a :: ys) :=
  h.append xs (a :: ys)

private theorem Spec.long (h : Spec k op T) {xs : List Node} (hl : 2 ≤ xs.length) :
    __eo_list_singleton_elim (.UOp op) (tail op T xs) = tail op T xs := by
  rw [singleton_elim h.list]
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> first | rfl | simp at hl

private def rule : NumericList → CRule
  | .modOverMod mul .. => if mul then .arith_mod_over_mod_mult else .arith_mod_over_mod
  | .ultAddOne .. => .bv_ult_add_one

private def args : NumericList → CArgList
  | .modOverMod mul d xs a ys =>
    argListT [d.toEo, tail (arithOp mul) .Int xs, a.toEo, tail (arithOp mul) .Int ys]
  | .ultAddOne x xs ys w =>
    argListT [x.toEo, tail .bvadd (.BitVec w) xs, tail .bvadd (.BitVec w) ys, (one w).toEo, .Numeral w]

private def facts (c : NumericList) := c.premises.map fun p => eqFormula p.1 p.2

private def StepOk (c : NumericList) : Prop :=
  cmdTranslationOk (.step c.rule c.args (idxList c.premises.length)) ∧
  __eo_cmd_step_proven (provenState c.facts) c.rule c.args (idxList c.premises.length) =
    eqFormula c.lhs c.rhs

private theorem modEo (a d : Node) : (modTotal a d).toEo = eoApp2 .mod_total a.toEo d.toEo :=
  toEo_spine2 rfl _ _

private theorem modStep {mul : Bool} {d a : Node} {xs ys : List Node}
    (h : (modOverMod mul d xs a ys).Shape) : (modOverMod mul d xs a ys).StepOk := by
  rw [Shape] at h
  have h := And.intro h.1 (allCheckedAs_sound h.2)
  simp only [smtTypeF_eq, TypeNode.asTy, List.forall_mem_cons, List.forall_mem_append, List.length_append] at h
  obtain ⟨hl, hd, ha, hx, hy⟩ := h
  have ht : (modTotal a d).smtType = .Int := by
    rw [← termTy_toEo, modEo, eoApp2, termTy_mod_total, termTy_toEo, ha, termTy_toEo, hd]
    rfl
  have hlen (t : Node) : 2 ≤ (xs ++ t :: ys).length := by simp; omega
  have H := arithSpec mul
  have hL := H.toEo (hlen (modTotal a d)) (by rw [List.forall_mem_append, List.forall_mem_cons]; exact ⟨hx, ht, hy⟩)
  have hR := H.toEo (hlen a) (by rw [List.forall_mem_append, List.forall_mem_cons]; exact ⟨hx, ha, hy⟩)
  have hI := H.insert xs (modTotal a d) ys
  rw [modEo, eoApp2] at hI
  have hA := H.insert xs a ys
  have he := H.long (hlen a)
  have hd' := toEo_ne_stuck (a := d) (by simp [smtTypeF_eq, hd])
  have ha' := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hn (zs : List Node) : tail (arithOp mul) .Int zs ≠ .Stuck := chain_ne H.list _
  constructor
  · apply cmdTranslationOk_of_args
    · exact ⟨show d.WellTyped by simp [WellTyped, hd], H.translatable hx,
        show a.WellTyped by simp [WellTyped, ha], H.translatable hy, trivial⟩
    · cases mul <;> rfl
  · simp only [lhs, rhs, eqFormula, modEo, hL, hR, eoApp2]
    cases mul
    case' false =>
      change __eo_prog_arith_mod_over_mod d.toEo (tail .plus .Int xs) a.toEo (tail .plus .Int ys)
        (.pf (eqFormula (eqNode d (.const (.integer 0))) mkFalse)) = _
    case' true =>
      change __eo_prog_arith_mod_over_mod_mult d.toEo (tail .mult .Int xs) a.toEo (tail .mult .Int ys)
        (.pf (eqFormula (eqNode d (.const (.integer 0))) mkFalse)) = _
    all_goals
      simp only [arithOp, ite_true, Bool.false_eq_true, ite_false] at hn hI hA he ⊢
      rw [eqFormula, toEo_eq, eqFormula, eoApp2, eoApp2, mkFalse, Node.toEo, Node.toEo, Const.toEo, Const.toEo]
      simp (disch := solve | assumption | apply hn | simp) only
        [__eo_prog_arith_mod_over_mod.eq_5, __eo_prog_arith_mod_over_mod_mult.eq_5,
         eo_eq_self, requires_true, hI, hA, he, mk_apply]

private theorem sumEo {w : Nat} {xs : List Node}
    (hl : 1 ≤ xs.length) (ht : ∀ x ∈ xs, x.smtType = .BitVec w) :
    __eo_list_singleton_elim (.UOp .bvadd) (tail .bvadd (.BitVec w) xs) = (sum xs).toEo := by
  rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · simp at hl
  · rw [singleton_elim (bvSpec w).list]; rfl
  · have hlen : 2 ≤ (x :: y :: xs).length := by simp
    rw [(bvSpec w).long hlen, ← (bvSpec w).toEo hlen ht]
    rfl

private theorem ofIntEo (w : Nat) (v : Int) :
    (ofInt w v).toEo = .Apply (.UOp1 .int_to_bv (.Numeral w)) (.Numeral v) := by
  rw [ofInt, mkIndexedNode, toEo_app]
  simp [Op.eoShape, indexedEoShape, AppShape.toEo, Arity.accepts, Node.toEo, Const.toEo]

private theorem ultEo (a b : Node) : (ult a b).toEo = eoApp2 .bvult a.toEo b.toEo :=
  toEo_spine2 rfl _ _

private theorem ultStep {x : Node} {xs ys : List Node} {w : Nat}
    (h : (ultAddOne x xs ys w).Shape) : (ultAddOne x xs ys w).StepOk := by
  rw [Shape] at h
  have h := And.intro h.1 (allCheckedAs_sound h.2)
  simp only [smtTypeF_eq, TypeNode.asTy, Int.toNat_natCast, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨hl, ht, ho, hx, hy⟩ := h
  have H := bvSpec w
  have hlen : 2 ≤ (xs ++ one w :: ys).length := by
    simp only [List.length_append, List.length_cons] at hl ⊢
    omega
  have hL := H.toEo hlen (by rw [List.forall_mem_append, List.forall_mem_cons]; exact ⟨hx, ho, hy⟩)
  have hR := sumEo hl (by rw [List.forall_mem_append]; exact ⟨hx, hy⟩)
  have hn (zs : List Node) : tail .bvadd (.BitVec w) zs ≠ .Stuck := chain_ne H.list _
  have hx' := toEo_ne_stuck (a := x) (by simp [smtTypeF_eq, ht])
  have ho' := toEo_ne_stuck (a := one w) (by simp [smtTypeF_eq, ho])
  have hs : (sum (xs ++ ys)).toEo ≠ .Stuck := by
    rw [← hR, singleton_elim H.list]
    apply form_ne H.list
    intro t hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    have ha' := (List.forall_mem_append.mpr ⟨hx, hy⟩) a ha
    exact toEo_ne_stuck (by simp [smtTypeF_eq, ha'])
  have hw : eoHasSmtTranslation (.Numeral w) := by
    show termTy _ ≠ .None
    rw [termTy_numeral]; simp
  refine ⟨cmdTranslationOk_of_args ⟨show x.WellTyped by simp [WellTyped, ht], H.translatable hx,
    H.translatable hy, show (one w).WellTyped by simp [WellTyped, ho], hw, trivial⟩, ?_⟩
  change __eo_prog_bv_ult_add_one x.toEo (tail .bvadd (.BitVec w) xs) (tail .bvadd (.BitVec w) ys)
    (one w).toEo (.Numeral w) (.pf (eqFormula (one w) (ofInt w 1)))
    (.pf (eqFormula (.const (.integer w)) (mkNode .BITVECTOR_SIZE #[x]))) = _
  have sizeEo : (mkNode .BITVECTOR_SIZE #[x]).toEo = .Apply (.UOp ._at_bvsize) x.toEo := toEo_spine1 rfl _
  have notEo (a : Node) : (mkNode .BITVECTOR_NOT #[a]).toEo = .Apply (.UOp .bvnot) a.toEo := toEo_spine1 rfl _
  have widthEo : (Node.const (.integer w)).toEo = .Numeral w := by rw [Node.toEo]; rfl
  simp only [lhs, rhs, eqFormula, eoApp2, ultEo, hL, ScopedLemma.and2_toEo, toEo_not,
    toEo_eq, notEo, sizeEo, widthEo, ofIntEo]
  rw [__eo_prog_bv_ult_add_one.eq_6 _ _ _ _ _ _ _ _ _ hx' (hn _) (hn _) ho' (by simp),
    eo_eq_self ho', eo_eq_self (by simp), eo_eq_self hx']
  change __eo_requires (.Boolean true) (.Boolean true) _ = _
  rw [requires_true, H.insert, H.append, hR]
  simp (disch := solve | assumption | apply hn | simp) only [mk_apply]

theorem equiv [LogosFacts] {c : NumericList} (h : c.Ok)
    (hp : ∀ p ∈ c.premises, p.1.Equiv p.2) : c.lhs.Equiv c.rhs := by
  have hs : c.StepOk := by
    cases c with
    | modOverMod => exact modStep h.1
    | ultAddOne => exact ultStep h.1
  obtain ⟨htrans, hstep⟩ := hs
  have hv : ∀ p ∈ c.facts, Valid p := by
    simp only [facts, List.mem_map]
    rintro _ ⟨p, hm, rfl⟩
    exact (Node.equiv_iff_termEquiv _ _).mp (hp p hm)
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [← toEo_eq]
    exact checkedBool_sound h.2.1
  have he := LogosFacts.step_sound _ _ _ _ hv htrans (by rw [hstep]; exact hbool)
  rw [hstep] at he
  exact (Node.equiv_iff_termEquiv _ _).mpr he

end Telos.NumericList
