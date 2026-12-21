import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Core.Native.EvalConst
import Telos.Core.Theory.Arith.ArithRed

/-!
# The native conclusion of `arith_reduction` is Logos's

`ArithRed.predOf t` (`Telos/Core/Theory/Arith/ArithRed.lean`) builds the conclusion of
`arith_reduction` for `t`. `predOf_toEo`: when `ArithRed.Ok t`, its translation
is `($arith_reduction_pred t)`, Logos's conclusion. The types of the operands,
which Logos reads with `eo::typeof`, come from their SMT types
(`LogosFacts.eo_typeof_of_smt`).
-/

namespace Telos.ArithRedProof

open Eo Smtm SmtEval Node Template ArithRed

/-! ## Translations of the nodes `predOf` builds -/

theorem toEo_k1 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 1))
    (a : Node) : (mkNode k #[a]).toEo = .Apply (.UOp op) a.toEo := by
  rw [mkNode, Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

theorem toEo_k2 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 2))
    (a b : Node) : (mkNode k #[a, b]).toEo = .Apply (.Apply (.UOp op) a.toEo) b.toEo := by
  rw [mkNode, Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

theorem toEo_k3 {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 3))
    (a b c : Node) :
    (mkNode k #[a, b, c]).toEo = .Apply (.Apply (.Apply (.UOp op) a.toEo) b.toEo) c.toEo := by
  rw [mkNode, Node.toEo_app]; simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

theorem toEo_eqN (a b : Node) :
    (eqNode a b).toEo = .Apply (.Apply (.UOp .eq) a.toEo) b.toEo := toEo_k2 rfl a b

theorem toEo_notN (a : Node) : (notNode a).toEo = .Apply (.UOp .not) a.toEo := toEo_k1 rfl a

theorem toEo_iteN (c a b : Node) :
    (iteNode c a b).toEo = .Apply (.Apply (.Apply (.UOp .ite) c.toEo) a.toEo) b.toEo :=
  toEo_k3 rfl c a b

theorem toEo_and2 (a b : Node) : (mkNode .AND #[a, b]).toEo =
    .Apply (.Apply (.UOp .and) a.toEo) (.Apply (.Apply (.UOp .and) b.toEo) (.Boolean true)) := by
  rw [mkNode, Node.toEo_app]
  simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Nil.eval, eoRightAssocNil, eoApp2]

theorem toEo_typed2 {k : Kind} {op : UserOp} (hk : k.eoShape = .rightAssocNil op .typed)
    (a b : Node) : (mkNode k #[a, b]).toEo =
    .Apply (.Apply (.UOp op) a.toEo) (.Apply (.Apply (.UOp op) b.toEo) (typedNil op a.toEo)) := by
  rw [mkNode, Node.toEo_app]
  simp [Op.eoShape, hk, AppShape.toEo, Nil.eval, eoRightAssocNil, eoApp2]

theorem toEo_purifyN (a : Node) :
    (mkPurifySkolem a).toEo = .Apply (.UOp ._at_purify) a.toEo := by
  simp [mkPurifySkolem, Node.toEo, SkolemId.toEo, SkolemId.eoShape, AppShape.toEo, Arity.accepts]

theorem toEo_fn (id : SkolemId) (op : UserOp)
    (h : (mkSkolem id #[]).toEo = .UOp op) (hf : isFnSkolemTerm (.UOp op) = true) (a : Node) :
    (applyUF (mkSkolem id #[]) #[a]).toEo = .Apply (.UOp op) a.toEo := by
  rw [applyUF, Node.toEo_app]
  simp [Op.eoShape, h, nodeEoShape, hf, AppShape.toEo, Arity.accepts]

theorem toEo_intC (i : Int) : (intC i).toEo = .Numeral i := by
  simp [intC, Node.toEo, Const.toEo]

theorem toEo_cint (i : Int) : (Node.const (.integer i)).toEo = .Numeral i := by
  simp [Node.toEo, Const.toEo]

theorem toEo_ratC (q : Rat) : (ratC q).toEo = .Rational q := by
  simp [ratC, Node.toEo, Const.toEo]

/-! ## Types of the operands -/

theorem smtType_of {x : Node} {S : SmtType} (h : x.smtTypeF = S) : x.smtType = S := by
  rw [← smtTypeF_eq]; exact h

theorem ne_stuck_of {x : Node} {S : SmtType} (h : x.smtTypeF = S) (hS : S ≠ .None) :
    x.toEo ≠ .Stuck := toEo_ne_stuck (by rw [h]; exact hS)

noncomputable def isArith : SmtType → Bool
  | .Int | .Real => true
  | _ => false

noncomputable def isInt : SmtType → Bool
  | .Int => true
  | _ => false

theorem numeric_sound {t : TypeNode} (ht : numeric t = true) :
    isArith t.asTy = true := by
  cases t <;> first | contradiction | rfl

theorem checked_numeric {x : Node} (h : checkedArith x = true) : isArith x.smtTypeF = true := by
  rw [checkedArith, Option.any_eq_true] at h
  obtain ⟨t, hx, ht⟩ := h
  rw [checked_smtTypeF hx]
  exact numeric_sound ht

theorem checkedInt_eq {x : Node} (h : checkedArith x = true) :
    checkedInt x = isInt x.smtTypeF := by
  rw [checkedArith, Option.any_eq_true] at h
  obtain ⟨t, hx, ht⟩ := h
  rw [checkedInt, hx, checked_smtTypeF hx]
  cases t <;> first | contradiction | rfl

theorem arith_cases {x : Node} (h : isArith x.smtTypeF = true) :
    x.smtTypeF = .Int ∨ x.smtTypeF = .Real := by
  revert h; unfold isArith; split <;> simp_all

theorem checked_cases {x : Node} (h : checkedArith x = true) :
    x.smtTypeF = .Int ∨ x.smtTypeF = .Real :=
  arith_cases (checked_numeric h)

theorem toEo_divz (a : Node) : (applyUF (mkSkolem .DIV_BY_ZERO #[]) #[a]).toEo =
    .Apply (.UOp ._at_div_by_zero) a.toEo :=
  toEo_fn _ _ (by simp [mkSkolem, Node.toEo, SkolemId.toEo, SkolemId.eoShape, AppShape.toEo,
    Arity.accepts]) rfl a

theorem toEo_intdivz (a : Node) : (applyUF (mkSkolem .INT_DIV_BY_ZERO #[]) #[a]).toEo =
    .Apply (.UOp ._at_int_div_by_zero) a.toEo :=
  toEo_fn _ _ (by simp [mkSkolem, Node.toEo, SkolemId.toEo, SkolemId.eoShape, AppShape.toEo,
    Arity.accepts]) rfl a

theorem toEo_modz (a : Node) : (applyUF (mkSkolem .MOD_BY_ZERO #[]) #[a]).toEo =
    .Apply (.UOp ._at_mod_by_zero) a.toEo :=
  toEo_fn _ _ (by simp [mkSkolem, Node.toEo, SkolemId.toEo, SkolemId.eoShape, AppShape.toEo,
    Arity.accepts]) rfl a

theorem mkApp {f x : Term} (hf : f ≠ .Stuck) (hx : x ≠ .Stuck) : __eo_mk_apply f x = .Apply f x := by
  unfold __eo_mk_apply; split <;> simp_all

/-! ## Terms that are not numerals -/

theorem foldl_apply_ne_numeral (h : Term) : ∀ (xs : List Term), xs ≠ [] → ∀ i,
    xs.foldl Term.Apply h ≠ .Numeral i
  | [], hx, _ => absurd rfl hx
  | [x], _, i => by simp
  | x :: y :: xs, _, i => by
    simp only [List.foldl_cons]
    exact foldl_apply_ne_numeral _ (y :: xs) (by simp) i

theorem shape_ne_numeral (s : AppShape) (xs : List Term) (hx : xs ≠ []) (i : Int) :
    s.toEo xs ≠ .Numeral i := by
  cases s with
  | spine head arity =>
    simp only [AppShape.toEo]; split
    · exact foldl_apply_ne_numeral head xs hx i
    · simp
  | rightAssocNil op nil =>
    simp only [AppShape.toEo]; split
    · cases xs with
      | nil => simp at hx
      | cons x xs => simp [eoRightAssocNil, eoApp2]
    · simp
  | typedList op => simp only [AppShape.toEo]; split <;> simp [eoApp1]
  | binderList => cases xs with
    | nil => simp at hx
    | cons x xs => simp [AppShape.toEo, eoList]
  | binder op =>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;> simp [AppShape.toEo, eoApp2]
  | none => simp [AppShape.toEo]

theorem toEo_ne_numeral {b : Node} (h : notNumeral b = true) (i : Int) : b.toEo ≠ .Numeral i := by
  cases b with
  | const c => simp [notNumeral] at h
  | var n T => simp [Node.toEo]
  | boundVar n T => simp [Node.toEo]
  | app op cs =>
    simp only [notNumeral, Bool.not_eq_true'] at h
    rw [Node.toEo_app]
    exact shape_ne_numeral _ _ (by simpa [Array.toList_eq_nil_iff] using h) i
  | skolem id cs =>
    simp only [notNumeral, Bool.not_eq_true'] at h
    have hl : (cs.attach.toList.map fun ⟨c, _⟩ => c.toEo) ≠ [] := by
      simpa [Array.toList_eq_nil_iff] using h
    simp only [Node.toEo, SkolemId.toEo]
    split
    · simp
    · simp
    · exact shape_ne_numeral _ _ hl i

theorem is_z_false {b : Node} (h : notNumeral b = true) (hs : b.toEo ≠ .Stuck) :
    __eo_is_z b.toEo = .Boolean false := by
  have hn := toEo_ne_numeral h
  simp only [__eo_is_z, __eo_is_z_internal]
  simp [native_teq, native_and, native_not, hs]

/-! ## SMT types -/

theorem ty_to_real {x : Term} (h : __smtx_typeof (__eo_to_smt x) = .Int) :
    __smtx_typeof (__eo_to_smt (.Apply (.UOp .to_real) x)) = .Real := by
  have := termTy_to_real x
  unfold termTy at this; rw [this, h]; simp [native_ite, native_Teq]

theorem ty_div_total {a b : Term} (ha : __smtx_typeof (__eo_to_smt a) = .Int)
    (hb : __smtx_typeof (__eo_to_smt b) = .Int) :
    __smtx_typeof (__eo_to_smt (.Apply (.Apply (.UOp .div_total) a) b)) = .Int := by
  rw [show __eo_to_smt (.Apply (.Apply (.UOp .div_total) a) b) =
    SmtTerm.div_total (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]
  simp [ha, hb, native_ite, native_Teq]

theorem ty_purify {a : Term} {T : SmtType} (h : __smtx_typeof (__eo_to_smt a) = T) :
    __smtx_typeof (__eo_to_smt (.Apply (.UOp ._at_purify) a)) = T := by
  have := termTy_purify a
  unfold termTy at this; rw [this, h]

section
variable [LogosFacts]

theorem typeof_tm_int {t : Term} (hx : __smtx_typeof (__eo_to_smt t) = SmtType.Int) :
    __eo_typeof t = .UOp .Int :=
  LogosFacts.eo_typeof_of_smt _ _ (by rw [hx]; simp)
    (by simp [__eo_to_smt_type, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
      SmtEval.native_and, __smtx_inhabited_type]) hx

theorem typeof_tm_real {t : Term} (hx : __smtx_typeof (__eo_to_smt t) = SmtType.Real) :
    __eo_typeof t = .UOp .Real :=
  LogosFacts.eo_typeof_of_smt _ _ (by rw [hx]; simp)
    (by simp [__eo_to_smt_type, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
      SmtEval.native_and, __smtx_inhabited_type]) hx

theorem typeof_int {x : Node} (h : x.smtTypeF = .Int) : __eo_typeof x.toEo = .UOp .Int := by
  have hx : __smtx_typeof (__eo_to_smt x.toEo) = SmtType.Int := smtType_of h
  exact LogosFacts.eo_typeof_of_smt _ _ (by rw [hx]; simp)
    (by simp [__eo_to_smt_type, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
      SmtEval.native_and, __smtx_inhabited_type]) hx

theorem typeof_real {x : Node} (h : x.smtTypeF = .Real) : __eo_typeof x.toEo = .UOp .Real := by
  have hx : __smtx_typeof (__eo_to_smt x.toEo) = SmtType.Real := smtType_of h
  exact LogosFacts.eo_typeof_of_smt _ _ (by rw [hx]; simp)
    (by simp [__eo_to_smt_type, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
      SmtEval.native_and, __smtx_inhabited_type]) hx

theorem toReal_toEo {x : Node} (h : checkedArith x = true) :
    (toReal x).toEo = __eo_ite (__eo_eq (__eo_typeof x.toEo) (.UOp .Int))
      (.Apply (.UOp .to_real) x.toEo) x.toEo := by
  rcases checked_cases h with hx | hx
  · simp [toReal, checkedInt_eq h, isInt, hx, typeof_int hx, toEo_k1 (k := .TO_REAL) rfl, __eo_eq, __eo_ite,
      native_teq, native_ite]
  · simp [toReal, checkedInt_eq h, isInt, hx, typeof_real hx, __eo_eq, __eo_ite, native_teq, native_ite]

theorem zeroOf_toEo {x : Node} (h : checkedArith x = true) :
    (zeroOf x).toEo = __arith_mk_zero (__eo_typeof x.toEo) := by
  rcases checked_cases h with hx | hx
  · simp [zeroOf, checkedInt_eq h, isInt, hx, typeof_int hx, toEo_intC, __arith_mk_zero]
  · simp [zeroOf, checkedInt_eq h, isInt, hx, typeof_real hx, toEo_ratC, __arith_mk_zero, native_mk_rational]

theorem typeof_arith {x : Node} (h : checkedArith x = true) :
    __eo_typeof x.toEo = if isInt x.smtTypeF then .UOp .Int else .UOp .Real := by
  rcases checked_cases h with hx | hx
  · simp [isInt, hx, typeof_int hx]
  · simp [isInt, hx, typeof_real hx]

omit [LogosFacts] in
theorem ne_stuck_arith {x : Node} (h : checkedArith x = true) : x.toEo ≠ .Stuck :=
  toEo_ne_stuck (by rcases checked_cases h with hx | hx <;> rw [hx] <;> simp)

omit [LogosFacts] in
theorem int_of {x : Node} (h : checkedInt x = true) : x.smtTypeF = .Int :=
  checked_smtTypeF (t := .integer) (eq_of_beq h)

omit [LogosFacts] in
theorem divTotalLemma_gen {a b k : Node} (h : ∀ i, b ≠ .const (.integer i)) :
    divTotalLemma a b k = mkNode .AND #[mkNode .IMPLIES #[mkNode .GT #[b, intC 0], divBounds a b k (intC 1)],
      mkNode .IMPLIES #[mkNode .LT #[b, intC 0], divBounds a b k (intC (-1))]] := by
  unfold divTotalLemma; split
  · exact absurd rfl (h _)
  · rfl

omit [LogosFacts] in
theorem divisorOk_gen {b : Node} (h : ∀ i, b ≠ .const (.integer i)) : divisorOk b = notNumeral b := by
  unfold divisorOk; split
  · exact absurd rfl (h _)
  · rfl

set_option linter.unusedSimpArgs false in
omit [LogosFacts] in
/-- The `div_total` lemma: Logos's, for an integer divisor `b` and quotient `k`. -/
theorem divTotalLemma_toEo {a b : Node} (ha : a.smtTypeF = .Int) (hb : b.smtTypeF = .Int)
    (hd : divisorOk b = true) :
    let k := mkPurifySkolem (mkNode .INTS_DIVISION_TOTAL #[a, b])
    let v1 := Term.Apply (Term.UOp UserOp._at_purify)
      (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) a.toEo) b.toEo)
    let v2 := Term.Apply (Term.UOp UserOp.plus) v1
    let v3 := Term.Apply (Term.UOp UserOp.mult) b.toEo
    let v4 := Term.Apply (Term.UOp UserOp.lt) a.toEo
    let v5 := Term.Apply (Term.UOp UserOp.and) (Term.Apply (Term.Apply (Term.UOp UserOp.leq)
      (Term.Apply v3 (Term.Apply (Term.Apply (Term.UOp UserOp.mult) v1) (Term.Numeral 1)))) a.toEo)
    (divTotalLemma a b k).toEo =
    (__eo_ite (__eo_is_z b.toEo) (__eo_requires (__eo_eq b.toEo (Term.Numeral 0)) (Term.Boolean false) (__eo_mk_apply v5 (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.and) (__eo_mk_apply v4 (__eo_mk_apply v3 (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.mult) (__eo_mk_apply v2 (__eo_mk_apply (__eo_mk_apply (Term.UOp UserOp.plus) (__eo_ite (__eo_is_neg b.toEo) (Term.Numeral (-1 : native_Int)) (Term.Numeral 1))) (Term.Numeral 0)))) (Term.Numeral 1))))) (Term.Boolean true)))) (Term.Apply (Term.Apply (Term.UOp UserOp.and) (Term.Apply (Term.Apply (Term.UOp UserOp.imp) (Term.Apply (Term.Apply (Term.UOp UserOp.gt) b.toEo) (Term.Numeral 0))) (Term.Apply v5 (Term.Apply (Term.Apply (Term.UOp UserOp.and) (Term.Apply v4 (Term.Apply v3 (Term.Apply (Term.Apply (Term.UOp UserOp.mult) (Term.Apply v2 (Term.Apply (Term.Apply (Term.UOp UserOp.plus) (Term.Numeral 1)) (Term.Numeral 0)))) (Term.Numeral 1))))) (Term.Boolean true))))) (Term.Apply (Term.Apply (Term.UOp UserOp.and) (Term.Apply (Term.Apply (Term.UOp UserOp.imp) (Term.Apply (Term.Apply (Term.UOp UserOp.lt) b.toEo) (Term.Numeral 0))) (Term.Apply v5 (Term.Apply (Term.Apply (Term.UOp UserOp.and) (Term.Apply v4 (Term.Apply v3 (Term.Apply (Term.Apply (Term.UOp UserOp.mult) (Term.Apply v2 (Term.Apply (Term.Apply (Term.UOp UserOp.plus) (Term.Numeral (-1 : native_Int))) (Term.Numeral 0)))) (Term.Numeral 1))))) (Term.Boolean true))))) (Term.Boolean true)))) := by
  intro k v1 v2 v3 v4 v5
  have haT : __smtx_typeof (__eo_to_smt a.toEo) = .Int := smtType_of ha
  have hbT : __smtx_typeof (__eo_to_smt b.toEo) = .Int := smtType_of hb
  have hkT := ty_purify (ty_div_total haT hbT)
  have has : a.toEo ≠ .Stuck := toEo_ne_stuck (by rw [ha]; simp)
  have hbs : b.toEo ≠ .Stuck := toEo_ne_stuck (by rw [hb]; simp)
  by_cases hc : ∃ i, b = .const (.integer i)
  · obtain ⟨i, rfl⟩ := hc
    have hi : i ≠ 0 := by simpa [divisorOk] using hd
    rw [toEo_cint] at hkT hbs hbT
    by_cases hneg : i < 0
    all_goals simp [k, v1, v2, v3, v4, v5, divTotalLemma, divBounds, mkNode, Node.toEo_app, Op.eoShape,
      Kind.eoShape, AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, toEo_purifyN,
      toEo_intC, typedNil, typedNilOfType, hkT, hbT, __eo_is_z, __eo_is_z_internal, __eo_eq,
      __eo_requires, __eo_is_neg, __eo_ite, native_teq, native_ite, native_not, native_and,
      native_zlt, mkApp, hi, hi.symm, hneg, toEo_cint, has]
  · have hc' : ∀ i, b ≠ .const (.integer i) := fun i h => hc ⟨i, h⟩
    rw [divisorOk_gen hc'] at hd
    rw [divTotalLemma_gen hc', is_z_false hd hbs]
    simp [k, v1, v2, v3, v4, v5, divBounds, mkNode, Node.toEo_app, Op.eoShape,
      Kind.eoShape, AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, toEo_purifyN,
      toEo_intC, typedNil, typedNilOfType, hkT, hbT, __eo_ite, native_teq, native_ite]

omit [LogosFacts] in
theorem divTotalLemma_ne_stuck (a b k : Node) : (divTotalLemma a b k).toEo ≠ .Stuck := by
  unfold divTotalLemma; split <;> simp [toEo_and2, divBounds]

set_option linter.unusedSimpArgs false in
theorem predOf_toEo {t : Node} (hok : Ok t = true) :
    (predOf t).toEo = __arith_reduction_pred t.toEo := by
  unfold Ok at hok
  split at hok
  all_goals simp only [predOf, resultOf, lemmaOf, withLemma, toIntBounds]
  · -- is_int
    simp [mkNode, eqNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts,
      Nil.eval, eoRightAssocNil, eoApp2, toEo_purifyN, toEo_ratC, __arith_reduction_pred,
      native_mk_rational]
  · -- to_int
    simp [mkNode, eqNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts,
      Nil.eval, eoRightAssocNil, eoApp2, toEo_purifyN, toEo_ratC, __arith_reduction_pred,
      native_mk_rational]
  · -- abs
    rename_i u
    have hs := ne_stuck_arith hok
    rcases checked_cases hok with hu | hu
    all_goals simp [mkNode, eqNode, iteNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo,
      Arity.accepts, __arith_reduction_pred, zeroOf, checkedInt_eq hok, isInt, hu, typeof_arith hok, mkApp, hs,
      toEo_intC, toEo_ratC, __arith_mk_zero, native_mk_rational]
  · -- /
    rename_i u v
    simp only [Bool.and_eq_true] at hok
    have hus := ne_stuck_arith hok.1
    have hvs := ne_stuck_arith hok.2
    rcases checked_cases hok.1 with hu | hu <;> rcases checked_cases hok.2 with hv | hv
    all_goals simp [mkNode, eqNode, iteNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo,
      Arity.accepts, __arith_reduction_pred, zeroOf, toReal, checkedInt_eq hok.1, checkedInt_eq hok.2, isInt, hu, hv, typeof_arith hok.1,
      typeof_arith hok.2, mkApp, hus, hvs, toEo_intC, toEo_ratC, __arith_mk_zero, toEo_divz,
      __eo_eq, __eo_ite, native_teq, native_ite, native_mk_rational]
  · -- /_total
    rename_i u v
    simp only [Bool.and_eq_true] at hok
    have hus := ne_stuck_arith hok.1
    have hvs := ne_stuck_arith hok.2
    rcases checked_cases hok.2 with hv | hv
    · have hvT : __smtx_typeof (__eo_to_smt v.toEo) = _ := smtType_of hv
      have hr := typeof_tm_real (ty_to_real hvT)
      have hn := ty_to_real hvT
      rcases checked_cases hok.1 with hu | hu
      all_goals simp [mkNode, eqNode, notNode, Node.toEo_app, Op.eoShape, Kind.eoShape,
        AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, __arith_reduction_pred,
        toReal, checkedInt_eq hok.1, checkedInt_eq hok.2, isInt, hu, hv, typeof_arith hok.1, typeof_arith hok.2, mkApp, hus, hvs, toEo_ratC,
        toEo_purifyN, typedNil, typedNilOfType, hn, hr, __eo_eq, __eo_ite, native_teq, native_ite,
        __eo_nil, __eo_nil_mult, __arith_mk_one, native_mk_rational]
    · have hvT : __smtx_typeof (__eo_to_smt v.toEo) = _ := smtType_of hv
      rcases checked_cases hok.1 with hu | hu
      all_goals simp [mkNode, eqNode, notNode, Node.toEo_app, Op.eoShape, Kind.eoShape,
        AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, __arith_reduction_pred,
        toReal, checkedInt_eq hok.1, checkedInt_eq hok.2, isInt, hu, hv, typeof_arith hok.1, typeof_arith hok.2, mkApp, hus, hvs, toEo_ratC,
        toEo_purifyN, typedNil, typedNilOfType, hvT, __eo_eq, __eo_ite, native_teq, native_ite,
        __eo_nil, __eo_nil_mult, __arith_mk_one, native_mk_rational]
  · -- div
    simp [mkNode, eqNode, iteNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo,
      Arity.accepts, __arith_reduction_pred, toEo_intC, toEo_intdivz]
  · -- mod
    simp [mkNode, eqNode, iteNode, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo,
      Arity.accepts, __arith_reduction_pred, toEo_intC, toEo_modz]
  · -- div_total
    rename_i a b
    simp only [Bool.and_eq_true] at hok
    have hl := divTotalLemma_toEo (int_of hok.1.1) (int_of hok.1.2) hok.2
    simp only at hl
    rw [show mkNode .INTS_DIVISION_TOTAL #[a, b] = Node.app (.kind .INTS_DIVISION_TOTAL) ⟨[a, b]⟩
      from rfl] at hl
    rw [show (Node.app (.kind .INTS_DIVISION_TOTAL) ⟨[a, b]⟩).toEo =
      Term.Apply (Term.Apply (Term.UOp .div_total) a.toEo) b.toEo from toEo_k2 rfl a b]
    simp only [__arith_reduction_pred]
    rw [← hl]
    simp [toEo_and2, toEo_eqN, toEo_purifyN, mkApp, divTotalLemma_ne_stuck,
      show (Node.app (.kind .INTS_DIVISION_TOTAL) ⟨[a, b]⟩).toEo =
        Term.Apply (Term.Apply (Term.UOp .div_total) a.toEo) b.toEo from toEo_k2 rfl a b]
  · -- mod_total
    rename_i a b
    simp only [Bool.and_eq_true] at hok
    have hb := int_of hok.1.2
    have hbT : __smtx_typeof (__eo_to_smt b.toEo) = _ := smtType_of hb
    have hl := divTotalLemma_toEo (int_of hok.1.1) hb hok.2
    simp only at hl
    rw [show (Node.app (.kind .INTS_MODULUS_TOTAL) ⟨[a, b]⟩).toEo =
      Term.Apply (Term.Apply (Term.UOp .mod_total) a.toEo) b.toEo from toEo_k2 rfl a b]
    simp only [__arith_reduction_pred]
    rw [← hl]
    simp [toEo_and2, toEo_eqN, toEo_purifyN, mkApp, divTotalLemma_ne_stuck, mkNode, Node.toEo_app,
      Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2,
      typedNil, typedNilOfType, hbT,
      show (Node.app (.kind .INTS_MODULUS_TOTAL) ⟨[a, b]⟩).toEo =
        Term.Apply (Term.Apply (Term.UOp .mod_total) a.toEo) b.toEo from toEo_k2 rfl a b]
  · simp at hok

end

end Telos.ArithRedProof
