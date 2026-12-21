import TelosProofs.Core.Node.CheckedSort

/-!
# Typing of datatype and tuple operators

Characterize a constructor by its list of resolved field sorts. Application,
selection, testing and update all use that same list. Tuples use an implicit
single-constructor declaration.
-/

open Smtm SmtEval

namespace Telos.Node

private noncomputable def arrows (res : SmtType) (xs : List TypeNode) : SmtType :=
  xs.foldr (fun t r => .DtcAppType t.asTy r) res

private noncomputable def fields (xs : List TypeNode) : SmtDatatypeCons :=
  xs.foldr (fun t c => .cons t.asTy c) .unit

private theorem arrows_ne {res : SmtType} (hne : res ≠ .None) (xs : List TypeNode) :
    arrows res xs ≠ .None := by
  cases xs <;> simp [arrows, hne]

private theorem apply_arrows (res : SmtType) (xs : List TypeNode) :
    (xs.map TypeNode.asTy).foldl __smtx_typeof_apply (arrows res xs) = res := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have step : __smtx_typeof_apply (.DtcAppType t.asTy (arrows res ts)) t.asTy =
        arrows res ts := by
      simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, TypeNode.asTy_ne]
    rw [List.map_cons, List.foldl_cons]
    exact (congrArg (List.foldl __smtx_typeof_apply · (ts.map TypeNode.asTy)) step).trans ih

private structure Constructor (s : native_String) (D : SmtDatatypeDecl) (i : Nat)
    (xs : List TypeNode) : Prop where
  wf : __smtx_type_wf (.Datatype s D) = true
  valid : ∀ t ∈ xs, t.valid = true
  size : __smtx_dt_num_sels (__smtx_dd_lookup s D) i = xs.length
  ctor : __smtx_typeof_dt_cons_rec (.Datatype s D) (__smtx_dt_resolve (__smtx_dd_lookup s D) D) i =
    arrows (.Datatype s D) xs
  sel : ∀ j t, xs[j]? = some t → __smtx_ret_typeof_sel s D i j = t.asTy

private theorem Constructor.select {s D i xs} (hc : Constructor s D i xs)
    {j : Nat} {t : TypeNode} (h : xs[j]? = some t) :
    selAppTy s D i j (.Datatype s D) = t.asTy := by
  have hw := (t.valid_sound (hc.valid _ (List.mem_of_getElem? h))).wf
  simp [selAppTy, hc.sel j t h, __smtx_typeof_guard_wf, hw, __smtx_typeof_apply,
    __smtx_typeof_guard, native_ite, native_Teq]

private theorem Constructor.update {s D i xs} (hc : Constructor s D i xs)
    {j : Nat} {t : TypeNode} (h : xs[j]? = some t) :
    updateTy s D i j (.Datatype s D) t.asTy = .Datatype s D := by
  let T := SmtType.Datatype s D
  let C := arrows T xs
  have step : ∀ n, n ≤ xs.length →
      updateFieldsTy s D i j T t.asTy n C =
        ((xs.take n).map TypeNode.asTy).foldl __smtx_typeof_apply C := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hl : n < xs.length := hn
      rw [updateFieldsTy, ih (Nat.le_of_lt hl), List.take_succ_eq_append_getElem hl,
        List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      congr 1
      split
      · rename_i he
        have heq : j = n := of_decide_eq_true he
        subst n
        rw [List.getElem?_eq_getElem hl] at h
        rw [Option.some.inj h]
      · exact hc.select (List.getElem?_eq_getElem hl)
  have endEq := step xs.length (Nat.le_refl _)
  rw [List.take_length, apply_arrows] at endEq
  have hlt := List.getElem?_eq_some_iff.mp h
  have index : native_zlt (native_nat_to_int j) (native_nat_to_int xs.length) = true := by
    simp [native_zlt, native_nat_to_int, hlt.choose]
  have ne := arrows_ne (res := T) (by simp [T]) xs
  simp only [updateTy, hc.size, index, hc.ctor, __smtx_typeof_guard_wf, hc.wf, native_ite, ↓reduceIte]
  unfold C T at endEq
  rw [endEq]
  simp [__smtx_typeof_ite, __smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq,
    show arrows (.Datatype s D) xs ≠ .None from ne]


private theorem ctor_fields (T : SmtType) (d : SmtDatatype) (xs : List TypeNode) :
    __smtx_typeof_dt_cons_rec T (.sum (fields xs) d) 0 = arrows T xs := by
  induction xs with
  | nil => rw [show fields [] = .unit from rfl, __smtx_typeof_dt_cons_rec]; rfl
  | cons t ts ih =>
    rw [show fields (t :: ts) = .cons t.asTy (fields ts) from rfl,
      __smtx_typeof_dt_cons_rec, ih]; rfl

private theorem sel_fields (d : SmtDatatype) (xs : List TypeNode) (j : Nat) (t : TypeNode)
    (h : xs[j]? = some t) :
    __smtx_ret_typeof_sel_rec (.sum (fields xs) d) 0 j = t.asTy := by
  induction xs generalizing j with
  | nil => contradiction
  | cons x xs ih =>
    rw [show fields (x :: xs) = .cons x.asTy (fields xs) from rfl]
    cases j with
    | zero => simp at h; subst t; rw [__smtx_ret_typeof_sel_rec]
    | succ j => rw [__smtx_ret_typeof_sel_rec]; exact ih j h

private theorem size_fields (xs : List TypeNode) : __smtx_dtc_num_sels (fields xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem fields_resolve (xs : List TypeNode) (D : SmtDatatypeDecl)
    (h : ∀ t ∈ xs, t.valid = true) :
    __smtx_dtc_resolve (fields xs) D = fields xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have hn : ∀ s, x.asTy ≠ .TypeRef s := by
      intro s he
      have hw := (x.valid_sound h.1).wf
      rw [he] at hw
      simp [__smtx_type_wf, __smtx_type_wf_component, native_and, __smtx_inhabited_type] at hw
    change __smtx_dtc_resolve (.cons x.asTy (fields xs)) D = _
    rw [__smtx_dtc_resolve.eq_2 _ _ _ hn, ih h.2]; rfl

private theorem tupleFields_ok {t : TypeNode} {xs : List TypeNode} (hv : t.valid = true)
    (h : t.tupleFields? = some xs) :
    t.asTy = tupleSmt (fields xs) ∧ t.tupleFields = fields xs ∧ ∀ x ∈ xs, x.valid = true := by
  cases t <;> try contradiction
  case unitTuple =>
    simp [TypeNode.tupleFields?] at h
    subst xs
    exact ⟨rfl, rfl, by simp⟩
  case tuple a r =>
    simp only [TypeNode.valid, Bool.and_eq_true] at hv
    simp [TypeNode.tupleFields?] at h
    obtain ⟨ys, hy, rfl⟩ := h
    obtain ⟨_, eq, hs⟩ := tupleFields_ok hv.2 hy
    rw [TypeNode.asTy, TypeNode.tupleFields, eq]
    exact ⟨rfl, rfl, List.forall_mem_cons.mpr ⟨hv.1.1.2, hs⟩⟩

private noncomputable abbrev tupName := native_string_lit "@Tuple"
private noncomputable abbrev tupDecl (xs : List TypeNode) := __eo_to_smt_tuple_decl (.sum (fields xs) .null)

private theorem tuple_constructor (xs : List TypeNode)
    (hw : __smtx_type_wf (tupleSmt (fields xs)) = true) (hv : ∀ x ∈ xs, x.valid = true) :
    Constructor tupName (tupDecl xs) 0 xs := by
  have h : __smtx_dd_lookup tupName (tupDecl xs) = .sum (fields xs) .null := by
    simp [tupDecl, __eo_to_smt_tuple_decl, __smtx_dd_lookup, native_streq, native_ite, tupName]
  refine ⟨hw, hv, ?_, ?_, ?_⟩
  · rw [h]; exact size_fields xs
  · rw [h, __smtx_dt_resolve, fields_resolve xs _ hv]; apply ctor_fields
  · intro j t ht
    rw [__smtx_ret_typeof_sel, h, __smtx_dt_resolve, fields_resolve xs _ hv]
    exact sel_fields _ xs j t ht


private theorem tuple_prep {xs : List TypeNode} (hc : Constructor tupName (tupDecl xs) 0 xs)
    (res : SmtType) :
    prepTy (tupDecl xs) (tupleSmt (fields xs)) xs.length (arrows res xs) = res := by
  have step : ∀ n, n ≤ xs.length →
      prepTy (tupDecl xs) (tupleSmt (fields xs)) n (arrows res xs) =
        ((xs.take n).map TypeNode.asTy).foldl __smtx_typeof_apply (arrows res xs) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hl : n < xs.length := hn
      have hs := hc.select (List.getElem?_eq_getElem hl)
      rw [prepTy, ih (Nat.le_of_lt hl), List.take_succ_eq_append_getElem hl, List.map_append,
        List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      exact congrArg (__smtx_typeof_apply _) hs
  rw [step xs.length (Nat.le_refl _), List.take_length, apply_arrows]

private theorem tuple_exists {t : TypeNode} (hv : t.valid = true) (htu : t.isTuple = true) :
    ∃ xs, t.tupleFields? = some xs := by
  cases t <;> try contradiction
  case unitTuple => exact ⟨[], rfl⟩
  case tuple a r =>
    simp only [TypeNode.valid, Bool.and_eq_true] at hv
    obtain ⟨xs, hx⟩ := tuple_exists hv.2 hv.1.2
    exact ⟨a :: xs, by simp [TypeNode.tupleFields?, hx]⟩

theorem tuple_unit_ty : kindTy .TUPLE_UNIT [] = some TypeNode.unitTuple.asTy := by
  have hc := tuple_constructor [] (tuple_wf (c := .unit) rfl) (by simp)
  change some (__smtx_typeof_guard_wf (.Datatype tupName (tupDecl []))
    (__smtx_typeof_dt_cons_rec (.Datatype tupName (tupDecl []))
      (__smtx_dt_resolve (__smtx_dd_lookup tupName (tupDecl [])) (tupDecl [])) 0)) = _
  rw [hc.ctor, __smtx_typeof_guard_wf, hc.wf]
  rfl

theorem tuple_cons_ty {a r : TypeNode} (h : (a.tuple r).valid = true) :
    tupleTy a.asTy r.asTy = (a.tuple r).asTy := by
  have hw := ((a.tuple r).valid_sound h).wf
  simp only [TypeNode.valid, Bool.and_eq_true] at h
  obtain ⟨xs, hx⟩ := tuple_exists h.2 h.1.2
  obtain ⟨he, hf, hv⟩ := tupleFields_ok h.2 hx
  have hr := (r.valid_sound h.2).wf
  rw [he] at hr
  have hc := tuple_constructor xs hr hv
  rw [TypeNode.asTy, hf] at hw
  have hh := tuple_constructor (a :: xs) hw (List.forall_mem_cons.mpr ⟨h.1.1.2, hv⟩)
  let D := tupDecl (a :: xs)
  let T := SmtType.Datatype tupName D
  have ha : __smtx_typeof_apply (__smtx_typeof_guard_wf T
      (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup tupName D) D) 0))
      a.asTy = arrows T xs := by
    rw [hh.ctor, __smtx_typeof_guard_wf, hh.wf]
    change __smtx_typeof_apply (.DtcAppType a.asTy (arrows T xs)) a.asTy = _
    simp [__smtx_typeof_apply, __smtx_typeof_guard, native_ite, native_Teq, TypeNode.asTy_ne]
  rw [he, TypeNode.asTy, hf]
  change native_ite (native_and (native_and (native_streq tupName tupName)
    (native_streq tupName tupName)) (__smtx_type_wf T))
    (prepTy (tupDecl xs) (tupleSmt (fields xs)) (__smtx_dtc_num_sels (fields xs))
      (__smtx_typeof_apply (__smtx_typeof_guard_wf T
        (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup tupName D) D) 0))
        a.asTy)) .None = T
  rw [ha, size_fields, tuple_prep hc, hh.wf]
  simp [native_ite, native_and, native_streq]


private theorem tuple_field_ty {t u : TypeNode} {i : Int} (h : tupleField t i = some u) :
    tupleIndexTy i t.asTy = u.asTy ∧ tupleUpdateTy i t.asTy u.asTy = t.asTy := by
  unfold tupleField at h
  by_cases hg : 0 ≤ i && t.valid
  · simp [guard, hg, Option.bind_eq_some_iff] at h
    obtain ⟨xs, hx, hu⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨he, _, hv⟩ := tupleFields_ok hg.2 hx
    have hw := (t.valid_sound hg.2).wf
    rw [he] at hw ⊢
    have hc := tuple_constructor xs hw hv
    have hi : native_and (native_and (native_streq tupName tupName)
        (native_streq tupName tupName)) (native_zleq 0 i) = true := by
      simp [native_and, native_streq, native_zleq, hg.1]
    change native_ite _ (selAppTy tupName (tupDecl xs) 0 i.toNat (tupleSmt (fields xs))) .None =
        u.asTy ∧ (if _ then updateTy tupName (tupDecl xs) 0 i.toNat
          (tupleSmt (fields xs)) u.asTy else .None) = tupleSmt (fields xs)
    rw [hi]
    exact ⟨hc.select hu, hc.update hu⟩
  · simp [guard, hg, Option.bind_eq_some_iff] at h

theorem checkIndexed_sound {k : Kind} {is : List Int} {ts : List TypeNode} {t : TypeNode}
    (h : checkIndexed k is ts = some t) : indexedTy k is (ts.map TypeNode.asTy) = some t.asTy := by
  unfold checkIndexed at h
  split at h <;> try contradiction
  · simp at h
    obtain ⟨hi, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, hi]
  · simp at h
    obtain ⟨⟨hi, hj⟩, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, hi, hj]
  · simp at h
    obtain ⟨⟨hl, hle, hh⟩, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, bvExtractTy, hl]
    omega
  · simp at h
    obtain ⟨⟨hi, hw⟩, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, bvRepeatTy, hi, Int.toNat_of_nonneg hw]
  · simp at h
    obtain ⟨⟨hi, hw⟩, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, bvExtendTy, hi, Int.toNat_of_nonneg hw]
  · simp at h
    obtain ⟨⟨hi, hw⟩, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, bvExtendTy, hi, Int.toNat_of_nonneg hw]
  · simp at h
    obtain ⟨hi, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, bvRotateTy, hi]
  · simp at h
    obtain ⟨hi, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, bvRotateTy, hi]
  · simp at h
    obtain ⟨hi, rfl⟩ := h
    simp [indexedTy, TypeNode.asTy, intToBvTy, hi]
  · exact congrArg some (tuple_field_ty h).1
  · simp at h
    obtain ⟨hu, rfl⟩ := h
    exact congrArg some (tuple_field_ty hu).2


private theorem lookup_ok (s : String) (d : DtDecl) {f : Dt} (h : d.lookup? s = some f) :
    __smtx_dd_lookup (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) =
      __eo_to_smt_datatype f.toEo := by
  induction d, s using DtDecl.lookup?.induct with
  | case1 => contradiction
  | case2 n x ds s he =>
    simp [DtDecl.lookup?, he] at h
    subst f
    simp [DtDecl.toEo, __eo_to_smt_datatype_decl, __smtx_dd_lookup, TypeNode.streq,
      native_ite, beq_iff_eq.mp he]
  | case3 n x ds s he ih =>
    simp [DtDecl.lookup?, he] at h
    simp [DtDecl.toEo, __eo_to_smt_datatype_decl, __smtx_dd_lookup, TypeNode.streq,
      native_ite, ih h, Ne.symm (mt beq_iff_eq.mpr he)]

private theorem lookup_fields (s : String) (d : DtDecl) {f : Dt} {full known : Std.HashSet String}
    (h : d.lookup? s = some f) (hc : d.checkNames full = some known) :
    f.checkFields full = true := by
  match d with
  | .nil => contradiction
  | .cons n x ds =>
    rw [DtDecl.checkNames, DtDecl.checkCons] at hc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨ks, hk, hc⟩ := hc
    simp only [guard] at hc
    split at hc
    case isFalse => obtain ⟨_, ha, _⟩ := hc; contradiction
    rename_i hfields
    simp only [Bool.and_eq_true] at hfields
    rw [DtDecl.lookup?] at h
    split at h
    · cases h
      exact hfields.1.2
    · exact lookup_fields s ds h hk

private theorem resolve_field (d : DtDecl) (hd : d.checkNames d.names = some d.names)
    (x : TypeNode) (xs : SmtDatatypeCons)
    (h : (match x with
       | .typeRef s => DtDecl.userName s && d.names.contains s
       | _ => x.componentKind && x.valid) = true) :
    (x.resolveIn d).valid = true ∧
    __smtx_dtc_resolve (.cons (__eo_to_smt_type x.toEo) xs) (__eo_to_smt_datatype_decl d.toEo) =
      .cons (x.resolveIn d).asTy (__smtx_dtc_resolve xs (__eo_to_smt_datatype_decl d.toEo)) := by
  split at h <;> rw [Bool.and_eq_true] at h
  · simp [TypeNode.resolveIn, TypeNode.valid, DtDecl.checkedNames_eq, h.1, hd, h.2, TypeNode.toEo, __eo_to_smt_type,
      TypeNode.reserved h.1, native_ite, __smtx_dtc_resolve, TypeNode.asTy]
  · rename_i hn
    have hv := x.valid_sound h.2
    have he : ∀ s, x.asTy ≠ .TypeRef s := by
      intro s he
      have hw := hv.wf
      rw [he] at hw
      simp [__smtx_type_wf, __smtx_type_wf_component, native_and, __smtx_inhabited_type] at hw
    rw [TypeNode.resolveIn.eq_2 _ _ hn, hv.translation, __smtx_dtc_resolve.eq_2 _ _ _ he]
    exact ⟨h.2, rfl⟩

private theorem resolve_fields (d : DtDecl) (hd : d.checkNames d.names = some d.names)
    (c : DtCons) (hc : c.checkFields d.names = true) :
    let xs := c.toList.map (TypeNode.resolveIn d)
    (∀ x ∈ xs, x.valid = true) ∧
    __smtx_dtc_num_sels (__eo_to_smt_datatype_cons c.toEo) = xs.length ∧
    __smtx_dtc_resolve (__eo_to_smt_datatype_cons c.toEo) (__eo_to_smt_datatype_decl d.toEo) =
      fields xs := by
  match c with
  | .unit => exact ⟨by simp [DtCons.toList], rfl, rfl⟩
  | .cons t c =>
    simp only [DtCons.checkFields, Bool.and_eq_true] at hc
    obtain ⟨ht, he⟩ := resolve_field d hd t (__eo_to_smt_datatype_cons c.toEo) hc.1
    obtain ⟨hv, hn, hr⟩ := resolve_fields d hd c hc.2
    simp only [DtCons.toList, List.map_cons, List.forall_mem_cons, DtCons.toEo,
      __eo_to_smt_datatype_cons, he, hr, __smtx_dtc_num_sels, hn, List.length_cons]
    exact ⟨⟨ht, hv⟩, trivial, rfl⟩

private theorem lookup_ctor (d : DtDecl) (hd : d.checkNames d.names = some d.names)
    (f : Dt) (hf : f.checkFields d.names = true) (i : Nat) {c : DtCons}
    (hc : f.toList[i]? = some c) (T : SmtType) :
    let xs := c.toList.map (TypeNode.resolveIn d)
    let F := __eo_to_smt_datatype f.toEo
    let R := __smtx_dt_resolve F (__eo_to_smt_datatype_decl d.toEo)
    (∀ t ∈ xs, t.valid = true) ∧
    __smtx_dt_num_sels F i = xs.length ∧
    __smtx_typeof_dt_cons_rec T R i = arrows T xs ∧
    ∀ j t, xs[j]? = some t → __smtx_ret_typeof_sel_rec R i j = t.asTy := by
  match f, i with
  | .null, _ => simp [Dt.toList] at hc
  | .sum a r, 0 =>
    simp [Dt.toList] at hc
    subst c
    simp only [Dt.checkFields, Bool.and_eq_true] at hf
    obtain ⟨hv, hn, he⟩ := resolve_fields d hd a hf.1
    simp only [Dt.toEo, __eo_to_smt_datatype, __smtx_dt_resolve, he]
    exact ⟨hv, hn, ctor_fields _ _ _, sel_fields _ _⟩
  | .sum a r, i + 1 =>
    simp only [Dt.checkFields, Bool.and_eq_true] at hf
    simp only [Dt.toEo, __eo_to_smt_datatype, __smtx_dt_resolve, __smtx_dt_num_sels,
      __smtx_typeof_dt_cons_rec, __smtx_ret_typeof_sel_rec]
    exact lookup_ctor d hd r hf.2 i (c := c) hc T

private theorem dt_constructor {s : String} {d : DtDecl} {i : Nat} {xs : List TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs) :
    Constructor (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i xs := by
  have hw := (TypeNode.valid_sound _ hv).wf
  have hd := (TypeNode.valid_decl hv).2.1
  simp [TypeNode.dtFields?, TypeNode.dtConstructors?, Option.bind_eq_some_iff] at h
  obtain ⟨_, ⟨f, hf, rfl⟩, c, hc, rfl⟩ := h
  have H := lookup_ctor d hd f (lookup_fields s d hf hd) i hc
    (.Datatype (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo))
  have eq := lookup_ok s d hf
  refine ⟨hw, H.1, ?_, ?_, ?_⟩
  · rw [eq]; exact H.2.1
  · rw [eq]; exact H.2.2.1
  · intro j t ht
    rw [__smtx_ret_typeof_sel, eq]
    exact H.2.2.2 j t ht

theorem constructor_apply {s : String} {d : DtDecl} {i : Nat} {xs : List TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs) :
    (xs.map TypeNode.asTy).foldl __smtx_typeof_apply (constructorTy s d i) =
      (TypeNode.datatype s d).asTy := by
  have hc := dt_constructor hv h
  simp only [constructorTy, dtConsTy, TypeNode.reserved (TypeNode.valid_decl hv).1,
    native_ite, Bool.false_eq_true, ↓reduceIte, __smtx_typeof_guard_wf, hc.wf, hc.ctor]
  exact apply_arrows _ _

/-- The result type and pending fields of a checked constructor value. -/
theorem dt_constructor_type {s : String} {d : DtDecl} {i : Nat} {xs : List TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs) :
    let a := native_string_lit s
    let dd := __eo_to_smt_datatype_decl d.toEo
    __smtx_typeof_dt_cons_rec (.Datatype a dd) (__smtx_dt_resolve (__smtx_dd_lookup a dd) dd) i =
      xs.foldr (fun t r => .DtcAppType t.asTy r) (.Datatype a dd : SmtType) :=
  (dt_constructor hv h).ctor

/-- Tuple values have the same constructor typing rule with a single constructor. -/
theorem tuple_constructor_type {t : TypeNode} {xs : List TypeNode} (hv : t.valid = true)
    (h : t.tupleFields? = some xs) :
    let a := native_string_lit "@Tuple"
    let dd := __eo_to_smt_tuple_decl (.sum t.tupleFields .null)
    __smtx_typeof_dt_cons_rec (.Datatype a dd) (__smtx_dt_resolve (__smtx_dd_lookup a dd) dd) 0 =
      xs.foldr (fun u r => .DtcAppType u.asTy r) (.Datatype a dd : SmtType) := by
  obtain ⟨he, hc, hxs⟩ := tupleFields_ok hv h
  have hw := (t.valid_sound hv).wf
  rw [he] at hw
  rw [hc]
  exact (tuple_constructor xs hw hxs).ctor

/-- A selector applied to the right constructor indexes the native field list. -/
theorem dt_arity {s : String} {d : DtDecl} {i : Nat} {xs : List TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs) :
    __smtx_dt_num_sels (__smtx_dd_lookup (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo)) i =
      xs.length := (dt_constructor hv h).size

theorem dt_tester {s : String} {d : DtDecl} {i : Nat} {xs : List TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs) :
    testerType (native_string_lit s) d.smtLayout i (TypeNode.datatype s d).asTy = .Bool := by
  have hc := dt_constructor hv h
  have hn := arrows_ne (res := (TypeNode.datatype s d).asTy) (TypeNode.asTy_ne _) xs
  rw [TypeNode.asTy] at hn
  simp [testerType, TypeNode.reserved (TypeNode.valid_decl hv).1, TypeNode.smtBlock_translation,
    TypeNode.asTy, hc.ctor, __smtx_typeof_guard, __smtx_typeof_apply, native_ite, native_Teq, hn]

/-- The resolved field also determines the range of the function used
for a selector on the wrong constructor. -/
theorem dt_selector_result {s : String} {d : DtDecl} {i j : Nat} {xs : List TypeNode} {t : TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs)
    (ht : xs[j]? = some t) :
    __smtx_ret_typeof_sel (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i j = t.asTy :=
  (dt_constructor hv h).sel j t ht

theorem dt_selector {s : String} {d : DtDecl} {i j : Nat} {xs : List TypeNode} {t : TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs)
    (ht : xs[j]? = some t) :
    selectorTy s d i j (TypeNode.datatype s d).asTy = t.asTy := by
  rw [selectorTy, selTy, TypeNode.reserved (TypeNode.valid_decl hv).1]
  exact (dt_constructor hv h).select ht

theorem dt_updater {s : String} {d : DtDecl} {i j : Nat} {xs : List TypeNode} {t : TypeNode}
    (hv : (TypeNode.datatype s d).valid = true)
    (h : (TypeNode.datatype s d).dtFields? i = some xs)
    (ht : xs[j]? = some t) :
    updaterTy s d i j (TypeNode.datatype s d).asTy t.asTy = (TypeNode.datatype s d).asTy := by
  rw [updaterTy, TypeNode.reserved (TypeNode.valid_decl hv).1, TypeNode.smtBlock_translation]
  exact (dt_constructor hv h).update ht

end Telos.Node
