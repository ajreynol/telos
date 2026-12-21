import Telos.Core.Node.CheckedType
import Telos.Core.Node.TypeRoundTrip

/-!
# Soundness of the native sort checks

The interpretation below belongs to verification. Telos checks a declaration
using the names in the whole block for scope and the already inhabited
suffix for productivity.
-/

open Eo Smtm SmtEval

namespace Telos

mutual

noncomputable def TypeNode.asTy : TypeNode → SmtType
  | .boolean => .Bool
  | .integer => .Int
  | .real => .Real
  | .string => .Seq .Char
  | .regExp => .RegLan
  | .bitVector w => .BitVec w.toNat
  | .array i e => .Map i.asTy e.asTy
  | .sequence e => .Seq e.asTy
  | .set e => .Set e.asTy
  | .function a r => .FunType a.asTy r.asTy
  | .sort i => .USort i
  | .datatype s d => .Datatype (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo)
  | .typeRef s => .TypeRef (native_string_lit s)
  | .unitTuple => Node.tupleSmt .unit
  | .tuple a r => Node.tupleSmt (.cons a.asTy r.tupleFields)

noncomputable def TypeNode.tupleFields : TypeNode → SmtDatatypeCons
  | .tuple a r => .cons a.asTy r.tupleFields
  | _ => .unit

end

namespace TypeNode

theorem asTy_ne (t : TypeNode) : t.asTy ≠ .None := by
  cases t <;> simp [asTy, Node.tupleSmt]

theorem asTy_ne_char (t : TypeNode) : t.asTy ≠ .Char := by
  cases t <;> simp [asTy, Node.tupleSmt]

structure ValidTy (t : TypeNode) : Prop where
  translation : __eo_to_smt_type t.toEo = t.asTy
  wf : __smtx_type_wf t.asTy = true
  simple : simpleTy t.asTy = true
  roundtrip : ofSmt t.asTy = some t

theorem ValidTy.component {t : TypeNode} (h : ValidTy t) (hc : t.componentKind = true) :
    __smtx_type_wf_component t.asTy = true := by
  have hw := h.wf
  cases t <;> first | contradiction | exact hw

theorem asTy_tuple {t : TypeNode} (h : t.isTuple = true) :
    t.asTy = Node.tupleSmt t.tupleFields := by
  cases t <;> first | contradiction | rfl

theorem reserved {s : String} (h : DtDecl.userName s = true) :
    __eo_to_smt_reserved_datatype_name (native_string_lit s) = false := by
  unfold __eo_to_smt_reserved_datatype_name
  change native_string_prefix_eq ['@'.toNat] _ = false
  cases he : s.toList with
  | nil => simp [native_string_lit, he, native_string_prefix_eq]
  | cons c cs =>
    simp [DtDecl.userName, String.front?_eq, he] at h
    simp [native_string_lit, he, native_string_prefix_eq]
    intro heq
    apply h
    simpa using congrArg Char.ofNat (show c.toNat = '@'.toNat from heq.symm)

private theorem simple_name {s : String} (h : DtDecl.userName s = true) :
    simpleName (native_string_lit s) = true := by
  rw [simpleName, reserved h]
  simp [native_string_lit, List.all_eq_true]

theorem streq (s t : String) :
    native_streq (native_string_lit s) (native_string_lit t) = (s == t) := by
  rw [Bool.eq_iff_iff]
  rw [native_streq, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  unfold native_string_lit at h
  apply String.toList_inj.mp
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Char.ofNat) h


private abbrev Names (full : Std.HashSet String) (D : SmtDatatypeDecl) : Prop :=
  ∀ s, __smtx_dd_has_dt (native_string_lit s) D = full.contains s ∧
    __smtx_decl_inhabited (native_string_lit s) D = full.contains s

private structure DeclOk (full known : Std.HashSet String) (d : DtDecl) : Prop where
  names : known = d.names
  scope : Names known (__eo_to_smt_datatype_decl d.toEo)
  simple : simpleDecl (__eo_to_smt_datatype_decl d.toEo) = true
  wf : ∀ D, Names full D → (∀ s, known.contains s = true → full.contains s = true) →
    __smtx_decl_wf_rec D (__eo_to_smt_datatype_decl d.toEo) = true
  roundtrip : dtDeclOfSmt (__eo_to_smt_datatype_decl d.toEo) = some d

private structure DtOk (full : Std.HashSet String) (d : Dt) : Prop where
  simple : simpleDt (__eo_to_smt_datatype d.toEo) = true
  wf : ∀ D, Names full D → __smtx_dt_wf_rec D (__eo_to_smt_datatype d.toEo) = true
  productive : ∀ known D, Names known D →
    __smtx_dt_inhabited (__eo_to_smt_datatype d.toEo) D = d.productive known
  roundtrip : dtOfSmt (__eo_to_smt_datatype d.toEo) = some d

private structure FieldsOk (full : Std.HashSet String) (c : DtCons) : Prop where
  simple : simpleFields (__eo_to_smt_datatype_cons c.toEo) = true
  wf : ∀ D, Names full D → __smtx_dt_cons_wf_rec D (__eo_to_smt_datatype_cons c.toEo) = true
  productive : ∀ known D, Names known D →
    __smtx_dt_cons_inhabited (__eo_to_smt_datatype_cons c.toEo) D = c.productive known
  roundtrip : dtConsOfSmt (__eo_to_smt_datatype_cons c.toEo) = some c

private theorem blockName {s : native_String} {D : SmtDatatypeDecl}
    (h : __smtx_dd_has_dt s D = true) : simpleBlockName s D = true := by
  rw [simpleBlockName.eq_def]
  split
  · simp [__smtx_dd_has_dt, native_or, native_streq] at h
    exact beq_iff_eq.mpr h
  · rfl

private theorem name_back (s : String) :
    String.ofList ((native_string_lit s).map Char.ofNat) = s := by
  simp [native_string_lit, List.map_map, Function.comp_def]

private theorem tuple_back (c : SmtDatatypeCons) : ofSmt (Node.tupleSmt c) = tupleOfSmt c := by
  rw [Node.tupleSmt, __eo_to_smt_tuple_decl, ofSmt]
  simp [name_back]

private theorem declValid {d : DtDecl} {known : Std.HashSet String} {s : String}
    (hd : DeclOk d.names known d) (hs : DtDecl.userName s = true)
    (hk : known.contains s = true) : ValidTy (.datatype s d) := by
  obtain ⟨rfl', scope, simple, wf, rt⟩ := hd
  subst known
  have mem := (scope s).1.trans hk
  have inh := (scope s).2.trans hk
  have hw := wf _ scope fun _ h => h
  have hn : native_string_lit s ≠ native_string_lit "@Tuple" := by
    intro he
    have hr := reserved hs
    rw [he] at hr
    contradiction
  constructor
  · simp [toEo, asTy, __eo_to_smt_type, native_ite, reserved hs]
  · simp [asTy, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
      __smtx_inhabited_type, inh, mem, hw, native_and]
  · simp [asTy, simpleTy, hn, simple_name hs, blockName mem, simple]
  · rw [asTy, Node.simpleDatatype_ofSmt (simple_name hs) (blockName mem), name_back, rt]
    rfl

private theorem tupleValid {t r : TypeNode} (ht : ValidTy t) (hc : t.componentKind = true)
    (hr : ValidTy r) (his : r.isTuple = true) : ValidTy (.tuple t r) := by
  have hs := hr.simple
  rw [asTy_tuple his] at hs
  simp [Node.tupleSmt, __eo_to_smt_tuple_decl, simpleTy, simpleTuple] at hs
  have ha : simpleTupleFields (.cons t.asTy r.tupleFields) = true := by
    simp [simpleTupleFields, ht.simple, ht.component hc, hs]
  have hw := Node.tuple_wf ha
  refine ⟨?_, hw, ?_, ?_⟩
  · rw [toEo, __eo_to_smt_type, ht.translation, hr.translation, asTy_tuple his]
    have he : __eo_to_smt_type_tuple t.asTy (Node.tupleSmt r.tupleFields) =
        Node.tupleSmt (.cons t.asTy r.tupleFields) := by
      simp [Node.tupleSmt, __eo_to_smt_tuple_decl, __eo_to_smt_type_tuple, native_streq,
        native_and, ht.component hc, native_ite]
    rw [he, hw]
    rfl
  · simp [asTy, Node.tupleSmt, __eo_to_smt_tuple_decl, simpleTy, simpleTuple, ha]
  · have hr' := hr.roundtrip
    rw [asTy_tuple his, tuple_back] at hr'
    simp [asTy, tuple_back, tupleOfSmt, ht.roundtrip, hr', Seq.seq]


private theorem consValid {s : String} {d : Dt} {rest : DtDecl} {full known : Std.HashSet String}
    (hs : DtDecl.userName s = true) (fresh : known.contains s = false) (hd : DtOk full d)
    (hp : d.productive known = true) (hr : DeclOk full known rest) :
    DeclOk full (known.insert s) (.cons s d rest) := by
  refine ⟨by rw [hr.names]; rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨scope, inh⟩ := hr.scope t
    simp only [DtDecl.toEo, __eo_to_smt_datatype_decl, __smtx_dd_has_dt, native_or, streq,
      __smtx_decl_inhabited, native_ite, scope, inh, hd.productive known _ hr.scope, hp,
      Std.HashSet.contains_insert]
    have he : (s == t) = (t == s) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
    rw [he]
    cases t == s <;> simp
  · simp [DtDecl.toEo, __eo_to_smt_datatype_decl, simpleDecl, simple_name hs, hd.simple, hr.simple]
  · intro D scope sub
    have mem := sub s (by simp)
    have tail := hr.wf D scope (fun t ht => sub t (by simp [Std.HashSet.contains_insert, ht]))
    simp [DtDecl.toEo, __eo_to_smt_datatype_decl, __smtx_decl_wf_rec, hd.wf D scope,
      __smtx_inhabited_type, (scope s).2, mem, tail, (hr.scope s).1, fresh, native_and, native_not]
  · simp [DtDecl.toEo, __eo_to_smt_datatype_decl, dtDeclOfSmt, name_back,
      hd.roundtrip, hr.roundtrip, Seq.seq]

private theorem refValid {s : String} {rest : DtCons} {full : Std.HashSet String}
    (hs : DtDecl.userName s = true) (mem : full.contains s = true) (hr : FieldsOk full rest) :
    FieldsOk full (.cons (.typeRef s) rest) := by
  constructor
  · simp [DtCons.toEo, __eo_to_smt_datatype_cons, toEo, __eo_to_smt_type, reserved hs,
      native_ite, simpleFields, simpleTy, simple_name hs, hr.simple]
  · intro D scope
    simp [DtCons.toEo, __eo_to_smt_datatype_cons, toEo, __eo_to_smt_type, reserved hs,
      native_ite, __smtx_dt_cons_wf_rec, (scope s).1, mem, hr.wf D scope, native_and]
  · intro known D scope
    simp [DtCons.toEo, __eo_to_smt_datatype_cons, toEo, __eo_to_smt_type, reserved hs,
      native_ite, __smtx_dt_cons_inhabited, (scope s).2, hr.productive known D scope,
      native_and, DtCons.productive]
  · simp [DtCons.toEo, __eo_to_smt_datatype_cons, toEo, __eo_to_smt_type, reserved hs,
      native_ite, dtConsOfSmt, ofSmt, name_back, hr.roundtrip, Seq.seq]

private theorem fieldValid {t : TypeNode} {rest : DtCons} {full : Std.HashSet String}
    (ht : ValidTy t) (hc : t.componentKind = true) (hr : FieldsOk full rest) :
    FieldsOk full (.cons t rest) := by
  have hw := ht.component hc
  have hn : ∀ s, t.asTy ≠ .TypeRef s := by
    intro s he
    rw [he] at hw
    simp [__smtx_type_wf_component, native_and, __smtx_inhabited_type] at hw
  have hn' : ∀ s, t ≠ .typeRef s := by
    rintro s rfl
    exact hn (native_string_lit s) rfl
  simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at hw
  constructor
  · rw [DtCons.toEo, __eo_to_smt_datatype_cons, ht.translation, simpleFields,
      ht.simple, hr.simple]; rfl
  · intro D scope
    rw [DtCons.toEo, __eo_to_smt_datatype_cons, ht.translation,
      __smtx_dt_cons_wf_rec.eq_2 _ _ _ hn, hw.1, hw.2, hr.wf D scope]; rfl
  · intro known D scope
    rw [DtCons.toEo, __eo_to_smt_datatype_cons, ht.translation,
      __smtx_dt_cons_inhabited.eq_2 _ _ _ hn, hw.1, hr.productive known D scope,
      DtCons.productive]
    split
    · exact (hn' _ rfl).elim
    · rfl
  · simp [DtCons.toEo, __eo_to_smt_datatype_cons, ht.translation, dtConsOfSmt,
      ht.roundtrip, hr.roundtrip, Seq.seq]


private theorem guard_ok (t : TypeNode) (a : SmtType) :
    __smtx_typeof_guard t.asTy a = a := by
  simp [__smtx_typeof_guard, native_ite, native_Teq, asTy_ne]

mutual

theorem valid_sound : ∀ t : TypeNode, t.valid = true → ValidTy t
  | .boolean, _ | .integer, _ | .real, _ | .regExp, _ | .sort _, _ | .string, _ =>
    by
      refine ⟨rfl, ?_, rfl, by simp [asTy, ofSmt]⟩
      simp [asTy, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        __smtx_inhabited_type, native_and]
  | .unitTuple, _ => by
    exact ⟨rfl, Node.tuple_wf (c := .unit) rfl, rfl, by rw [asTy, tuple_back, tupleOfSmt]⟩
  | .bitVector w, h => by
    have hw : 0 ≤ w := of_decide_eq_true h
    refine ⟨?_, ?_, rfl, by simp [asTy, ofSmt, Int.toNat_of_nonneg hw]⟩
    · simp [toEo, asTy, __eo_to_smt_type, native_zleq, native_ite, hw, native_int_to_nat]
    · simp [asTy, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        __smtx_inhabited_type, native_and]
  | .typeRef _, h => by contradiction
  | .array i e, h => by
    simp only [valid, Bool.and_eq_true] at h
    have hi := valid_sound i h.1.1.2
    have he := valid_sound e h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [toEo, __eo_to_smt_type, hi.translation, he.translation, guard_ok, guard_ok]; rfl
    · have hiw := hi.component h.1.1.1
      have hew := he.component h.1.2
      simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at hiw hew
      simp [asTy, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, native_and,
        __smtx_inhabited_type, hiw.1, hiw.2, hew.1, hew.2]
    · simp [asTy, simpleTy, hi.simple, he.simple]
    · simp [asTy, ofSmt, hi.roundtrip, he.roundtrip, Seq.seq]
  | .sequence e, h => by
    simp only [valid, Bool.and_eq_true] at h
    have he := valid_sound e h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [toEo, __eo_to_smt_type, he.translation, guard_ok]; rfl
    · simpa [asTy, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        __smtx_inhabited_type, native_and] using he.component h.1
    · rw [asTy, simpleTy.eq_8 _ e.asTy_ne_char]; exact he.simple
    · rw [asTy, ofSmt.eq_7 _ e.asTy_ne_char, he.roundtrip]; rfl
  | .set e, h => by
    simp only [valid, Bool.and_eq_true] at h
    have he := valid_sound e h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [toEo, __eo_to_smt_type, he.translation, guard_ok]; rfl
    · simpa [asTy, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
        __smtx_inhabited_type, native_and] using he.component h.1
    · rw [asTy, simpleTy]; exact he.simple
    · simp [asTy, ofSmt, he.roundtrip]
  | .function a r, h => by
    simp only [valid, Bool.and_eq_true] at h
    have ha := valid_sound a h.1.2
    have hr := valid_sound r h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [toEo, __eo_to_smt_type, ha.translation, hr.translation, guard_ok, guard_ok]; rfl
    · rw [asTy, __smtx_type_wf, ha.component h.1.1, hr.wf]; rfl
    · simp [asTy, simpleTy, ha.simple, hr.simple]
    · simp [asTy, ofSmt, ha.roundtrip, hr.roundtrip, Seq.seq]
  | .tuple a r, h => by
    simp only [valid, Bool.and_eq_true] at h
    exact tupleValid (valid_sound a h.1.1.2) h.1.1.1 (valid_sound r h.2) h.1.2
  | .datatype s d, h => by
    simp only [valid, DtDecl.checkedNames_eq, Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨hs, known, hd, hk⟩ := h
    exact declValid (decl_sound d d.names known hd) hs hk

private theorem decl_sound : ∀ (d : DtDecl) (full known : Std.HashSet String),
    d.checkNames full = some known → DeclOk full known d
  | .nil, _, _, h => by
    simp only [DtDecl.checkNames, Option.some.injEq] at h
    subst h
    refine ⟨rfl, ?_, rfl, ?_, by simp [DtDecl.toEo, __eo_to_smt_datatype_decl, dtDeclOfSmt]⟩
    · intro s
      simp [DtDecl.toEo, __eo_to_smt_datatype_decl, __smtx_dd_has_dt, __smtx_decl_inhabited]
    · intro D _ _
      rfl
  | .cons s d rest, full, known, h => by
    rw [DtDecl.checkNames, DtDecl.checkCons] at h
    cases e : rest.checkNames full with
    | none => rw [e] at h; contradiction
    | some ks =>
      rw [e] at h
      simp only [Option.bind_eq_bind, Option.bind_some, guard, Bool.and_eq_true,
        Bool.not_eq_true'] at h
      split at h
      · rename_i hf
        change some (ks.insert s) = some known at h
        simp only [Option.some.injEq] at h
        subst known
        obtain ⟨⟨⟨hs, fresh⟩, hd⟩, hp⟩ := hf
        exact consValid hs fresh (dt_sound d full hd) hp
          (decl_sound rest full ks e)
      · contradiction

private theorem dt_sound : ∀ (d : Dt) (full : Std.HashSet String),
    d.checkFields full = true → DtOk full d
  | .null, _, _ => by
    refine ⟨rfl, fun _ _ => rfl, ?_, by simp [Dt.toEo, __eo_to_smt_datatype, dtOfSmt]⟩
    intro known D _
    simp [Dt.toEo, __eo_to_smt_datatype, __smtx_dt_inhabited, Dt.productive]
  | .sum c rest, full, h => by
    simp only [Dt.checkFields, Bool.and_eq_true] at h
    have hc := fields_sound c full h.1
    have hr := dt_sound rest full h.2
    constructor
    · rw [Dt.toEo, __eo_to_smt_datatype, simpleDt, hc.simple, hr.simple]; rfl
    · intro D scope
      rw [Dt.toEo, __eo_to_smt_datatype, __smtx_dt_wf_rec, hc.wf D scope, hr.wf D scope]; rfl
    · intro known D scope
      rw [Dt.toEo, __eo_to_smt_datatype, __smtx_dt_inhabited,
        hc.productive known D scope, hr.productive known D scope]; rfl
    · simp [Dt.toEo, __eo_to_smt_datatype, dtOfSmt, hc.roundtrip, hr.roundtrip, Seq.seq]

private theorem fields_sound : ∀ (c : DtCons) (full : Std.HashSet String),
    c.checkFields full = true → FieldsOk full c
  | .unit, _, _ => by
    refine ⟨rfl, fun _ _ => rfl, ?_, by simp [DtCons.toEo, __eo_to_smt_datatype_cons, dtConsOfSmt]⟩
    intro known D _
    simp [DtCons.toEo, __eo_to_smt_datatype_cons, __smtx_dt_cons_inhabited, DtCons.productive]
  | .cons t rest, full, h => by
    simp only [DtCons.checkFields, Bool.and_eq_true] at h
    have hr := fields_sound rest full h.2
    have ht := h.1
    split at ht <;> rw [Bool.and_eq_true] at ht
    · exact refValid ht.1 ht.2 hr
    · exact fieldValid (valid_sound t ht.2) ht.1 hr

end

theorem valid_decl {s : String} {d : DtDecl} (hv : (datatype s d).valid = true) :
    DtDecl.userName s = true ∧ d.checkNames d.names = some d.names ∧ d.names.contains s = true := by
  simp only [valid, DtDecl.checkedNames_eq, Bool.and_eq_true, Option.any_eq_true] at hv
  obtain ⟨hs, ks, hk, hm⟩ := hv
  have he := (decl_sound _ _ _ hk).names
  subst ks
  exact ⟨hs, hk, hm⟩

end TypeNode
end Telos
