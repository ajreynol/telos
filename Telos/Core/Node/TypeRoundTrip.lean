import Telos.Core.Node.ToEo
import Telos.Core.Node.KindTy

/-!
# Types of typed list terminators

`distinct` and sequence concatenation end in a nil whose element type is
rebuilt from an SMT type. For the types accepted by `simpleTy`, prove that
the CPC type term translates back to the original SMT type. This lets the
node typing rules use that type directly.
-/

open Eo Smtm SmtEval

namespace Telos.Node

theorem simpleTy_ne {T : SmtType} (h : simpleTy T = true) : T ≠ .None := by
  intro e; subst e; simp [simpleTy] at h

private theorem simpleName_rt {s : native_String} (h : simpleName s = true) :
    __eo_to_smt_reserved_datatype_name s = false ∧
    native_string_lit (String.ofList (s.map Char.ofNat)) = s := by
  simp only [simpleName, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  simp only [native_string_lit, String.toList_ofList, List.map_map]
  exact (List.map_congr_left (g := id) h.2).trans (List.map_id _)

private theorem simpleDatatype_ofSmt {s : native_String} {d : SmtDatatypeDecl}
    (hs : simpleName s = true) (hd : simpleBlockName s d = true) :
    TypeNode.ofSmt (.Datatype s d) =
      TypeNode.datatype (String.ofList (s.map Char.ofNat)) <$> TypeNode.dtDeclOfSmt d := by
  have hn : String.ofList (s.map Char.ofNat) ≠ "@Tuple" := by
    intro e
    obtain ⟨hr, he⟩ := simpleName_rt hs
    rw [e] at he
    rw [← he] at hr
    exact Bool.noConfusion (show true = false from hr)
  rw [TypeNode.ofSmt.eq_def]
  split <;> try contradiction
  · rename_i he
    cases he
    simp only [simpleBlockName, beq_iff_eq] at hd
    subst hd
    simp [hn]
  · rename_i he
    cases he
    rfl
  · rename_i _ hn _
    exact False.elim (hn s d rfl)

private def tupleSmt (c : SmtDatatypeCons) : SmtType :=
  .Datatype (native_string_lit "@Tuple") (__eo_to_smt_tuple_decl (.sum c .null))

-- Checking each field once suffices for the well-formedness test on every
-- suffix that CPC constructs while prepending the fields of a tuple.
private theorem tupleFields_wf : ∀ (c : SmtDatatypeCons), simpleTupleFields c = true →
    __smtx_dt_cons_inhabited c .nil = true ∧ ∀ dd, __smtx_dt_cons_wf_rec dd c = true
  | .unit, _ => by simp [__smtx_dt_cons_inhabited, __smtx_dt_cons_wf_rec]
  | .cons t c, h => by
    simp only [simpleTupleFields, Bool.and_eq_true] at h
    obtain ⟨hi, hw⟩ := tupleFields_wf c h.2
    have ht := h.1.2
    have hn : ∀ s, t ≠ .TypeRef s := by
      intro s e
      subst t
      simp [__smtx_type_wf_component, native_and, __smtx_inhabited_type] at ht
    simp only [__smtx_type_wf_component, native_and, Bool.and_eq_true] at ht
    constructor
    · rw [__smtx_dt_cons_inhabited.eq_2 _ _ _ hn, ht.1, hi]; rfl
    · intro dd
      rw [__smtx_dt_cons_wf_rec.eq_2 _ _ _ hn, ht.1, ht.2, hw]; rfl

private theorem tuple_wf {c : SmtDatatypeCons} (h : simpleTupleFields c = true) :
    __smtx_type_wf (tupleSmt c) = true := by
  obtain ⟨hi, hw⟩ := tupleFields_wf c h
  simp [tupleSmt, __eo_to_smt_tuple_decl, __smtx_type_wf, __smtx_type_wf_component,
    __smtx_type_wf_rec, __smtx_inhabited_type, __smtx_decl_inhabited, __smtx_dt_inhabited,
    __smtx_dd_has_dt, __smtx_decl_wf_rec, __smtx_dt_wf_rec, hi, hw, native_and,
    native_or, native_not, native_streq, native_ite]

mutual

theorem simpleTy_rt : ∀ (T : SmtType), simpleTy T = true →
    ∃ U, TypeNode.ofSmt T = some U ∧ __eo_to_smt_type U.toEo = T
  | .Bool, _ => ⟨.boolean, by simp [TypeNode.ofSmt], rfl⟩
  | .Int, _ => ⟨.integer, by simp [TypeNode.ofSmt], rfl⟩
  | .Real, _ => ⟨.real, by simp [TypeNode.ofSmt], rfl⟩
  | .RegLan, _ => ⟨.regExp, by simp [TypeNode.ofSmt], rfl⟩
  | .USort i, _ => ⟨.sort i, by simp [TypeNode.ofSmt], rfl⟩
  | .BitVec w, _ => ⟨.bitVector w, by simp [TypeNode.ofSmt], by
      simp [TypeNode.toEo, __eo_to_smt_type, native_ite, native_zleq, native_int_to_nat]⟩
  | .Seq e, h => by
    by_cases hc : e = .Char
    · subst hc; exact ⟨.string, by simp [TypeNode.ofSmt], rfl⟩
    have he : simpleTy e = true := by cases e <;> simp_all [simpleTy]
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    refine ⟨.sequence U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; split <;> simp_all
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he]
  | .Set e, h => by
    have he : simpleTy e = true := by simpa [simpleTy] using h
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    refine ⟨.set U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; simp_all
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he]
  | .Map i e, h => by
    have hi : simpleTy i = true := by simp_all [simpleTy]
    have he : simpleTy e = true := by simp_all [simpleTy]
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    obtain ⟨V, hV, hI⟩ := simpleTy_rt i hi
    refine ⟨.array V U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; simp_all [Seq.seq]
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, hI, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he, simpleTy_ne hi]
  | .FunType i e, h => by
    have hi : simpleTy i = true := by simp_all [simpleTy]
    have he : simpleTy e = true := by simp_all [simpleTy]
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    obtain ⟨V, hV, hI⟩ := simpleTy_rt i hi
    refine ⟨.function V U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; simp_all [Seq.seq]
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, hI, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he, simpleTy_ne hi]
  | .TypeRef s, h => by
    obtain ⟨hr, he⟩ := simpleName_rt (s := s) (by simpa [simpleTy] using h)
    refine ⟨.typeRef (String.ofList (s.map Char.ofNat)), by simp [TypeNode.ofSmt], ?_⟩
    simp [TypeNode.toEo, __eo_to_smt_type, he, hr, native_ite]
  | .Datatype s d, h => by
    rw [simpleTy] at h
    split at h
    · rename_i hs
      subst s
      exact simpleTuple_rt d h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, he⟩ := simpleName_rt h.1.1
    obtain ⟨D, hD, hd⟩ := simpleDecl_rt d h.2
    refine ⟨.datatype (String.ofList (s.map Char.ofNat)) D, ?_, ?_⟩
    · rw [simpleDatatype_ofSmt h.1.1 h.1.2, hD]; rfl
    · simp [TypeNode.toEo, __eo_to_smt_type, he, hr, hd, native_ite]

private theorem simpleDecl_rt : ∀ (d : SmtDatatypeDecl), simpleDecl d = true →
    ∃ D, TypeNode.dtDeclOfSmt d = some D ∧ __eo_to_smt_datatype_decl D.toEo = d
  | .nil, _ => ⟨.nil, by simp [TypeNode.dtDeclOfSmt], rfl⟩
  | .cons s d ds, h => by
    simp only [simpleDecl, Bool.and_eq_true] at h
    obtain ⟨D, hD, hd⟩ := simpleDt_rt d h.1.2
    obtain ⟨Ds, hDs, hds⟩ := simpleDecl_rt ds h.2
    refine ⟨.cons (String.ofList (s.map Char.ofNat)) D Ds, ?_, ?_⟩
    · simp [TypeNode.dtDeclOfSmt, hD, hDs, Seq.seq]
    · simp [DtDecl.toEo, __eo_to_smt_datatype_decl, (simpleName_rt h.1.1).2, hd, hds]

private theorem simpleDt_rt : ∀ (d : SmtDatatype), simpleDt d = true →
    ∃ D, TypeNode.dtOfSmt d = some D ∧ __eo_to_smt_datatype D.toEo = d
  | .null, _ => ⟨.null, by simp [TypeNode.dtOfSmt], rfl⟩
  | .sum c d, h => by
    simp only [simpleDt, Bool.and_eq_true] at h
    obtain ⟨C, hC, hc⟩ := simpleFields_rt c h.1
    obtain ⟨D, hD, hd⟩ := simpleDt_rt d h.2
    refine ⟨.sum C D, ?_, ?_⟩
    · simp [TypeNode.dtOfSmt, hC, hD, Seq.seq]
    · simp [Dt.toEo, __eo_to_smt_datatype, hc, hd]

private theorem simpleFields_rt : ∀ (c : SmtDatatypeCons), simpleFields c = true →
    ∃ C, TypeNode.dtConsOfSmt c = some C ∧ __eo_to_smt_datatype_cons C.toEo = c
  | .unit, _ => ⟨.unit, by simp [TypeNode.dtConsOfSmt], rfl⟩
  | .cons t c, h => by
    simp only [simpleFields, Bool.and_eq_true] at h
    obtain ⟨T, hT, ht⟩ := simpleTy_rt t h.1
    obtain ⟨C, hC, hc⟩ := simpleFields_rt c h.2
    refine ⟨.cons T C, ?_, ?_⟩
    · simp [TypeNode.dtConsOfSmt, hT, hC, Seq.seq]
    · simp [DtCons.toEo, __eo_to_smt_datatype_cons, ht, hc]

private theorem simpleTuple_rt : ∀ (d : SmtDatatypeDecl), simpleTuple d = true →
    ∃ T, TypeNode.ofSmt (.Datatype (native_string_lit "@Tuple") d) = some T ∧
      __eo_to_smt_type T.toEo = .Datatype (native_string_lit "@Tuple") d
  | .cons s (.sum c .null) .nil, h => by
    simp only [simpleTuple, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hc⟩ := h
    obtain ⟨T, hT, ht⟩ := simpleTupleFields_rt c hc
    refine ⟨T, ?_, ht⟩
    rw [TypeNode.ofSmt]
    exact hT

private theorem simpleTupleFields_rt : ∀ (c : SmtDatatypeCons), simpleTupleFields c = true →
    ∃ T, TypeNode.tupleOfSmt c = some T ∧ __eo_to_smt_type T.toEo = tupleSmt c
  | .unit, _ => ⟨.unitTuple, by simp [TypeNode.tupleOfSmt], rfl⟩
  | .cons t c, h => by
    have hw := tuple_wf h
    simp only [simpleTupleFields, Bool.and_eq_true] at h
    obtain ⟨T, hT, ht⟩ := simpleTy_rt t h.1.1
    obtain ⟨C, hC, hc⟩ := simpleTupleFields_rt c h.2
    refine ⟨.tuple T C, ?_, ?_⟩
    · simp [TypeNode.tupleOfSmt, hT, hC, Seq.seq]
    · have he : __eo_to_smt_type_tuple t (tupleSmt c) = tupleSmt (.cons t c) := by
        simp [tupleSmt, __eo_to_smt_tuple_decl, __eo_to_smt_type_tuple, native_streq,
          native_and, h.1.2, native_ite]
      simp [TypeNode.toEo, __eo_to_smt_type, ht, hc, he, hw, native_ite]

end

theorem eoOfSmt_simple {T : SmtType} (h : simpleTy T = true) :
    __eo_to_smt_type (TypeNode.eoOfSmt T) = T := by
  obtain ⟨U, hU, hT⟩ := simpleTy_rt T h
  simp [TypeNode.eoOfSmt, hU, hT]

end Telos.Node
