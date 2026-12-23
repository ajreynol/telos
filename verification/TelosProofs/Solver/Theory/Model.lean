import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Preprocess.Pipeline
import Telos.Solver.Theory.Model
import TelosProofs.Core.Step.Learn
import TelosProofs.Solver.Theory.Strings.Regex
import TelosProofs.Solver.Theory.Bv.BitBlast
import TelosProofs.Solver.Theory.ModelSeq

/-!
# Models are sound

A model (`Telos/Solver/Theory/Model.lean`) is a substitution: values for the
constants, and tables for the functions. Its Logos model (`toSmtModel`)
interprets constants and functions by their values and tables, including
the model's map of out-of-bounds sequence reads. The remaining symbols take
the default of their type. Each element of an uninterpreted sort is the
identifier of its number.

1. The Logos model is well formed (`toSmtModel_wf`), if the model's constants
   and tables are well typed (`constsOk`, `tablesOk`, which `satisfies`
   checks).
2. The evaluation is Logos's (`ev_sound`): if `Model.ev` gives a value, the
   Logos model evaluates the node's translation to that value.

So a model that satisfies the input assertions shows that they are
satisfiable (`satisfies_sound`).
-/

open Eo Smtm SmtEval

namespace Telos.Solver

set_option linter.unusedSectionVars false
set_option linter.internalConstructors false

variable [LogosFacts]

/-- A canonical map updated at `i` to `e` (`__smtx_map_update_aux` with the
map's default). -/
noncomputable abbrev upd (m : SmtMap) (i e : SmtValue) : SmtMap :=
  __smtx_map_update_aux (__smtx_map_get_default m) m i e

/-- The Logos value of an array that is not well typed: a map of default
`NotValue` over no type, which no well-typed array, and no other value, has. -/
def badArr : SmtValue := .Map (SmtMap.default .None .NotValue)

/-- The interpretation of a checked constructor declaration. -/
private def ModelDatatype.smtName (D : ModelDatatype) : native_String :=
  match D.val with
  | .datatype s _ => native_string_lit s
  | _ => native_string_lit "@Tuple"

private noncomputable def ModelDatatype.smtDecl (D : ModelDatatype) : SmtDatatypeDecl :=
  match D.val with
  | .datatype _ d => __eo_to_smt_datatype_decl d.toEo
  | _ => __eo_to_smt_tuple_decl (.sum D.val.tupleFields .null)

omit [LogosFacts] in
private theorem ModelDatatype.asTy (D : ModelDatatype) :
    D.val.asTy = .Datatype D.smtName D.smtDecl := by
  rcases D with ⟨t, _, h⟩
  cases t <;> first | rfl | contradiction

omit [LogosFacts] in
private theorem modelDatatype_inj {a b : ModelDatatype} :
    a.smtName = b.smtName ∧ a.smtDecl = b.smtDecl ↔ a = b := by
  constructor
  · rintro ⟨hn, hd⟩
    have he : a.val.asTy = b.val.asTy := by rw [a.asTy, b.asTy, hn, hd]
    have ha := a.val.valid_sound a.property.1
    have hb := b.val.valid_sound b.property.1
    exact Subtype.ext (Option.some.inj (ha.roundtrip.symm.trans ((congrArg TypeNode.ofSmt he).trans hb.roundtrip)))
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Interpret a declared sort only at the specification boundary. -/
noncomputable def tyS (T : TypeNode) : SmtType := __eo_to_smt_type T.toEo

omit [LogosFacts] in
theorem tyS_eq (T : TypeNode) : tyS T = __eo_to_smt_type T.toEo := rfl

/-- A comparison at the key of the Logos model. -/
def Model.sameSort (t : TypeNode) (u : SmtType) : Bool :=
  simpleTy u && TypeNode.ofSmt u == some t

def badArrTy : SmtType := .Map .None .None

/-- The semantic type of a value, including partial constructors and the
distinguished results for malformed collections. -/
noncomputable def MVal.ty : MVal → SmtType
  | .bool _ => .Bool
  | .uval s _ => .USort s
  | .fn _ d r => .FunType (tyS d.val) (tyS r.val)
  | .dtc D i =>
    __smtx_typeof_dt_cons_value_rec (.Datatype D.smtName D.smtDecl)
      (__smtx_dt_resolve (__smtx_dd_lookup D.smtName D.smtDecl) D.smtDecl) i
  | .app f a => __smtx_typeof_apply_value f.ty a.ty
  | .int _ => .Int
  | .rat _ => .Real
  | .bv w .. => .BitVec w
  | .str _ => .Seq .Char
  | .re _ => .RegLan
  | .qempty E => .Seq E.val.asTy
  | .qcons e s =>
    let U := if s.isSeqV then s.ty else .Seq .None
    if SmtType.Seq e.ty == U then U else .None
  | .sempty E => .Set E.val.asTy
  | v@(.sins ..) => (v.sort?.map TypeNode.asTy).getD .None
  | v@(.aconst ..) | v@(.astore ..) => (v.sort?.map TypeNode.asTy).getD badArrTy

omit [LogosFacts] in
private theorem constructor_type (T : SmtType) (d : SmtDatatype) (i : Nat) :
    __smtx_typeof_dt_cons_value_rec T d i = __smtx_typeof_dt_cons_rec T d i := by
  fun_induction __smtx_typeof_dt_cons_value_rec T d i <;> simp_all [__smtx_typeof_dt_cons_rec]

omit [LogosFacts] in
private theorem dtc_ty {D : ModelDatatype} {i : Nat} {args : List TypeNode}
    (h : D.val.constructorFields? i = some args) :
    (MVal.dtc D i).ty = args.foldr (fun t r => .DtcAppType t.asTy r) D.val.asTy := by
  rw [MVal.ty, constructor_type, D.asTy]
  rcases D with ⟨T, ht, hk⟩
  simp only [TypeNode.constructorFields?] at h
  split at h
  · rename_i hu
    split at h
    · rename_i hi
      obtain rfl := beq_iff_eq.mp hi
      have hw := Node.tuple_constructor_type ht h
      cases T <;> first | contradiction | exact hw
    · cases h
  · cases T <;> first | contradiction | exact Node.dt_constructor_type ht h

omit [LogosFacts] in
/-- Each pending argument accounts for one constructor arrow in the
semantic type. A complete value has none. -/
private theorem sortWith_sound {v : MVal} {args : List TypeNode} {T : TypeNode}
    (h : v.sortWith args = some T) :
    T.valid = true ∧ v.ty = args.foldr (fun t r => .DtcAppType t.asTy r) T.asTy := by
  refine ⟨MVal.sortWith_valid h, ?_⟩
  induction v generalizing args T with
  | dtc D i =>
    rw [MVal.sortWith] at h
    split at h
    · rename_i he
      cases h
      exact dtc_ty (beq_iff_eq.mp he)
    · cases h
  | app f a ihf iha =>
    rw [MVal.sortWith, Option.bind_eq_some_iff] at h
    obtain ⟨U, hu, hf⟩ := h
    have ht := ihf hf
    have he := iha hu
    simp only [List.foldr_cons, List.foldr_nil] at ht he
    simp [MVal.ty, ht, he, __smtx_typeof_apply_value, __smtx_typeof_guard, native_ite,
      native_Teq, U.asTy_ne]
  | fn fid d r =>
    cases args with
    | cons => contradiction
    | nil =>
      rw [MVal.sortWith] at h
      split at h
      · cases h
        rw [MVal.ty, tyS_eq, tyS_eq, (d.val.valid_sound d.property).translation,
          (r.val.valid_sound r.property).translation]
        rfl
      · cases h
  | qcons e s ihe ihs =>
    cases args with
    | cons => contradiction
    | nil =>
      rw [MVal.sortWith] at h
      split at h
      · rename_i t hs
        split at h
        · rename_i hg
          cases h
          obtain ⟨hseq, he⟩ := Bool.and_eq_true_iff.mp hg
          have ht := ihs hs
          have he' := ihe (beq_iff_eq.mp he)
          simp only [List.foldr_nil, TypeNode.asTy] at ht he' ⊢
          simp [MVal.ty, hseq, ht, he']
        · cases h
      · cases h
  | sins e s _ _ | aconst e s _ | astore e s _ _ _ _ =>
    cases args with
    | cons => contradiction
    | nil =>
      change MVal.sort? _ = some T at h
      simp [MVal.ty, h]
  | sempty E | qempty E =>
    cases args <;> simp only [MVal.sortWith, Option.some.injEq, reduceCtorEq] at h
    subst T
    rfl
  | bv w n hn =>
    cases args <;> simp only [MVal.sortWith, Option.some.injEq, reduceCtorEq] at h
    subst T
    simp [MVal.ty, TypeNode.asTy]
  | _ =>
    cases args <;> simp only [MVal.sortWith, Option.some.injEq, reduceCtorEq] at h
    subst T
    rfl

omit [LogosFacts] in
theorem sort_sound {v : MVal} {T : TypeNode} (h : v.sort? = some T) :
    T.valid = true ∧ v.ty = T.asTy := sortWith_sound (args := []) h

/-- The Logos value of a value. A set is the empty map updated to `true` at
each of its elements, in order; an ill-typed one is `NotValue`. An array is the
map of its default updated at each of its indices, in order; an ill-typed one
is `badArr`. -/
noncomputable def toVal : MVal → SmtValue
  | .bool b => .Boolean b
  | .uval s i => .UValue s (i : ℝ)
  | .fn fid d r => .Fun ((fid : ℝ) + 1) (tyS d.val) (tyS r.val)
  | .dtc D i => .DtCons D.smtName D.smtDecl i
  | .app f a => .Apply (toVal f) (toVal a)
  | .int i => .Numeral i
  | .rat q => .Real (q : ℝ)
  | .bv w v _ => .Binary w v
  | .sempty T => .Set (SmtMap.default T.val.asTy (.Boolean false))
  | .sins e s =>
    if (MVal.sins e s).ty = .None then .NotValue else
      match toVal s with
      | .Set m => .Set (upd m (toVal e) (.Boolean true))
      | _ => .NotValue
  | .str w => .Seq (native_pack_string (w.map MVal.clampChar))
  | .re r => .RegLan r.toS
  | .qempty T => .Seq (.empty T.val.asTy)
  | .qcons e s =>
    if s.isSeqV then
      match toVal s with
      | .Seq q => .Seq (.cons (toVal e) q)
      | _ => .Seq (.cons (toVal e) (.empty .None))
    else .Seq (.cons (toVal e) (.empty .None))
  | .aconst I d =>
    if (MVal.aconst I d).ty != badArrTy then .Map (SmtMap.default (tyS I) (toVal d)) else badArr
  | .astore a i e =>
    if (MVal.astore a i e).ty != badArrTy then
      match toVal a with
      | .Map m => .Map (upd m (toVal i) (toVal e))
      | _ => badArr
    else badArr

/-! ### Sequences -/

omit [LogosFacts] in
/-- A sequence's Logos value is one. -/
theorem toVal_seq (v : MVal) (h : v.isSeqV = true) : ∃ q, toVal v = .Seq q := by
  cases v <;> simp [MVal.isSeqV] at h
  · exact ⟨_, rfl⟩
  · rename_i e s
    simp only [toVal]
    split
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- The Logos sequence that follows an element. -/
noncomputable def tailSeq (s : MVal) : SmtSeq :=
  if s.isSeqV then (match toVal s with | .Seq q => q | _ => .empty .None) else .empty .None

omit [LogosFacts] in
theorem toVal_qcons (e s : MVal) : toVal (.qcons e s) = .Seq (.cons (toVal e) (tailSeq s)) := by
  simp only [toVal, tailSeq]
  split
  · split <;> rfl
  · rfl

omit [LogosFacts] in
theorem toVal_tail {s : MVal} (h : s.isSeqV = true) : toVal s = .Seq (tailSeq s) := by
  obtain ⟨q, hq⟩ := toVal_seq s h
  simp [tailSeq, h, hq]

omit [LogosFacts] in
/-- The Logos value of the sequence of some elements. -/
theorem toVal_mkSeq (T : ModelElement) : ∀ l : List MVal, toVal (.mkSeq T l) = .Seq (native_pack_seq T.val.asTy (l.map toVal)) ∧
    (MVal.mkSeq T l).isSeqV = true
  | [] => ⟨rfl, rfl⟩
  | e :: l => by
    obtain ⟨h1, h2⟩ := toVal_mkSeq T l
    refine ⟨?_, rfl⟩
    show toVal (.qcons e (.mkSeq T l)) = _
    rw [toVal_qcons]
    have := toVal_tail h2
    rw [h1, SmtValue.Seq.injEq] at this
    rw [← this]
    rfl

omit [LogosFacts] in
theorem seqElems_eq : ∀ {v : MVal} {T : ModelElement} {l : List MVal}, v.seqElems = some (T, l) → v = .mkSeq T l
  | .qempty U, T, l, h => by simp [MVal.seqElems] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .qcons e s, T, l, h => by
    simp only [MVal.seqElems, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨U, m, hs, rfl, rfl⟩ := h
    rw [seqElems_eq hs]; rfl
  | .bool _, _, _, h | .uval .., _, _, h | .fn .., _, _, h | .dtc .., _, _, h | .app .., _, _, h | .int _, _, _, h
  | .rat _, _, _, h | .bv .., _, _, h | .sempty _, _, _, h | .sins .., _, _, h | .str _, _, _, h | .re _, _, _, h => by
    simp [MVal.seqElems] at h

omit [LogosFacts] in
theorem toVal_seqElems {v : MVal} {T : ModelElement} {l : List MVal} (h : v.seqElems = some (T, l)) :
    toVal v = .Seq (native_pack_seq T.val.asTy (l.map toVal)) := by
  rw [seqElems_eq h]; exact (toVal_mkSeq T l).1

omit [LogosFacts] in
/-- The malformed-tail sentinel cannot coincide with a checked sequence. -/
theorem tailSeq_ne_none {s : MVal} (h : s.isSeqV = true) : tailSeq s ≠ .empty .None := by
  cases s <;> simp [MVal.isSeqV] at h
  · simp [tailSeq, MVal.isSeqV, toVal, TypeNode.asTy_ne]
  · rename_i e t
    have := toVal_tail (s := .qcons e t) rfl
    rw [toVal_qcons, SmtValue.Seq.injEq] at this
    rw [← this]
    simp

omit [LogosFacts] in
/-- No value is a character. -/
theorem toVal_not_char (v : MVal) (c : native_Char) : toVal v ≠ .Char c := by
  cases v <;> (try simp only [toVal, ne_eq, reduceCtorEq, not_false_eq_true]) <;> repeat' split
  all_goals simp [badArr]

/-! ### Strings -/

omit [LogosFacts] in
theorem clampChar_valid (c : Nat) : native_char_valid (MVal.clampChar c) = true := by
  unfold MVal.clampChar native_char_valid native_z_max_code_point
  split <;> simp_all; omega

omit [LogosFacts] in
theorem clamp_all (w : List Nat) : ∀ c ∈ w.map MVal.clampChar, native_char_valid c = true := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
  exact clampChar_valid d

omit [LogosFacts] in
theorem pack_chars_typeof : ∀ (w : List Nat), (∀ c ∈ w, native_char_valid c = true) →
    __smtx_typeof_seq_value (native_pack_seq SmtType.Char (w.map SmtValue.Char)) = .Seq .Char
  | [], _ => rfl
  | c :: w, h => by
    have ih := pack_chars_typeof w (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hc := h c (List.mem_cons_self ..)
    simp only [List.map_cons, native_pack_seq, __smtx_typeof_seq_value, ih, __smtx_typeof_value, hc,
      native_ite, native_Teq, ↓reduceIte]
    rfl

omit [LogosFacts] in
theorem pack_chars_canonical (uc : SmtUSortDom) : ∀ (w : List Nat), (∀ c ∈ w, native_char_valid c = true) →
    __smtx_seq_canonical uc (native_pack_seq SmtType.Char (w.map SmtValue.Char)) = true
  | [], _ => rfl
  | c :: w, h => by
    have ih := pack_chars_canonical uc w (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hc := h c (List.mem_cons_self ..)
    simp only [List.map_cons, native_pack_seq, __smtx_seq_canonical, __smtx_value_canonical, hc, ih, native_and,
      Bool.and_self]

omit [LogosFacts] in
theorem unpack_pack (T : SmtType) : ∀ l, native_unpack_seq (native_pack_seq T l) = l
  | [] => rfl
  | v :: l => by simp only [native_pack_seq, native_unpack_seq, unpack_pack T l]

omit [LogosFacts] in
theorem elem_pack (T : SmtType) : ∀ l, __smtx_elem_typeof_seq_value (native_pack_seq T l) = T
  | [] => rfl
  | v :: l => by simp only [native_pack_seq, __smtx_elem_typeof_seq_value, elem_pack T l]

omit [LogosFacts] in
theorem pack_inj (T : SmtType) (l1 l2 : List SmtValue) : native_pack_seq T l1 = native_pack_seq T l2 ↔ l1 = l2 := by
  constructor
  · intro h
    have := congrArg native_unpack_seq h
    simpa only [unpack_pack] using this

  · rintro rfl; rfl

omit [LogosFacts] in
theorem concatV_sound {a b r : MVal} (h : Model.concatV a b = some r) :
    __smtx_model_eval_str_concat (toVal a) (toVal b) = toVal r := by
  unfold Model.concatV at h
  split at h
  · cases h
    simp only [toVal, __smtx_model_eval_str_concat, native_pack_string, unpack_pack, elem_pack, native_seq_concat,
      List.map_append]
  · split at h
    · rename_i T l U m ha hb
      cases h
      simp only [toVal_seqElems ha, toVal_seqElems hb, (toVal_mkSeq _ _).1, __smtx_model_eval_str_concat, unpack_pack,
        elem_pack, native_seq_concat, List.map_append]
    · cases h

omit [LogosFacts] in
theorem unpack_pack_string (l : List Nat) : native_unpack_string (native_pack_string l) = l := by
  simp only [native_unpack_string, native_pack_string, unpack_pack, List.map_map]
  induction l with
  | nil => rfl
  | cons c l ih => simp_all [impl_native_ssm_char_of_value]

omit [LogosFacts] in
theorem clampChar_lt (c : Nat) : MVal.clampChar c < 196608 := by
  unfold MVal.clampChar; split <;> omega

omit [LogosFacts] in
theorem clampChar_of_lt {c : Nat} (h : c < 196608) : MVal.clampChar c = c := by
  unfold MVal.clampChar; simp [h]

omit [LogosFacts] in
theorem strCode_eq (w : List Nat) :
    native_str_to_code (w.map MVal.clampChar) = Model.strCode w := by
  match w with
  | [] => rfl
  | [c] => simp [native_str_to_code, Model.strCode, clampChar_valid]
  | _ :: _ :: _ => rfl

omit [LogosFacts] in
theorem strCode_sound (w : List Nat) :
    __smtx_model_eval_str_to_code (toVal (.str w)) = .Numeral (Model.strCode w) := by
  simp only [toVal, __smtx_model_eval_str_to_code, unpack_pack_string, strCode_eq]

omit [LogosFacts] in
theorem lower_sound (w : List Nat) :
    __smtx_model_eval_str_to_lower (toVal (.str w)) =
      toVal (.str ((w.map MVal.clampChar).map Model.charToLower)) := by
  simp only [toVal, __smtx_model_eval_str_to_lower, unpack_pack_string, native_str_to_lower, List.map_map]
  congr 2
  apply List.map_congr_left
  intro c _
  have hl : Model.charToLower (MVal.clampChar c) < 196608 := by
    have := clampChar_lt c
    unfold Model.charToLower
    split <;> (simp_all; try omega)
  simp only [Function.comp, clampChar_of_lt hl]
  simp [impl_native_char_to_lower, Model.charToLower]

omit [LogosFacts] in
theorem upper_sound (w : List Nat) :
    __smtx_model_eval_str_to_upper (toVal (.str w)) =
      toVal (.str ((w.map MVal.clampChar).map Model.charToUpper)) := by
  simp only [toVal, __smtx_model_eval_str_to_upper, unpack_pack_string, native_str_to_upper, List.map_map]
  congr 2
  apply List.map_congr_left
  intro c _
  have hl : Model.charToUpper (MVal.clampChar c) < 196608 := by
    have := clampChar_lt c
    unfold Model.charToUpper
    split <;> (simp_all; try omega)
  simp only [Function.comp, clampChar_of_lt hl]
  simp [impl_native_char_to_upper, Model.charToUpper]

omit [LogosFacts] in
theorem rev_sound (w : List Nat) :
    __smtx_model_eval_str_rev (toVal (.str w)) = toVal (.str w.reverse) := by
  simp only [toVal, __smtx_model_eval_str_rev, native_pack_string, unpack_pack, elem_pack, native_seq_rev,
    List.map_reverse]

omit [LogosFacts] in
theorem extract_sound (w : List Nat) (i n : Int) :
    __smtx_model_eval_str_substr (toVal (.str w)) (.Numeral i) (.Numeral n) =
      toVal (.str (Model.strExtract w i n)) := by
  simp only [toVal, __smtx_model_eval_str_substr, native_pack_string, unpack_pack, elem_pack,
    native_seq_extract, Model.strExtract, List.length_map]
  split <;> simp [List.map_take, List.map_drop]

/-- The universe of the sorts of `toSmtModel`. -/
abbrev univ : SmtUSortDom := fun _ => (Set.univ : Set ModelId)

/-- **The map of a well-typed set**: canonical, of `Bool` values on `T`, with
default `false`, whose lookup at `w` is whether `w` is (the Logos value of) one
of the set's elements. -/
structure SetMap (v : MVal) (T : SmtType) (m : SmtMap) : Prop where
  val : toVal v = .Set m
  canon : __smtx_map_canonical univ m = true
  typed : __smtx_typeof_map_value m = .Map T .Bool
  dflt : __smtx_map_get_default m = .Boolean false
  leaf : mapLeaf m = .default T (.Boolean false)
  lookup : ∀ w, __smtx_map_lookup m w = .Boolean (decide (∃ e ∈ v.elems, toVal e = w))

theorem set_canonical_of {m : SmtMap} (hc : __smtx_map_canonical univ m = true)
    (hd : __smtx_map_get_default m = .Boolean false) :
    __smtx_value_canonical univ (.Set m) = true := by
  simp [__smtx_value_canonical, hc, hd, native_and, native_veq]

/-- The element of an array at a Logos value (`__smtx_map_lookup` of its
map). -/
noncomputable def alookupV : MVal → SmtValue → SmtValue
  | .astore a i e, w => if toVal i = w then toVal e else alookupV a w
  | .aconst _ d, _ => toVal d
  | v, _ => toVal v

/-- **The map of a well-typed array**: canonical, of type `Map I U`, whose leaf
has the array's default, and whose lookup at `w` is the array's element at `w`
(`alookupV`). -/
structure ArrMap (v : MVal) (I U : SmtType) (m : SmtMap) : Prop where
  val : toVal v = .Map m
  canon : __smtx_map_canonical univ m = true
  typed : __smtx_typeof_map_value m = .Map I U
  leaf : mapLeaf m = .default I (toVal v.adflt)
  lookup : ∀ w, __smtx_map_lookup m w = alookupV v w

omit [LogosFacts] in
/-- The sorts of `toSmtModel` are infinite. -/
theorem usort_not_finite (s : Nat) : native_usort_finite univ s = false := by
  unfold native_usort_finite
  simp only [decide_eq_false_iff_not]
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  exact Set.infinite_univ (α := ℝ)

omit [LogosFacts] in
private theorem idx_ty {I : TypeNode} (h : arrIdxOk I = true) : tyS I = I.asTy := by
  have hv : I.valid = true := by cases I <;> first | rfl | exact h | contradiction
  rw [tyS_eq, (I.valid_sound hv).translation]

omit [LogosFacts] in
/-- The finiteness test on supported array index types. -/
theorem idx_finite {I : TypeNode} (h : arrIdxOk I = true) :
    __smtx_is_finite_type univ (tyS I) = finiteArrIdx I := by
  rw [idx_ty h]
  cases I <;> simp_all [arrIdxOk, finiteArrIdx, TypeNode.asTy, __smtx_is_finite_type,
    __smtx_type_bounded, native_ite, native_not, native_or, usort_not_finite]

omit [LogosFacts] in
private theorem asTy_ne_bad (T : TypeNode) : T.asTy ≠ badArrTy := by
  cases T <;> simp [TypeNode.asTy, badArrTy, Node.tupleSmt, TypeNode.asTy_ne]

omit [LogosFacts] in
private theorem arr_invalid {a : MVal} (ha : a.isArr = true) :
    a.sort? = none ↔ a.ty = badArrTy := by
  cases a <;> simp [MVal.isArr] at ha
  all_goals
    rw [MVal.ty]
    cases h : MVal.sort? _ <;> simp [asTy_ne_bad]

omit [LogosFacts] in
/-- The condition of a well-typed constant array. -/
theorem aconst_ty {I : TypeNode} {d : MVal} (h : (MVal.aconst I d).ty ≠ badArrTy) :
    (MVal.aconst I d).ty = .Map (tyS I) d.ty ∧ arrIdxOk I = true ∧ d.ty ≠ .None ∧ d.ty ≠ badArrTy ∧
      (finiteArrIdx I = false ∨ d.isTypeDefault = true) := by
  have hs := mt (arr_invalid (a := .aconst I d) rfl).mp h
  obtain ⟨T, ht⟩ := Option.ne_none_iff_exists'.mp hs
  have he := (sort_sound ht).2
  rw [MVal.sort?, MVal.sortWith] at ht
  split at ht
  · rename_i E hd
    split at ht
    · rename_i hg
      cases ht
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg
      rw [he, (sort_sound hd).2, idx_ty hg.1.1]
      exact ⟨rfl, hg.1.1, E.asTy_ne, asTy_ne_bad E, hg.2⟩
    · cases ht
  · cases ht

omit [LogosFacts] in
/-- The conditions of a well-typed store. -/
theorem astore_ty {a i e : MVal} (h : (MVal.astore a i e).ty ≠ badArrTy) :
    ∃ I U, (MVal.astore a i e).ty = .Map I U ∧ a.ty = .Map I U ∧ a.isArr = true ∧ I ≠ .None ∧
      i.isAtom = true ∧ i.ty = I ∧ e.ty = U := by
  have hs := mt (arr_invalid (a := .astore a i e) rfl).mp h
  obtain ⟨T, ht⟩ := Option.ne_none_iff_exists'.mp hs
  have he := (sort_sound ht).2
  rw [MVal.sort?, MVal.sortWith] at ht
  split at ht
  · rename_i I U ha
    split at ht
    · rename_i hg
      cases ht
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨I.asTy, U.asTy, he, (sort_sound ha).2, hg.1.1.1, I.asTy_ne, hg.1.1.2,
        (sort_sound hg.1.2).2, (sort_sound hg.2).2⟩
    · cases ht
  · cases ht

omit [LogosFacts] in
private theorem sins_sort {e s : MVal} {T : TypeNode} (h : (MVal.sins e s).sort? = some T) :
    ∃ E, T = .set E ∧ s.isSet = true ∧ s.sort? = some (.set E) ∧ e.sort? = some E := by
  rw [MVal.sort?, MVal.sortWith] at h
  split at h
  · rename_i E ht
    split at h
    · rename_i hg
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨E, rfl, hg.1, ht, hg.2⟩
    · cases h
  · cases h

omit [LogosFacts] in
private theorem set_invalid {s : MVal} (hs : s.isSet = true) :
    s.sort? = none ↔ s.ty = .None := by
  cases s <;> simp [MVal.isSet] at hs
  · simp [MVal.sort?, MVal.sortWith, MVal.ty]
  · rename_i e s
    rw [MVal.ty]
    cases (MVal.sins e s).sort? <;> simp [TypeNode.asTy_ne]

omit [LogosFacts] in
/-- A value that is the default of its type translates to Logos's default of
it (`__smtx_type_default`), which is a value. -/
theorem isTypeDefault_toVal : ∀ {d : MVal}, d.isTypeDefault = true → d.ty ≠ .None → d.ty ≠ badArrTy →
    toVal d = __smtx_type_default d.ty ∧ toVal d ≠ .NotValue
  | .bool b, h, _, _ => by
    cases b <;> simp_all [MVal.isTypeDefault, toVal, MVal.ty, __smtx_type_default]
  | .int i, h, _, _ => by
    simp only [MVal.isTypeDefault, beq_iff_eq] at h
    subst h; simp [toVal, MVal.ty, __smtx_type_default]
  | .rat q, h, _, _ => by
    simp only [MVal.isTypeDefault, beq_iff_eq] at h
    subst h; simp [toVal, MVal.ty, __smtx_type_default, native_mk_real]
  | .uval s i, h, _, _ => by
    simp only [MVal.isTypeDefault, beq_iff_eq] at h
    subst h; simp [toVal, MVal.ty, __smtx_type_default, native_id_zero]
  | .bv w v _, h, _, _ => by
    simp only [MVal.isTypeDefault, beq_iff_eq] at h
    subst v; simp [toVal, MVal.ty, __smtx_type_default, native_nat_to_int]
  | .aconst I d, h, _, hw => by
    obtain ⟨hty, -, hd1, hd2, -⟩ := aconst_ty hw
    have hdd : d.isTypeDefault = true := by simpa [MVal.isTypeDefault] using h
    obtain ⟨ih1, ih2⟩ := isTypeDefault_toVal hdd hd1 hd2
    have hv : toVal (.aconst I d) = .Map (SmtMap.default (tyS I) (toVal d)) := by
      simp only [toVal, show ((MVal.aconst I d).ty != badArrTy) = true by simpa using hw, ↓reduceIte]
    rw [hv, hty]
    refine ⟨?_, by simp⟩
    simp only [__smtx_type_default, ← ih1, native_ite, native_veq]
    simp [ih2]
  | .str w, h, _, _ => by
    cases w with
    | nil =>
      simp [toVal, MVal.ty, __smtx_type_default, native_pack_string]
      rfl
    | cons => contradiction
  | .sempty _, _, _, _ | .qempty _, _, _, _ => by
    simp [toVal, MVal.ty, __smtx_type_default]
  | .dtc .., h, _, _ | .app .., h, _, _ | .fn .., h, _, _ | .sins .., h, _, _
  | .qcons .., h, _, _ | .re _, h, _, _ | .astore .., h, _, _ => by
    simp [MVal.isTypeDefault] at h

omit [LogosFacts] in
theorem toVal_badArr_aconst {I : TypeNode} {d : MVal} (hw : (MVal.aconst I d).ty = badArrTy) :
    toVal (.aconst I d) = badArr := by
  simp only [toVal, show ((_ : MVal).ty != badArrTy) = false by simpa using hw, ↓reduceIte, Bool.false_eq_true]

omit [LogosFacts] in
theorem toVal_badArr_astore {a i e : MVal} (hw : (MVal.astore a i e).ty = badArrTy) :
    toVal (.astore a i e) = badArr := by
  simp only [toVal, show ((_ : MVal).ty != badArrTy) = false by simpa using hw, ↓reduceIte, Bool.false_eq_true]

omit [LogosFacts] in
theorem badArr_props :
    __smtx_typeof_value badArr = badArrTy ∧ __smtx_value_canonical univ badArr = true := by
  refine ⟨rfl, ?_⟩
  simp [badArr, __smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical,
    __smtx_is_finite_type, __smtx_type_bounded, native_ite, native_and]

/-- **The values' types and canonicity, and the maps of sets and arrays.** -/
theorem toVal_props4 : ∀ v : MVal,
    __smtx_typeof_value (toVal v) = v.ty ∧ __smtx_value_canonical univ (toVal v) = true ∧
      (∀ T, v.isSet = true → v.ty = .Set T → ∃ m, SetMap v T m) ∧
      (∀ I U, v.isArr = true → v.ty = .Map I U → I ≠ .None → ∃ m, ArrMap v I U m)
  | .dtc D i => by
    exact ⟨rfl, rfl, fun _ h => by contradiction, fun _ _ h => by contradiction⟩
  | .bool _ | .int _ | .rat _ => by
    refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩ <;> simp [toVal, MVal.ty, __smtx_typeof_value, __smtx_value_canonical] <;> rfl
  | .bv w v hv => by
    have h : (v : Int) % (2 : Int) ^ w = (v : Int) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)
    refine ⟨?_, ?_, fun _ hs => by simp [MVal.isSet] at hs, fun _ _ ha _ _ => by simp [MVal.isArr] at ha⟩ <;>
      simp [toVal, MVal.ty, __smtx_typeof_value, __smtx_value_canonical, native_ite,
        native_zleq, native_zeq, native_and, native_mod_total, native_int_pow2, native_zexp_total,
        native_int_to_nat, show ¬ (w : Int) < 0 by omega, h]
  | .str w => by
    refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
    · simp only [toVal, MVal.ty, __smtx_typeof_value, native_pack_string]
      exact pack_chars_typeof _ (clamp_all w)
    · simp only [toVal, __smtx_value_canonical, native_pack_string]
      exact pack_chars_canonical _ _ (clamp_all w)
  | .qempty T => by
    refine ⟨rfl, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
    simp [toVal, __smtx_value_canonical, __smtx_seq_canonical]
  | .qcons e s => by
    obtain ⟨he1, he2, -, -⟩ := toVal_props4 e
    obtain ⟨hs1, hs2, -, -⟩ := toVal_props4 s
    have ht : __smtx_typeof_seq_value (tailSeq s) = (if s.isSeqV then s.ty else .Seq .None) := by
      by_cases h : s.isSeqV = true
      · rw [toVal_tail h] at hs1
        simpa [h, __smtx_typeof_value] using hs1
      · simp [tailSeq, h, __smtx_typeof_seq_value]
    have hc : __smtx_seq_canonical univ (tailSeq s) = true := by
      by_cases h : s.isSeqV = true
      · rw [toVal_tail h] at hs2
        simpa [__smtx_value_canonical] using hs2
      · simp [tailSeq, h, __smtx_seq_canonical]
    refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
    · rw [toVal_qcons]
      simp only [__smtx_typeof_value, __smtx_typeof_seq_value, ht, he1, MVal.ty, native_ite, native_Teq,
        beq_iff_eq, decide_eq_true_eq]
    · rw [toVal_qcons]
      simp [__smtx_value_canonical, __smtx_seq_canonical, he2, hc, native_and]
  | .uval .. | .fn .. => by
    refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩ <;>
      simp [toVal, MVal.ty, __smtx_typeof_value, __smtx_value_canonical, native_usort_mem]
  | .re r => by
    refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
    · rfl
    · simp only [toVal, __smtx_value_canonical]; exact TRe.toS_canonical r
  | .app f a => by
    obtain ⟨hf1, hf2, -, -⟩ := toVal_props4 f
    obtain ⟨ha1, ha2, -, -⟩ := toVal_props4 a
    refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
    · simp only [toVal, MVal.ty, __smtx_typeof_value, hf1, ha1]
    · simp only [toVal, __smtx_value_canonical, hf2, ha2, native_and, Bool.and_self]
  | .sempty T => by
    have hm : SetMap (.sempty T) T.val.asTy (SmtMap.default T.val.asTy (.Boolean false)) :=
      ⟨rfl, by simp [__smtx_map_canonical, __smtx_map_default_canonical, __smtx_value_canonical,
          __smtx_typeof_value, __smtx_type_default, native_ite, native_veq, native_and],
        rfl, rfl, rfl, fun w => by simp [__smtx_map_lookup, MVal.elems]⟩
    refine ⟨?_, set_canonical_of hm.canon hm.dflt, fun U _ hU => ?_, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
    · simp [toVal, MVal.ty, __smtx_typeof_value, __smtx_typeof_map_value, __smtx_map_to_set_type]
    · simp only [MVal.ty, SmtType.Set.injEq] at hU; subst hU; exact ⟨_, hm⟩
  | .sins e s => by
    obtain ⟨he1, he2, -, -⟩ := toVal_props4 e
    obtain ⟨-, -, hs3, -⟩ := toVal_props4 s
    -- the well-typed case
    have key : ∀ T, s.isSet = true → s.ty = .Set T → e.ty = T → (MVal.sins e s).ty = .Set T →
        ∃ m, SetMap (.sins e s) T m := by
      intro T hsSet hsT heT hty
      obtain ⟨m, hm⟩ := hs3 T hsSet hsT
      refine ⟨upd m (toVal e) (.Boolean true), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [toVal, hty, hm.val]
      · exact LogosFacts.map_update_canonical univ m _ _ hm.canon he2 (by simp [__smtx_value_canonical])
      · exact LogosFacts.map_update_typed m T .Bool _ _ hm.typed (he1.trans heT) rfl
      · rw [LogosFacts.map_update_default, hm.dflt]
      · rw [LogosFacts.map_update_leaf, hm.leaf]
      · intro w
        by_cases hw : toVal e = w
        · subst hw
          rw [LogosFacts.map_lookup_update_same univ m _ _ hm.canon]
          simp [MVal.elems]
        · rw [LogosFacts.map_lookup_update_other univ m _ _ _ hm.canon (by simp [native_veq, hw]), hm.lookup w]
          simp [MVal.elems, hw]
    -- the type of `sins e s`, and its value when it is not a set
    cases hw : (MVal.sins e s).sort? with
    | some ty =>
      obtain ⟨T, rfl, hsSet, hsT, heT⟩ := sins_sort hw
      have hty : (MVal.sins e s).ty = .Set T.asTy := (sort_sound hw).2
      obtain ⟨m, hm⟩ := key T.asTy hsSet (sort_sound hsT).2 (sort_sound heT).2 hty
      refine ⟨?_, ?_, fun U _ hU => ?_, fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
      · rw [hm.val, hty]; simp [__smtx_typeof_value, hm.typed, __smtx_map_to_set_type]
      · rw [hm.val]; exact set_canonical_of hm.canon hm.dflt
      · rw [hty] at hU; simp only [SmtType.Set.injEq] at hU; subst hU; exact ⟨m, hm⟩
    | none =>
      have hty := (set_invalid (s := .sins e s) rfl).mp hw
      have hnv : toVal (.sins e s) = .NotValue := by simp [toVal, hty]
      refine ⟨?_, ?_, fun U _ hU => (by rw [hty] at hU; cases hU), fun _ _ h _ _ => by simp [MVal.isArr] at h⟩
      · rw [hnv, hty]; rfl
      · rw [hnv]; rfl
  | .aconst I d => by
    obtain ⟨hd1, hd2, -, -⟩ := toVal_props4 d
    by_cases hw : (MVal.aconst I d).ty = badArrTy
    · have hv := toVal_badArr_aconst hw
      refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun I' U' _ hT hI => ?_⟩
      · rw [hv, hw]; exact badArr_props.1
      · rw [hv]; exact badArr_props.2
      · rw [hw] at hT; cases hT; exact absurd rfl hI
    · obtain ⟨hty, hok, hdN, hdB, hdef⟩ := aconst_ty hw
      have hm : ArrMap (.aconst I d) (tyS I) d.ty (SmtMap.default (tyS I) (toVal d)) := by
        refine ⟨?_, ?_, ?_, rfl, fun w => rfl⟩
        · simp only [toVal, show ((MVal.aconst I d).ty != badArrTy) = true by simpa using hw, ↓reduceIte]
        · simp only [__smtx_map_canonical, __smtx_map_default_canonical, hd2, native_and, Bool.and_true]
          rw [idx_finite hok]
          rcases hdef with hfalse | hdd
          · rw [hfalse]; rfl
          · obtain ⟨h1, -⟩ := isTypeDefault_toVal hdd hdN hdB
            rw [hd1, ← h1]
            simp [native_ite, native_veq]
        · simp [__smtx_typeof_map_value, hd1]
      refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun I' U' _ hT _ => ?_⟩
      · rw [hm.val, hty]; simp [__smtx_typeof_value, hm.typed]
      · rw [hm.val]; simp [__smtx_value_canonical, hm.canon]
      · rw [hty] at hT; simp only [SmtType.Map.injEq] at hT; obtain ⟨rfl, rfl⟩ := hT; exact ⟨_, hm⟩
  | .astore a i e => by
    obtain ⟨-, -, -, ha4⟩ := toVal_props4 a
    obtain ⟨hi1, hi2, -, -⟩ := toVal_props4 i
    obtain ⟨he1, he2, -, -⟩ := toVal_props4 e
    by_cases hw : (MVal.astore a i e).ty = badArrTy
    · have hv := toVal_badArr_astore hw
      refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun I' U' _ hT hI => ?_⟩
      · rw [hv, hw]; exact badArr_props.1
      · rw [hv]; exact badArr_props.2
      · rw [hw] at hT; cases hT; exact absurd rfl hI
    · obtain ⟨I, U, hty, haT, haA, hI, -, hiT, heT⟩ := astore_ty hw
      obtain ⟨ma, hma⟩ := ha4 I U haA haT hI
      have hm : ArrMap (.astore a i e) I U (upd ma (toVal i) (toVal e)) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [toVal, show ((MVal.astore a i e).ty != badArrTy) = true by simpa using hw, ↓reduceIte, hma.val]
        · exact LogosFacts.map_update_canonical univ ma _ _ hma.canon hi2 he2
        · exact LogosFacts.map_update_typed ma I U _ _ hma.typed (hi1.trans hiT) (he1.trans heT)
        · rw [LogosFacts.map_update_leaf, hma.leaf]; rfl
        · intro w
          by_cases hw' : toVal i = w
          · subst hw'
            rw [LogosFacts.map_lookup_update_same univ ma _ _ hma.canon]
            simp [alookupV]
          · rw [LogosFacts.map_lookup_update_other univ ma _ _ _ hma.canon (by simp [native_veq, hw']), hma.lookup w]
            simp [alookupV, hw']
      refine ⟨?_, ?_, fun _ h => by simp [MVal.isSet] at h, fun I' U' _ hT _ => ?_⟩
      · rw [hm.val, hty]; simp [__smtx_typeof_value, hm.typed]
      · rw [hm.val]; simp [__smtx_value_canonical, hm.canon]
      · rw [hty] at hT; simp only [SmtType.Map.injEq] at hT; obtain ⟨rfl, rfl⟩ := hT; exact ⟨_, hm⟩
termination_by v => sizeOf v

/-- **The values' types and canonicity, and the maps of sets.** -/
theorem toVal_props (v : MVal) :
    __smtx_typeof_value (toVal v) = v.ty ∧ __smtx_value_canonical univ (toVal v) = true ∧
      (∀ T, v.isSet = true → v.ty = .Set T → ∃ m, SetMap v T m) :=
  ⟨(toVal_props4 v).1, (toVal_props4 v).2.1, (toVal_props4 v).2.2.1⟩

/-- The function of a model's identifier. -/
noncomputable def tableFun (M : Model) (e : ModelId) (A B : SmtType) (i : SmtValue) : SmtValue :=
  open Classical in
  if h : ∃ k : ℕ, e = (k : ℝ) + 1 then
    match M.funs[Classical.choose h]? with
    | some t =>
      if tyS t.dom.val = A ∧ tyS t.rng.val = B then
        match t.entries.find? (fun p => decide (toVal p.1 = i)) with
        | some (_, v) => toVal v
        | none => toVal t.default
      else __smtx_type_default B
    | none => __smtx_type_default B
  else __smtx_type_default B

private noncomputable def seqNthDefault (T : SmtType) : SmtValue :=
  if __smtx_type_wf T then __smtx_type_default T else .Boolean false

/-- The reserved map contains exactly the choices accepted by the native
sort check, including when the candidate supplies malformed entries. -/
private noncomputable def hasValueType (v : MVal) (T : SmtType) : Bool :=
  v.sort?.map TypeNode.asTy == some T

omit [LogosFacts] in
private theorem hasValueType_sound {v : MVal} {T : SmtType} (h : hasValueType v T = true) :
    v.ty = T := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp h)
  exact (sort_sound ht).2

omit [LogosFacts] in
private theorem hasValueType_eq {T : TypeNode} (ht : T.valid = true) (v : MVal) :
    hasValueType v T.asTy = (v.sort? == some T) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasValueType, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨u, hu, he⟩
    have h := u.valid_sound (sort_sound hu).1
    rw [hu, ← h.roundtrip, he, (T.valid_sound ht).roundtrip]
  · intro h
    exact ⟨T, h, rfl⟩

private noncomputable def seqNthIndexMap (T : SmtType) : List (Int × MVal) → SmtMap
  | [] => .default .Int (seqNthDefault T)
  | (i, v) :: rest =>
    let m := seqNthIndexMap T rest
    if hasValueType v T then upd m (.Numeral i) (toVal v) else m

private noncomputable def seqNthMap (T : SmtType) : List (MVal × List (Int × MVal)) → SmtMap
  | [] => .default (.Seq T) (.Map (seqNthIndexMap T []))
  | (s, entries) :: rest =>
    let m := seqNthMap T rest
    if hasValueType s (.Seq T) then upd m (toVal s) (.Map (seqNthIndexMap T entries)) else m

noncomputable def defaultSymbol (M : Model) (name : native_String) (ty : SmtType) : SmtValue :=
  if name == native_oob_seq_nth_id && !M.oobSeqNth.isEmpty then
    match ty with
    | .Map (.Seq T) (.Map .Int U) =>
      if T == U then .Map (seqNthMap T M.oobSeqNth) else __smtx_type_default ty
    | _ => __smtx_type_default ty
  else __smtx_type_default ty

/-- The name of the Logos symbol of the constant `x` (`native_uconst_id`). -/
def keyName (x : String) : native_String := Smtm.native_uconst_id (constId x)

section
omit [LogosFacts]

/-- Recover the digits of a name from its bijective base-`b` encoding, starting
with the last character. Each digit is in `[1,b]`, even for a NUL. -/
private theorem nameDigits_inj (b : Nat) (xs ys : List Char)
    (hx : ∀ c ∈ xs, c.toNat < b) (hy : ∀ c ∈ ys, c.toNat < b)
    (h : xs.foldl (fun a c => a * b + (c.toNat + 1)) 0 =
         ys.foldl (fun a c => a * b + (c.toNat + 1)) 0) : xs = ys := by
  suffices ∀ (xs ys : List Char), (∀ c ∈ xs, c.toNat < b) → (∀ c ∈ ys, c.toNat < b) →
      xs.reverse.foldl (fun a c => a * b + (c.toNat + 1)) 0 =
        ys.reverse.foldl (fun a c => a * b + (c.toNat + 1)) 0 → xs = ys by
    simpa using this xs.reverse ys.reverse (by simpa) (by simpa) (by simpa)
  intro xs
  induction xs with
  | nil =>
    intro ys _ _ h
    cases ys with
    | nil => rfl
    | cons => simp only [List.reverse_nil, List.foldl_nil, List.reverse_cons,
      List.foldl_append, List.foldl_cons] at h; omega
  | cons x xs ih =>
    intro ys hx hy h
    cases ys with
    | nil => simp only [List.reverse_nil, List.foldl_nil, List.reverse_cons,
      List.foldl_append, List.foldl_cons] at h; omega
    | cons y ys =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      simp only [List.forall_mem_cons] at hx hy
      have digits {m n : Nat} (he : m * b + (x.toNat + 1) = n * b + (y.toNat + 1)) :
          m = n ∧ x = y := by
        have hm : m = n := by
          rcases Nat.lt_trichotomy m n with h | h | h
          · have := Nat.mul_le_mul_right b h
            rw [Nat.succ_mul] at this
            omega
          · exact h
          · have := Nat.mul_le_mul_right b h
            rw [Nat.succ_mul] at this
            omega
        subst n
        exact ⟨rfl, Char.toNat_inj.mp (by omega)⟩
      obtain ⟨ha, rfl⟩ := digits h
      rw [ih ys hx.2 hy.2 ha]

private theorem constId_inj {x y : String} (h : constId x = constId y) : x = y := by
  have unicode (c : Char) : c.toNat < 0x110000 := by
    have hv := c.valid
    simp only [UInt32.isValidChar, Char.toNat_val] at hv
    omega
  apply String.toList_inj.mp
  unfold constId at h
  split at h <;> split at h
  · rename_i hx hy
    simp only [List.all_eq_true, decide_eq_true_eq] at hx hy
    exact nameDigits_inj 128 _ _ hx hy (by omega)
  · omega
  · omega
  · exact nameDigits_inj 0x110000 _ _ (fun c _ => unicode c) (fun c _ => unicode c) (by omega)

private def readDecimal (ds : List Char) (n : Nat) : Nat :=
  ds.foldl (fun a c => 10 * a + (c.toNat - 48)) n

private theorem readDecimal_digits (fuel n : Nat) (ds : List Char) (h : n < fuel) :
    readDecimal (Nat.toDigitsCore 10 fuel n ds) 0 = readDecimal ds n := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel ih =>
    have digit : (Nat.digitChar (n % 10)).toNat - 48 = n % 10 := by
      have hd : ∀ d : Fin 10, (Nat.digitChar d.val).toNat - 48 = d.val := by decide
      exact hd ⟨n % 10, by omega⟩
    rw [Nat.toDigitsCore]
    split
    · simp only [readDecimal, List.foldl_cons, digit]
      congr 1
      omega
    · rw [ih _ _ (by omega)]
      simp only [readDecimal, List.foldl_cons, digit]
      congr 1
      omega

/-- Decimal indices printed by Logos identify their underlying naturals. -/
theorem decimal_inj {n m : Nat} (h : toString n = toString m) : n = m := by
  have h' := congrArg (fun s : String => readDecimal s.toList 0) h
  change readDecimal (String.ofList (Nat.toDigits 10 n)).toList 0 =
    readDecimal (String.ofList (Nat.toDigits 10 m)).toList 0 at h'
  simp only [String.toList_ofList, Nat.toDigits, readDecimal_digits _ _ _ (Nat.lt_succ_self _)] at h'
  exact h'

private theorem decimalName_inj {n m : Nat}
    (h : native_string_lit (toString n) = native_string_lit (toString m)) : n = m := by
  apply decimal_inj
  rw [← beq_iff_eq, ← TypeNode.streq, native_streq, decide_eq_true_eq]
  exact h

/-- Distinct Telos constants give distinct Logos model keys. -/
theorem keyName_inj {x y : String} (h : keyName x = keyName y) : x = y := by
  unfold keyName native_uconst_id at h
  exact constId_inj (decimalName_inj (List.append_cancel_left h))

/-- The symbol names used in the Logos interpretation. -/
def ModelSymbol.name : ModelSymbol → native_String
  | .const x => keyName x
  | .wrongSel c j => native_wrong_apply_sel_id c j
  | .divByZero => native_div_by_zero_id
  | .modByZero => native_mod_by_zero_id
  | .qdivByZero => native_qdiv_by_zero_id
  | .oobSeqNth => native_oob_seq_nth_id

private theorem decimal_no_sep (n : Nat) : 95 ∉ native_string_lit (toString n) := by
  have digits (fuel n : Nat) (ds : List Char) (h : 95 ∉ ds.map Char.toNat) :
      95 ∉ (Nat.toDigitsCore 10 fuel n ds).map Char.toNat := by
    induction fuel generalizing n ds with
    | zero => exact h
    | succ fuel ih =>
      have hd : ∀ i : Fin 10, 95 ≠ (Nat.digitChar i.val).toNat := by decide
      have h' : 95 ∉ ((Nat.digitChar (n % 10)) :: ds).map Char.toNat := by
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hd ⟨_, by omega⟩, h⟩
      rw [Nat.toDigitsCore]
      split
      · exact h'
      · exact ih _ _ h'
  change 95 ∉ (String.ofList (Nat.toDigits 10 n)).toList.map Char.toNat
  rw [String.toList_ofList, Nat.toDigits]
  exact digits _ _ _ (by simp)

private theorem sep_inj {xs ys us vs : List Nat} (hx : 95 ∉ xs) (hy : 95 ∉ ys)
    (h : xs ++ (95 :: us) = ys ++ (95 :: vs)) : xs = ys ∧ us = vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using h
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (hy (List.mem_cons.mpr (.inl h.1)))
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact False.elim (hx (List.mem_cons.mpr (.inl h.1.symm)))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun hm => hx (List.mem_cons_of_mem _ hm))
        (fun hm => hy (List.mem_cons_of_mem _ hm)) h
      exact ⟨rfl, rfl⟩

private theorem ModelSymbol.name_inj {a b : ModelSymbol} (h : a.name = b.name) : a = b := by
  -- Each kind of symbol has a different character after the leading '@'.
  let tag : ModelSymbol → Nat
    | .const _ => 'u'.toNat
    | .wrongSel .. => 'w'.toNat
    | .divByZero => 'd'.toNat
    | .modByZero => 'm'.toNat
    | .qdivByZero => 'q'.toNat
    | .oobSeqNth => 'o'.toNat
  have tagName (s : ModelSymbol) : s.name[1]? = some (tag s) := by cases s <;> rfl
  have ht : tag a = tag b := Option.some.inj ((tagName a).symm.trans (by rw [h, tagName]))
  cases a <;> cases b <;> try rfl
  all_goals simp only [tag] at ht
  all_goals try exact absurd ht (by decide)
  · exact congrArg _ (keyName_inj h)
  · rename_i i j i' j'
    simp only [ModelSymbol.name, native_wrong_apply_sel_id, List.append_assoc] at h
    have hh := List.append_cancel_left h
    obtain ⟨hi, hj⟩ := sep_inj (us := native_string_lit (toString j))
      (vs := native_string_lit (toString j')) (decimal_no_sep i) (decimal_no_sep i') hh
    rw [decimalName_inj hi, decimalName_inj hj]

/-- Only the interpretation needs an inverse of the symbol encoding. -/
noncomputable def Model.lookup (M : Model) (x : native_String) (T : SmtType) : Option MVal :=
  open Classical in
  if h : ∃ s : ModelSymbol, s.name = x then M.lookupBy h.choose (Model.sameSort · T) else none

private theorem lookup_name (M : Model) (s : ModelSymbol) (T : SmtType) :
    M.lookup s.name T = M.lookupBy s (Model.sameSort · T) := by
  have h : ∃ y : ModelSymbol, y.name = s.name := ⟨s, rfl⟩
  rw [Model.lookup, dite_eq_left h, ModelSymbol.name_inj h.choose_spec]

end

def Model.oobSeqNthType (T : SmtType) : SmtType := .Map (.Seq T) (.Map .Int T)

/-- **The Logos model of a model.** -/
noncomputable def toSmtModel (M : Model) : SmtModel where
  values k :=
    if k.isVar then __smtx_type_default k.ty else
    match M.lookup k.name k.ty with
    | some v => toVal v
    | none => defaultSymbol M k.name k.ty
  nativeFuns := tableFun M
  usortDom := fun _ => Set.univ

omit [LogosFacts] in
theorem Model.sameSort_eq {t : TypeNode} (ht : t.valid = true) :
    Model.sameSort t = (· == tyS t) := by
  have ht := t.valid_sound ht
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [Model.sameSort, Bool.and_eq_true, beq_iff_eq, tyS_eq]
  constructor
  · rintro ⟨hs, hu⟩
    obtain ⟨v, hv, he⟩ := Node.simpleTy_rt _ hs
    rw [hu] at hv
    cases hv
    exact he.symm
  · rintro rfl
    rw [ht.translation]
    exact ⟨ht.simple, ht.roundtrip⟩

omit [LogosFacts] in
private theorem sameSort_native {t : TypeNode} (ht : t.valid = true) :
    (fun u => Model.sameSort u (tyS t)) = (· == t) := by
  have hv := t.valid_sound ht
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [Model.sameSort, tyS_eq, hv.translation, hv.simple, hv.roundtrip,
    Bool.true_and, beq_iff_eq, Option.some.injEq]
  exact eq_comm

omit [LogosFacts] in
private theorem lookupOobSeqNth_eq (M : Model) (T : ModelElement) :
    M.lookupOobSeqNth T = M.lookup native_oob_seq_nth_id (Model.oobSeqNthType T.val.asTy) := by
  let U := TypeNode.array (.sequence T.val) (.array .integer T.val)
  have hv : U.valid = true := by
    have ht := T.property
    simp only [Bool.and_eq_true] at ht
    simp only [U, TypeNode.valid, ht.1, ht.2]
    rfl
  have he : Model.oobSeqNthType T.val.asTy = tyS U := by
    rw [tyS_eq, (U.valid_sound hv).translation]; rfl
  rw [he, show native_oob_seq_nth_id = ModelSymbol.oobSeqNth.name from rfl, lookup_name, sameSort_native hv]
  rfl

/-- Interpret the native environment at a Logos variable key. -/
def Model.Env.lookup (env : Model.Env) (x : native_String) (T : SmtType) : Option MVal :=
  env.lookupBy (fun y => native_streq (native_string_lit y) x) (Model.sameSort · T)

/-- `toSmtModel`, with the values of the bound variables of `env` pushed
(`native_model_push`, `toSmtModelE_push`). -/
noncomputable def toSmtModelE (M : Model) (env : Model.Env) : SmtModel where
  values k :=
    if k.isVar then
      match env.lookup k.name k.ty with
      | some v => toVal v
      | none => __smtx_type_default k.ty
    else
    match M.lookup k.name k.ty with
    | some v => toVal v
    | none => defaultSymbol M k.name k.ty
  nativeFuns := tableFun M
  usortDom := fun _ => Set.univ

omit [LogosFacts] in
theorem toSmtModelE_nil (M : Model) : toSmtModelE M [] = toSmtModel M := by
  simp only [toSmtModelE, toSmtModel, Model.Env.lookup, Model.Env.lookupBy]

omit [LogosFacts] in
/-- Pushing a value on the model of `env` gives that of the longer `env`. -/
theorem toSmtModelE_push (M : Model) (env : Model.Env) (s : String) (T : TypeNode) (v : MVal)
    (ht : T.valid = true) :
    native_model_push (toSmtModelE M env) (native_string_lit s) (tyS T) (toVal v) = toSmtModelE M ((s, T, v) :: env) := by
  simp only [native_model_push, toSmtModelE]
  congr 1
  funext k
  rcases k with ⟨isVar, name, ty⟩
  cases isVar with
  | false => simp
  | true =>
    by_cases h : name = native_string_lit s ∧ ty = tyS T
    · obtain ⟨rfl, rfl⟩ := h
      simp [Model.Env.lookup, Model.Env.lookupBy, native_streq, Model.sameSort_eq ht]
    · have h1 : ¬ ({ isVar := true, name := name, ty := ty } : SmtModelKey) = { isVar := true, name := native_string_lit s, ty := tyS T } := by
        intro e; cases e; exact h ⟨rfl, rfl⟩
      have h2 : (native_streq (native_string_lit s) name && ty == tyS T) = false := by
        rw [Bool.eq_false_iff]; intro e
        simp only [Bool.and_eq_true, native_streq, decide_eq_true_eq, beq_iff_eq] at e
        exact h ⟨e.1.symm, e.2⟩
      simp only [h1, ↓reduceIte, Model.Env.lookup, Model.Env.lookupBy, Model.sameSort_eq ht, h2, Bool.false_eq_true]

omit [LogosFacts] in
theorem usort_dom_wf_univ : usort_dom_wf (fun _ => (Set.univ : Set ModelId)) := by
  intro i
  refine ⟨Set.mem_univ _, fun _ n => ⟨(n : ℝ), Set.mem_univ _, ?_⟩⟩
  simp

theorem typeof_toVal (v : MVal) : __smtx_typeof_value (toVal v) = v.ty := (toVal_props v).1

theorem canonical_toVal (v : MVal) :
    __smtx_value_canonical (fun _ => (Set.univ : Set ModelId)) (toVal v) = true := (toVal_props v).2.1

theorem default_ok {T : SmtType} (h : __smtx_type_wf T = true) :
    __smtx_typeof_value (__smtx_type_default T) = T ∧
      __smtx_value_canonical (fun _ => (Set.univ : Set ModelId)) (__smtx_type_default T) = true :=
  LogosFacts.type_default_ok _ usort_dom_wf_univ T h

private theorem seqNthIndexMap_ok (T : SmtType) : ∀ entries,
    __smtx_map_canonical univ (seqNthIndexMap T entries) = true ∧
      (__smtx_type_wf T = true → __smtx_typeof_map_value (seqNthIndexMap T entries) = .Map .Int T)
  | [] => by
    have hcan : __smtx_value_canonical univ (seqNthDefault T) = true := by
      unfold seqNthDefault
      split
      · exact (default_ok ‹_›).2
      · rfl
    refine ⟨?_, fun hT => ?_⟩
    · simpa [seqNthIndexMap, __smtx_map_canonical, __smtx_map_default_canonical,
        __smtx_is_finite_type, __smtx_type_bounded, native_ite, native_and] using hcan
    · simp [seqNthIndexMap, seqNthDefault, hT, __smtx_typeof_map_value, (default_ok hT).1]
  | (i, v) :: rest => by
    obtain ⟨hc, ht⟩ := seqNthIndexMap_ok T rest
    by_cases hv : hasValueType v T = true
    · simp only [seqNthIndexMap, hv, ↓reduceIte]
      exact ⟨LogosFacts.map_update_canonical univ _ _ _ hc rfl (canonical_toVal v),
        fun hT => LogosFacts.map_update_typed _ _ _ _ _ (ht hT) rfl ((typeof_toVal v).trans (hasValueType_sound hv))⟩
    · simpa [seqNthIndexMap, hv] using And.intro hc ht

private theorem seqNthMap_ok (T : SmtType) : ∀ entries,
    __smtx_map_canonical univ (seqNthMap T entries) = true ∧
      (__smtx_type_wf T = true → __smtx_typeof_map_value (seqNthMap T entries) = Model.oobSeqNthType T)
  | [] => by
    obtain ⟨hc, ht⟩ := seqNthIndexMap_ok T []
    refine ⟨?_, fun hT => ?_⟩
    · simp [seqNthMap, __smtx_map_canonical, __smtx_map_default_canonical,
        __smtx_is_finite_type, __smtx_type_bounded, native_ite, native_and, __smtx_value_canonical, hc]
    · simp [seqNthMap, Model.oobSeqNthType, __smtx_typeof_map_value, __smtx_typeof_value, ht hT]
  | (s, entries) :: rest => by
    obtain ⟨hc, ht⟩ := seqNthMap_ok T rest
    by_cases hs : hasValueType s (.Seq T) = true
    · obtain ⟨hc', ht'⟩ := seqNthIndexMap_ok T entries
      simp only [seqNthMap, hs, ↓reduceIte]
      exact ⟨LogosFacts.map_update_canonical univ _ _ _ hc (canonical_toVal s) hc',
        fun hT => LogosFacts.map_update_typed _ _ _ _ _ (ht hT) ((typeof_toVal s).trans (hasValueType_sound hs)) (ht' hT)⟩
    · simpa [seqNthMap, hs] using And.intro hc ht

private theorem defaultSymbol_ok (M : Model) (name : native_String) {T : SmtType}
    (hT : __smtx_type_wf T = true) :
    __smtx_typeof_value (defaultSymbol M name T) = T ∧
      __smtx_value_canonical univ (defaultSymbol M name T) = true := by
  unfold defaultSymbol
  split
  · split
    · rename_i U V
      split
      · rename_i huv
        have he : U = V := by simpa using huv
        subst V
        have hw : __smtx_type_wf U = true := by
          cases U <;>
            simp_all [__smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
              __smtx_inhabited_type, native_and]
        exact ⟨(seqNthMap_ok U _).2 hw, (seqNthMap_ok U _).1⟩
      · exact default_ok hT
    all_goals exact default_ok hT
  · exact default_ok hT

omit [LogosFacts] in
theorem type_wf_range {A B : SmtType} (h : __smtx_type_wf (SmtType.FunType A B) = true) :
    __smtx_type_wf B = true := by
  simp only [__smtx_type_wf, native_and, Bool.and_eq_true] at h
  exact h.2

omit [LogosFacts] in
private theorem modelSort_inj {a b : ModelSort} :
    tyS a.val = tyS b.val ↔ a = b := by
  refine ⟨fun he => Subtype.ext ?_, by rintro rfl; rfl⟩
  have ha := a.val.valid_sound a.property
  have hb := b.val.valid_sound b.property
  rw [tyS_eq, tyS_eq, ha.translation, hb.translation] at he
  exact Option.some.inj (ha.roundtrip.symm.trans ((congrArg TypeNode.ofSmt he).trans hb.roundtrip))

omit [LogosFacts] in
theorem matchesSort_ty {v : MVal} {T : TypeNode} (ht : T.valid = true)
    (h : Model.matchesSort v T = true) : v.ty = tyS T := by
  rw [tyS_eq, (T.valid_sound ht).translation]
  exact (sort_sound (beq_iff_eq.mp h : v.sort? = some T)).2

omit [LogosFacts] in
private theorem entry_ty {v : MVal} {t : TypeNode} {T : SmtType}
    (hv : Model.matchesSort v t = true) (hm : Model.sameSort t T = true) :
    v.ty = T := by
  have ht := MVal.sort_valid (beq_iff_eq.mp hv : v.sort? = some t)
  rw [Model.sameSort_eq ht, beq_iff_eq] at hm
  exact (matchesSort_ty ht hv).trans hm.symm

omit [LogosFacts] in
/-- Read the same entry when checking its type and its finite-domain membership. -/
theorem lookup_mem {M : Model} {x : native_String} {T : SmtType} {v : MVal}
    (hk : M.lookup x T = some v) :
    ∃ s U, Model.sameSort U T = true ∧ ((s, U, v) ∈ M.consts.toList ∨ (s, U, v) ∈ M.others) := by
  unfold Model.lookup at hk
  split at hk
  case isFalse => cases hk
  unfold Model.lookupBy at hk
  split at hk
  · rename_i y U w hf
    cases hk
    have hm := Array.find?_some hf
    dsimp only at hm
    exact ⟨y, U, (Bool.and_eq_true_iff.mp hm).2,
      .inr (Array.mem_of_find?_eq_some hf)⟩
  · split at hk
    · rename_i t w hc'
      split at hk
      · rename_i hm
        cases hk
        exact ⟨_, t, hm, .inl (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hc')⟩
      · cases hk
    · cases hk

omit [LogosFacts] in
/-- A symbol looked up has a value of its type. -/
theorem lookup_ty {M : Model} (h : M.constsOk = true) {x : native_String} {T : SmtType} {v : MVal}
    (hk : M.lookup x T = some v) : v.ty = T := by
  obtain ⟨hc, ho⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨s, U, hm, hmem | hmem⟩ := lookup_mem hk
  · exact entry_ty (List.all_eq_true.mp hc _ hmem) hm
  · exact entry_ty (Array.all_eq_true_iff_forall_mem.mp ho _ hmem) hm

omit [LogosFacts] in
theorem tablesOk_get {M : Model} (h : M.tablesOk = true) {k : Nat} {t : FunTable}
    (hk : M.funs[k]? = some t) :
    (∀ p ∈ t.entries, p.2.ty = tyS t.rng.val) ∧ t.default.ty = tyS t.rng.val := by
  have ok := Array.all_eq_true_iff_forall_mem.mp h t (Array.mem_of_getElem? hk)
  obtain ⟨entries, dflt⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun p hp => matchesSort_ty t.rng.property (List.all_eq_true.mp entries p hp),
    matchesSort_ty t.rng.property dflt⟩

/-- **The Logos model is well formed.** -/
theorem toSmtModel_wf {M : Model} (hc : M.constsOk = true) (ht : M.tablesOk = true) :
    model_wf (toSmtModel M) := by
  refine ⟨?_, ?_, ?_, usort_dom_wf_univ⟩
  · intro isVar s T hT
    simp only [toSmtModel]
    split
    · exact (default_ok hT).1
    · split
      · rename_i v hk
        rw [typeof_toVal]; exact lookup_ty hc hk
      · exact (defaultSymbol_ok M s hT).1
  · intro isVar s T hT
    simp only [toSmtModel]
    split
    · exact (default_ok hT).2
    · split
      · exact canonical_toVal _
      · exact (defaultSymbol_ok M s hT).2
  · intro fid A B i hAB _
    have hB := type_wf_range hAB
    unfold native_eval_fun_apply
    split
    · exact default_ok hB
    · simp only [model_fun_lookup, toSmtModel, tableFun]
      split
      · rename_i hfid
        split
        · rename_i t htk
          obtain ⟨hentries, hdef⟩ := tablesOk_get ht htk
          split
          · rename_i hty
            obtain ⟨-, rfl⟩ := hty
            split
            · rename_i a v hfind
              refine ⟨by rw [typeof_toVal]; exact hentries _ (List.mem_of_find?_eq_some hfind), ?_⟩
              exact canonical_toVal _
            · exact ⟨by rw [typeof_toVal]; exact hdef, canonical_toVal _⟩
          · exact default_ok hB
        · exact default_ok hB
      · exact default_ok hB

/-! ## Evaluation -/

variable {env : Model.Env}

/-- The memo has the values of its nodes in the model. -/
def MemoOk (M : Model) (env : Model.Env) (S : Model.Memo) : Prop :=
  ∀ t v, S.get? ⟨t⟩ = some (some v) → __smtx_model_eval (toSmtModelE M env) t.toSmt = toVal v

omit [LogosFacts] in
theorem memoOk_empty (M : Model) (env : Model.Env) : MemoOk M env {} := by
  intro t v h; simp at h

omit [LogosFacts] in
theorem memoOk_insert {M : Model} {S : Model.Memo} (hS : MemoOk M env S) {t : Node} {r : Option MVal}
    (ht : ∀ v, r = some v → __smtx_model_eval (toSmtModelE M env) t.toSmt = toVal v) : MemoOk M env (S.insert ⟨t⟩ r) := by
  intro u v h
  simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
  split at h
  · rename_i heq
    have htu : t = u := by simpa using heq
    subst htu
    exact ht v (Option.some.inj h)
  · exact hS u v (by simpa [Std.HashMap.get?_eq_getElem?] using h)

omit [LogosFacts] in
theorem toSmt_var (x : String) (T : TypeNode) :
    (Node.var x T).toSmt = SmtTerm.UConst (keyName x) (tyS T) := by
  rw [tyS_eq, Node.toSmt, Node.toEo]; rfl

omit [LogosFacts] in
theorem Model.lookupSort_lookup {M : Model} {x : ModelSymbol} {T : TypeNode} {v : MVal}
    (h : M.lookupSort x T = some v) : M.lookup x.name (tyS T) = some v := by
  unfold Model.lookupSort at h
  split at h
  · rename_i ht
    rw [lookup_name, sameSort_native ht]
    exact h
  · cases h

omit [LogosFacts] in
theorem Model.const_lookup {M : Model} {x : String} {T : TypeNode} {v : MVal}
    (h : M.const x T = some v) : M.lookup (keyName x) (tyS T) = some v :=
  Model.lookupSort_lookup h

omit [LogosFacts] in
theorem Model.Env.boundVar_lookup {env : Model.Env} {x : String} {T : TypeNode} {v : MVal}
    (h : env.boundVar x T = some v) : env.lookup (native_string_lit x) (tyS T) = some v := by
  unfold Model.Env.boundVar at h
  split at h
  · rename_i ht
    simp only [Model.Env.lookup, sameSort_native ht, TypeNode.streq]
    exact h
  · cases h

omit [LogosFacts] in
theorem Model.hasSort_sound {n : Node} {T : TypeNode} (h : Model.hasSort n T = true) :
    n.smtType = T.asTy :=
  Node.checkedType_sound (beq_iff_eq.mp h)

omit [LogosFacts] in
theorem eval_var {M : Model} {x : String} {T : TypeNode} {v : MVal} (h : M.const x T = some v) :
    __smtx_model_eval (toSmtModelE M env) (Node.var x T).toSmt = toVal v := by
  have h := Model.const_lookup h
  rw [toSmt_var, __smtx_model_eval.eq_def]
  simp only [native_model_lookup, model_key, toSmtModelE, Bool.false_eq_true, ↓reduceIte, h]

omit [LogosFacts] in
theorem toSmt_boundVar (x : String) (T : TypeNode) :
    (Node.boundVar x T).toSmt = SmtTerm.Var (native_string_lit x) (tyS T) := by
  rw [tyS_eq, Node.toSmt, Node.toEo]; rfl

omit [LogosFacts] in
theorem eval_boundVar {M : Model} {x : String} {T : TypeNode} {v : MVal}
    (h : env.lookup (native_string_lit x) (tyS T) = some v) :
    __smtx_model_eval (toSmtModelE M env) (Node.boundVar x T).toSmt = toVal v := by
  rw [toSmt_boundVar, __smtx_model_eval.eq_def]
  simp only [native_model_var_lookup, toSmtModelE, ↓reduceIte, h]

/-! ### Connectives -/

omit [LogosFacts] in
theorem eval_eq' (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.eq a b) = __smtx_model_eval_eq (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

/-! ### Equality of values -/

/-- The Logos value of a set is a set's, or `NotValue`; of anything else,
neither. -/
theorem toVal_set_shape (v : MVal) (h : v.isSet = true) :
    (∃ m, toVal v = .Set m) ∨ toVal v = .NotValue := by
  cases v <;> simp [MVal.isSet] at h
  · exact .inl ⟨_, rfl⟩
  · simp only [toVal]
    split
    · exact .inr rfl
    · split
      · exact .inl ⟨_, rfl⟩
      · exact .inr rfl

theorem toVal_nonset_shape (v : MVal) (h : v.isSet = false) :
    (∀ m, toVal v ≠ .Set m) ∧ toVal v ≠ .NotValue := by
  cases v
  case qcons e s => rw [toVal_qcons]; simp
  case aconst I d => simp only [toVal]; split <;> simp [badArr]
  case astore a i e => simp only [toVal]; split <;> (try split) <;> simp [badArr]
  all_goals simp_all [MVal.isSet, toVal]

theorem toVal_not_reglan (v : MVal) (hv : v.isRe = false) (r : SmtRegLan) : toVal v ≠ .RegLan r := by
  by_cases h : v.isSet = true
  · rcases toVal_set_shape v h with ⟨m, hm⟩ | hm <;> rw [hm] <;> simp
  · cases v
    case qcons e s => rw [toVal_qcons]; simp
    case aconst I d => simp only [toVal]; split <;> simp [badArr]
    case astore a i e => simp only [toVal]; split <;> (try split) <;> simp [badArr]
    all_goals simp_all [MVal.isSet, MVal.isRe, toVal]

/-- A set's type is a set type, or none. -/
theorem set_ty_shape (v : MVal) (h : v.isSet = true) : (∃ T, v.ty = .Set T) ∨ v.ty = .None := by
  cases v <;> simp [MVal.isSet] at h
  · exact .inl ⟨_, rfl⟩
  · rename_i e s
    cases ht : (MVal.sins e s).sort? with
    | none => exact .inr ((set_invalid (s := .sins e s) rfl).mp ht)
    | some T =>
      obtain ⟨U, rfl, _⟩ := sins_sort ht
      exact .inl ⟨U.asTy, (sort_sound ht).2⟩

/-- A set translates to a Logos set exactly when it is well typed. -/
theorem toVal_set_none (v : MVal) (hT : v.ty = .None) : toVal v = .NotValue ∨ v.isSet = false := by
  cases v with
  | sempty T => simp [MVal.ty] at hT
  | sins e s => exact .inl (by simp [toVal, hT])
  | _ => right; rfl

/-- Two sets' maps have the same lookups exactly when the sets have the same
elements (as Logos values). -/
theorem lookups_iff {a b : MVal} {T U : SmtType} {ma mb : SmtMap} (ha : SetMap a T ma) (hb : SetMap b U mb) :
    (∀ w, __smtx_map_lookup ma w = __smtx_map_lookup mb w) ↔
      (∀ e ∈ a.elems, ∃ f ∈ b.elems, toVal e = toVal f) ∧ (∀ f ∈ b.elems, ∃ e ∈ a.elems, toVal f = toVal e) := by
  simp only [ha.lookup, hb.lookup, SmtValue.Boolean.injEq, decide_eq_decide]
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun f hf => ?_⟩
    · obtain ⟨f, hf, hfe⟩ := (h (toVal e)).1 ⟨e, he, rfl⟩
      exact ⟨f, hf, hfe.symm⟩
    · obtain ⟨e, he, hef⟩ := (h (toVal f)).2 ⟨f, hf, rfl⟩
      exact ⟨e, he, hef.symm⟩
  · intro ⟨h1, h2⟩ w
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨f, hf, hef⟩ := h1 e he
      exact ⟨f, hf, hef.symm⟩
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨e, he, hfe⟩ := h2 f hf
      exact ⟨e, he, hfe.symm⟩

/-! ### Arrays -/

omit [LogosFacts] in
theorem arr_shape (v : MVal) (h : v.isArr = true) :
    v.ty = badArrTy ∨ ∃ I U, v.ty = .Map I U ∧ I ≠ .None := by
  cases v <;> simp [MVal.isArr] at h
  · rename_i I d
    by_cases hw : (MVal.aconst I d).ty = badArrTy
    · exact .inl hw
    · obtain ⟨hty, hok, -⟩ := aconst_ty hw
      exact .inr ⟨tyS I, d.ty, hty, by rw [idx_ty hok]; exact I.asTy_ne⟩
  · rename_i a i e
    by_cases hw : (MVal.astore a i e).ty = badArrTy
    · exact .inl hw
    · obtain ⟨I, U, hty, -, -, hI, -⟩ := astore_ty hw
      exact .inr ⟨I, U, hty, hI⟩

omit [LogosFacts] in
theorem map_ne_badArrTy {I U : SmtType} (hI : I ≠ .None) : SmtType.Map I U ≠ badArrTy := by
  intro h; simp only [badArrTy, SmtType.Map.injEq] at h; exact hI h.1

omit [LogosFacts] in
theorem toVal_arr_bad (v : MVal) (h : v.isArr = true) (hw : v.ty = badArrTy) : toVal v = badArr := by
  cases v <;> simp [MVal.isArr] at h
  · exact toVal_badArr_aconst hw
  · exact toVal_badArr_astore hw

omit [LogosFacts] in
/-- The Logos value of a value that is not an array is not a map. -/
theorem toVal_nonarr (v : MVal) (h : v.isArr = false) (m : SmtMap) : toVal v ≠ .Map m := by
  cases v
  case qcons e s => rw [toVal_qcons]; simp
  case sins e s => simp only [toVal]; repeat' split
                   all_goals simp
  all_goals simp_all [MVal.isArr, toVal]

theorem toVal_arr_map (v : MVal) (h : v.isArr = true) : ∃ m, toVal v = .Map m := by
  rcases arr_shape v h with hw | ⟨I, U, hT, hI⟩
  · exact ⟨_, toVal_arr_bad v h hw⟩
  · obtain ⟨m, hm⟩ := (toVal_props4 v).2.2.2 I U h hT hI
    exact ⟨m, hm.val⟩

theorem arrMap_ne_bad {v : MVal} {I U : SmtType} {m : SmtMap} (hm : ArrMap v I U m) (hI : I ≠ .None) :
    toVal v ≠ badArr := by
  rw [hm.val]
  intro h
  simp only [badArr, SmtValue.Map.injEq] at h
  have := hm.leaf
  rw [h] at this
  simp only [mapLeaf, SmtMap.default.injEq] at this
  exact hI this.1.symm

omit [LogosFacts] in
/-- The indices of a well-typed array are atoms. -/
theorem akeys_atoms : ∀ {v : MVal}, v.isArr = true → v.ty ≠ badArrTy → ∀ k ∈ v.akeys, k.isAtom = true
  | .astore a i e, _, hw, k, hk => by
    obtain ⟨I, U, -, haT, haA, hI, hiA, -, -⟩ := astore_ty hw
    simp only [MVal.akeys, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact hiA
    · exact akeys_atoms haA (by rw [haT]; exact map_ne_badArrTy hI) k hk
  | .aconst .., _, _, k, hk => by simp [MVal.akeys] at hk
  | .bool _, h, _, _, _ | .uval .., h, _, _, _ | .fn .., h, _, _, _ | .dtc .., h, _, _, _ | .app .., h, _, _, _
  | .int _, h, _, _, _ | .rat _, h, _, _, _ | .sempty _, h, _, _, _ | .sins .., h, _, _, _ | .str _, h, _, _, _
  | .qempty _, h, _, _, _ | .qcons .., h, _, _, _ | .re _, h, _, _, _ => by simp [MVal.isArr] at h

omit [LogosFacts] in
/-- Atoms are equal exactly when their Logos values are. -/
theorem atom_toVal_inj {i k : MVal} (hi : i.isAtom = true) (hk : k.isAtom = true) :
    toVal i = toVal k ↔ i = k := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  cases i <;> cases k <;> simp_all [MVal.isAtom, toVal]
  rename_i xs ys
  have hx : xs.map MVal.clampChar = xs := by
    calc
      _ = xs.map (fun c => c) := List.map_congr_left fun c hc => by simp [MVal.clampChar, hi c hc]
      _ = xs := List.map_id' xs
  have hy : ys.map MVal.clampChar = ys := by
    calc
      _ = ys.map (fun c => c) := List.map_congr_left fun c hc => by simp [MVal.clampChar, hk c hc]
      _ = ys := List.map_id' ys
  apply (List.map_inj_right (f := SmtValue.Char) (fun _ _ h => SmtValue.Char.inj h)).1
  apply (pack_inj .Char _ _).1
  simpa [native_pack_string, hx, hy] using h

omit [LogosFacts] in
/-- The element of a well-typed array at an atom is its lookup there. -/
theorem alookupV_aget : ∀ {v : MVal}, v.isArr = true → v.ty ≠ badArrTy → ∀ {k : MVal}, k.isAtom = true →
    alookupV v (toVal k) = toVal (v.aget k)
  | .astore a i e, _, hw, k, hk => by
    obtain ⟨I, U, -, haT, haA, hI, hiA, -, -⟩ := astore_ty hw
    simp only [alookupV, MVal.aget]
    by_cases h : i = k
    · subst h; simp
    · have hne : toVal i ≠ toVal k := fun e => h ((atom_toVal_inj hiA hk).1 e)
      simp only [hne, ↓reduceIte, beq_iff_eq, h]
      exact alookupV_aget haA (by rw [haT]; exact map_ne_badArrTy hI) hk
  | .aconst I d, _, _, k, _ => by simp [alookupV, MVal.aget]
  | .bool _, h, _, _, _ | .uval .., h, _, _, _ | .fn .., h, _, _, _ | .dtc .., h, _, _, _ | .app .., h, _, _, _
  | .int _, h, _, _, _ | .rat _, h, _, _, _ | .sempty _, h, _, _, _ | .sins .., h, _, _, _ | .str _, h, _, _, _
  | .qempty _, h, _, _, _ | .qcons .., h, _, _, _ | .re _, h, _, _, _ => by simp [MVal.isArr] at h

omit [LogosFacts] in
/-- Away from its indices, an array's element is its default. -/
theorem alookupV_out : ∀ {v : MVal}, v.isArr = true → ∀ {w : SmtValue}, (∀ k ∈ v.akeys, toVal k ≠ w) →
    alookupV v w = toVal v.adflt
  | .astore a i e, _, w, hw => by
    simp only [alookupV, MVal.adflt]
    have hne : toVal i ≠ w := hw i (by simp [MVal.akeys])
    simp only [hne, ↓reduceIte]
    by_cases ha : a.isArr = true
    · exact alookupV_out ha (fun k hk => hw k (by simp [MVal.akeys, hk]))
    · cases a <;> simp_all [MVal.isArr, alookupV, MVal.adflt]
  | .aconst I d, _, w, _ => by simp [alookupV, MVal.adflt]
  | .bool _, h, _, _ | .uval .., h, _, _ | .fn .., h, _, _ | .dtc .., h, _, _ | .app .., h, _, _
  | .int _, h, _, _ | .rat _, h, _, _ | .sempty _, h, _, _ | .sins .., h, _, _ | .str _, h, _, _
  | .qempty _, h, _, _ | .qcons .., h, _, _ | .re _, h, _, _ => by simp [MVal.isArr] at h

omit [LogosFacts] in
private theorem sort_success {v : MVal} {bad : SmtType} (h : v.sort? = none ↔ v.ty = bad) :
    v.sort?.isSome = (v.ty != bad) := by
  apply Bool.eq_iff_iff.mpr
  simp [Option.isSome_iff_ne_none, not_congr h]

omit [LogosFacts] in
private theorem sort_compare {a b : MVal} {bad : SmtType}
    (ha : a.sort? = none ↔ a.ty = bad) (hb : b.sort? = none ↔ b.ty = bad) :
    (a.sort? == b.sort?) = (a.ty == b.ty) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  cases h : a.sort? with
  | none => rw [ha.mp h, eq_comm, hb, eq_comm]
  | some t =>
    cases k : b.sort? with
    | none => rw [hb.mp k, ← ha, h]
    | some u =>
      obtain ⟨ht, he⟩ := sort_sound h
      obtain ⟨hu, hf⟩ := sort_sound k
      rw [he, hf]
      constructor
      · rintro h; cases h; rfl
      · intro h
        rw [← (t.valid_sound ht).roundtrip, ← (u.valid_sound hu).roundtrip, h]

omit [LogosFacts] in
private theorem element_inj {T U : ModelElement} : T.val.asTy = U.val.asTy ↔ T = U := by
  have ht := T.val.valid_sound (Bool.and_eq_true_iff.mp T.property).2
  have hu := U.val.valid_sound (Bool.and_eq_true_iff.mp U.property).2
  exact ⟨fun h => Subtype.ext (Option.some.inj
    (ht.roundtrip.symm.trans ((congrArg TypeNode.ofSmt h).trans hu.roundtrip))), by rintro rfl; rfl⟩

/-- **`veq` is Logos's equality of values.** -/
theorem veq_iff (a b : MVal) : MVal.veq a b = true ↔ toVal a = toVal b := by
  by_cases hA : (a.isArr || b.isArr) = true
  · rw [MVal.veq.eq_def]
    simp only [hA, ↓reduceDIte]
    by_cases hboth : (a.isArr && b.isArr) = true
    · simp only [hboth, ↓reduceDIte]
      have ha : a.isArr = true := by simp_all
      have hb : b.isArr = true := by simp_all
      rw [sort_success (arr_invalid ha), sort_success (arr_invalid hb),
        sort_compare (arr_invalid ha) (arr_invalid hb)]
      rcases arr_shape a ha with hwa | ⟨I, U, haT, hI⟩ <;> rcases arr_shape b hb with hwb | ⟨I', U', hbT, hI'⟩
      · -- both ill typed: both `badArr`
        have h1 : (a.ty != badArrTy) = false := by simp [hwa]
        have h2 : (b.ty != badArrTy) = false := by simp [hwb]
        simp only [h1, h2, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          toVal_arr_bad a ha hwa, toVal_arr_bad b hb hwb]
      · obtain ⟨mb, hmb⟩ := (toVal_props4 b).2.2.2 I' U' hb hbT hI'
        have hne := arrMap_ne_bad hmb hI'
        have h1 : (a.ty != badArrTy) = false := by simp [hwa]
        have h2 : (b.ty != badArrTy) = true := by simp [hbT, map_ne_badArrTy hI']
        simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
          Bool.and_false, false_iff, toVal_arr_bad a ha hwa]
        exact fun h => hne h.symm
      · obtain ⟨ma, hma⟩ := (toVal_props4 a).2.2.2 I U ha haT hI
        have hne := arrMap_ne_bad hma hI
        have h1 : (a.ty != badArrTy) = true := by simp [haT, map_ne_badArrTy hI]
        have h2 : (b.ty != badArrTy) = false := by simp [hwb]
        simp only [h1, h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
          Bool.false_and, false_iff, toVal_arr_bad b hb hwb]
        exact hne
      · obtain ⟨ma, hma⟩ := (toVal_props4 a).2.2.2 I U ha haT hI
        obtain ⟨mb, hmb⟩ := (toVal_props4 b).2.2.2 I' U' hb hbT hI'
        have hwa : a.ty ≠ badArrTy := by rw [haT]; exact map_ne_badArrTy hI
        have hwb : b.ty ≠ badArrTy := by rw [hbT]; exact map_ne_badArrTy hI'
        have h1 : (a.ty != badArrTy) = true := by simp [hwa]
        have h2 : (b.ty != badArrTy) = true := by simp [hwb]
        simp only [h1, h2, Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        rw [veq_iff a.adflt b.adflt, hma.val, hmb.val, SmtValue.Map.injEq]
        have IH : ∀ k ∈ a.akeys ++ b.akeys,
            MVal.veq (a.aget k) (b.aget k) = true ↔ toVal (a.aget k) = toVal (b.aget k) :=
          fun k _ => veq_iff (a.aget k) (b.aget k)
        have hkA : ∀ k ∈ a.akeys ++ b.akeys, k.isAtom = true := fun k hk =>
          (List.mem_append.1 hk).elim (akeys_atoms ha hwa k) (akeys_atoms hb hwb k)
        constructor
        · rintro ⟨⟨hty, hd⟩, hk⟩
          rw [haT, hbT, SmtType.Map.injEq] at hty
          obtain ⟨rfl, rfl⟩ := hty
          apply LogosFacts.map_ext univ ma mb hma.canon hmb.canon (by rw [hma.leaf, hmb.leaf, hd])
          intro w
          rw [hma.lookup, hmb.lookup]
          by_cases hw : ∃ k ∈ a.akeys ++ b.akeys, toVal k = w
          · obtain ⟨k, hkm, rfl⟩ := hw
            rw [alookupV_aget ha hwa (hkA k hkm), alookupV_aget hb hwb (hkA k hkm)]
            exact (IH k hkm).1 (hk k hkm)
          · simp only [not_exists, not_and] at hw
            rw [alookupV_out ha (fun k hk => hw k (List.mem_append_left _ hk)),
              alookupV_out hb (fun k hk => hw k (List.mem_append_right _ hk)), hd]
        · intro hm
          subst hm
          have hty : I = I' ∧ U = U' := by
            have := hma.typed.symm.trans hmb.typed
            simpa using this
          obtain ⟨rfl, rfl⟩ := hty
          refine ⟨⟨by rw [haT, hbT], ?_⟩, fun k hkm => ?_⟩
          · have := hma.leaf.symm.trans hmb.leaf
            simpa using this
          · apply (IH k hkm).2
            rw [← alookupV_aget ha hwa (hkA k hkm), ← alookupV_aget hb hwb (hkA k hkm), ← hma.lookup, ← hmb.lookup]
    · -- one array, one not
      simp only [hboth, ↓reduceDIte, Bool.false_eq_true, false_iff]
      intro he
      by_cases ha : a.isArr = true
      · have hb : b.isArr = false := by simp_all
        obtain ⟨m, hm⟩ := toVal_arr_map a ha
        exact toVal_nonarr b hb m (he.symm.trans hm)
      · have ha' : a.isArr = false := by simpa using ha
        have hb : b.isArr = true := by simp_all
        obtain ⟨m, hm⟩ := toVal_arr_map b hb
        exact toVal_nonarr a ha' m (he.trans hm)
  · have hnA : (a.isArr || b.isArr) = false := by simpa using hA
    by_cases hab : (a.isSet || b.isSet) = true
    · rw [MVal.veq.eq_def]
      simp only [hnA, Bool.false_eq_true, ↓reduceDIte, hab, ↓reduceIte]
      by_cases hboth : (a.isSet && b.isSet) = true
      · simp only [hboth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have ha : a.isSet = true := by simp_all
        have hb : b.isSet = true := by simp_all
        rw [sort_success (set_invalid ha), sort_success (set_invalid hb),
          sort_compare (set_invalid ha) (set_invalid hb)]
        by_cases hwa : a.ty = .None <;> by_cases hwb : b.ty = .None
        · -- both ill typed: both `NotValue`
          have h1 := (toVal_set_none a hwa).resolve_right (by simp [ha])
          have h2 := (toVal_set_none b hwb).resolve_right (by simp [hb])
          simp [hwa, hwb, h1, h2]
        · rcases set_ty_shape b hb with ⟨U, hU⟩ | hU
          · obtain ⟨mb, hmb⟩ := (toVal_props b).2.2 U hb hU
            have h1 := (toVal_set_none a hwa).resolve_right (by simp [ha])
            simp [hwa, hwb, h1, hmb.val]
          · exact absurd hU hwb
        · rcases set_ty_shape a ha with ⟨T, hT⟩ | hT
          · obtain ⟨ma, hma⟩ := (toVal_props a).2.2 T ha hT
            have h2 := (toVal_set_none b hwb).resolve_right (by simp [hb])
            simp [hwa, hwb, h2, hma.val]
          · exact absurd hT hwa
        · rcases set_ty_shape a ha with ⟨T, hT⟩ | hT
          · rcases set_ty_shape b hb with ⟨U, hU⟩ | hU
            · obtain ⟨ma, hma⟩ := (toVal_props a).2.2 T ha hT
              obtain ⟨mb, hmb⟩ := (toVal_props b).2.2 U hb hU
              simp only [hT, hU, hma.val, hmb.val]
              simp only [show (T.Set != SmtType.None) = true from rfl, show (U.Set != SmtType.None) = true from rfl,
                Bool.and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, SmtType.Set.injEq, List.all_eq_true,
                List.any_eq_true, List.mem_attach, true_and, Subtype.forall, Subtype.exists, SmtValue.Set.injEq,
                forall_const]
              -- the elements, by `veq_iff` on them
              have IH1 : ∀ e ∈ a.elems, ∀ f ∈ b.elems, MVal.veq e f = true ↔ toVal e = toVal f :=
                fun e _ f _ => veq_iff e f
              have IH2 : ∀ f ∈ b.elems, ∀ e ∈ a.elems, MVal.veq f e = true ↔ toVal f = toVal e :=
                fun f _ e _ => veq_iff f e
              constructor
              · rintro ⟨⟨rfl, h1⟩, h2⟩
                apply LogosFacts.map_ext univ ma mb hma.canon hmb.canon (by rw [hma.leaf, hmb.leaf])
                refine (lookups_iff hma hmb).2 ⟨fun e he => ?_, fun f hf => ?_⟩
                · obtain ⟨f, hf, hv⟩ := h1 e he
                  exact ⟨f, hf, (IH1 e he f hf).1 hv⟩
                · obtain ⟨e, he, hv⟩ := h2 f hf
                  exact ⟨e, he, (IH2 f hf e he).1 hv⟩
              · intro hm
                subst hm
                have hTU : T = U := by
                  have := hma.typed.symm.trans hmb.typed
                  simpa using this
                subst hTU
                obtain ⟨h1, h2⟩ := (lookups_iff hma hmb).1 (fun _ => rfl)
                refine ⟨⟨rfl, fun e he => ?_⟩, fun f hf => ?_⟩
                · obtain ⟨f, hf, hv⟩ := h1 e he
                  exact ⟨f, hf, (IH1 e he f hf).2 hv⟩
                · obtain ⟨e, he, hv⟩ := h2 f hf
                  exact ⟨e, he, (IH2 f hf e he).2 hv⟩
            · exact absurd hU hwb
          · exact absurd hT hwa
      · -- one set, one not
        simp only [hboth, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro he
        by_cases ha : a.isSet = true
        · have hb : b.isSet = false := by simp_all
          obtain ⟨h1, h2⟩ := toVal_nonset_shape b hb
          rcases toVal_set_shape a ha with ⟨m, hm⟩ | hm
          · exact h1 m (he.symm.trans hm)
          · exact h2 (he.symm.trans hm)
        · have ha' : a.isSet = false := by simpa using ha
          have hb : b.isSet = true := by simp_all
          obtain ⟨h1, h2⟩ := toVal_nonset_shape a ha'
          rcases toVal_set_shape b hb with ⟨m, hm⟩ | hm
          · exact h1 m (he.trans hm)
          · exact h2 (he.trans hm)
    · have ha : a.isSet = false := by simp_all
      have hb : b.isSet = false := by simp_all
      cases a <;> cases b <;> simp [MVal.isSet, MVal.isArr] at ha hb hnA
      case dtc.dtc =>
        rw [MVal.veq.eq_def]
        simp [MVal.isArr, MVal.isSet, toVal, ← and_assoc, modelDatatype_inj]
      case fn.fn =>
        rw [MVal.veq.eq_def]
        simp [MVal.isArr, MVal.isSet, toVal, modelSort_inj]
      case app.app f x g y =>
        rw [MVal.veq.eq_def]
        simp only [MVal.isArr, Bool.or_self, Bool.false_eq_true, ↓reduceDIte, MVal.isSet, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        rw [veq_iff f g, veq_iff x y]
        simp [toVal]
      case str.str x y =>
        rw [MVal.veq.eq_def]
        simp only [MVal.isArr, Bool.or_self, Bool.false_eq_true, ↓reduceDIte, MVal.isSet, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, toVal,
          native_pack_string, SmtValue.Seq.injEq, pack_inj]
        constructor
        · intro h; rw [h]
        · intro h; exact List.map_injective_iff.2 (fun a b e => by cases e; rfl) h
      case re.re x y =>
        rw [MVal.veq.eq_def]
        simp only [MVal.isArr, Bool.or_self, Bool.false_eq_true, ↓reduceDIte, MVal.isSet, Bool.or_self, Bool.false_eq_true, ↓reduceIte, toVal, SmtValue.RegLan.injEq]
        exact TRe.ceq_iff x y
      case qempty.qempty =>
        rw [MVal.veq.eq_def]
        simp [MVal.isArr, MVal.isSet, toVal, element_inj, Subtype.ext_iff]
      case str.qempty w T =>
        rw [MVal.veq.eq_def]
        cases w <;> simp [MVal.isArr, MVal.isSet, toVal, native_pack_string, native_pack_seq,
          Ne.symm T.val.asTy_ne_char]
      case qempty.str T w =>
        rw [MVal.veq.eq_def]
        cases w <;> simp [MVal.isArr, MVal.isSet, toVal, native_pack_string, native_pack_seq, T.val.asTy_ne_char]
      case str.qcons w e s =>
        rw [MVal.veq.eq_def, toVal_qcons]
        cases w with
        | nil => simp [MVal.isArr, MVal.isSet, toVal, native_pack_string, native_pack_seq]
        | cons c w =>
          have := toVal_not_char e (MVal.clampChar c)
          simp [MVal.isArr, MVal.isSet, toVal, native_pack_string, native_pack_seq, Ne.symm this]
      case qcons.str e s w =>
        rw [MVal.veq.eq_def, toVal_qcons]
        cases w with
        | nil => simp [MVal.isArr, MVal.isSet, toVal, native_pack_string, native_pack_seq]
        | cons c w =>
          have := toVal_not_char e (MVal.clampChar c)
          simp [MVal.isArr, MVal.isSet, toVal, native_pack_string, native_pack_seq, this]
      case qempty.qcons T e s => rw [MVal.veq.eq_def, toVal_qcons]; simp [MVal.isArr, MVal.isSet, toVal]
      case qcons.qempty e s T => rw [MVal.veq.eq_def, toVal_qcons]; simp [MVal.isArr, MVal.isSet, toVal]
      case qcons.qcons e s f t =>
        rw [MVal.veq.eq_def, toVal_qcons, toVal_qcons]
        simp only [MVal.isArr, Bool.or_self, Bool.false_eq_true, ↓reduceDIte, MVal.isSet, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, SmtValue.Seq.injEq,
          SmtSeq.cons.injEq]
        rw [veq_iff e f]
        refine and_congr Iff.rfl ?_
        by_cases hs : s.isSeqV = true <;> by_cases ht : t.isSeqV = true
        · simp only [hs, ht, ↓reduceIte, Bool.true_and]
          rw [veq_iff s t, toVal_tail hs, toVal_tail ht, SmtValue.Seq.injEq]
        · have h : tailSeq t = .empty .None := by simp [tailSeq, ht]
          simp [hs, ht, h, tailSeq_ne_none hs]
        · have h : tailSeq s = .empty .None := by simp [tailSeq, hs]
          simp [hs, ht, h, Ne.symm (tailSeq_ne_none ht)]
        · simp [hs, ht, tailSeq]
      all_goals first
        | (rw [MVal.veq.eq_def, toVal_qcons]; simp [MVal.isArr, MVal.isSet, toVal])
        | (rw [MVal.veq.eq_def]; simp [MVal.isArr, MVal.isSet, toVal])
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := MVal.sizeOf_adflt_lt ha; have := MVal.sizeOf_adflt_lt hb; omega)
    | (have := MVal.sizeOf_aget_lt k ha; have := MVal.sizeOf_aget_lt k hb; omega)
    | (have := MVal.sizeOf_lt_of_mem_elems ‹_ ∈ a.elems›; have := MVal.sizeOf_lt_of_mem_elems ‹_ ∈ b.elems›; omega)
    | omega

/-! ### Sets -/

omit [LogosFacts] in
private theorem set_sort {s : MVal} {T : SmtType} (hs : s.isSet = true) (ht : s.ty = .Set T) :
    ∃ E : ModelElement, s.sort? = some (.set E.val) ∧ E.val.asTy = T := by
  cases s <;> simp [MVal.isSet] at hs
  · rename_i E
    exact ⟨E, rfl, SmtType.Set.inj ht⟩
  · rename_i e s
    cases h : (MVal.sins e s).sort? with
    | none =>
      rw [(set_invalid (s := .sins e s) rfl).mp h] at ht
      contradiction
    | some t =>
      obtain ⟨E, rfl, _⟩ := sins_sort h
      obtain ⟨hv, he⟩ := sort_sound h
      exact ⟨⟨E, hv⟩, rfl, SmtType.Set.inj (he.symm.trans ht)⟩

omit [LogosFacts] in
private theorem elems_sort : ∀ {v : MVal} {T : TypeNode}, v.isSet = true →
    v.sort? = some (.set T) → ∀ e ∈ v.elems, e.sort? = some T
  | .sempty _, _, _, _, e, he => by simp [MVal.elems] at he
  | .sins a s, T, _, h, e, he => by
    obtain ⟨U, hu, hs, hsT, haT⟩ := sins_sort h
    cases hu
    simp only [MVal.elems, List.mem_cons] at he
    rcases he with rfl | he
    · exact haT
    · exact elems_sort hs hsT e he

omit [LogosFacts] in
/-- The elements of a well-typed set have its element type. -/
theorem elems_ty {v : MVal} {T : SmtType} (hs : v.isSet = true) (ht : v.ty = .Set T)
    (e : MVal) (he : e ∈ v.elems) : e.ty = T := by
  obtain ⟨E, hE, rfl⟩ := set_sort hs ht
  exact (sort_sound (elems_sort hs hE e he)).2

omit [LogosFacts] in
private theorem insert_sort {e s : MVal} {T : TypeNode} (hs : s.isSet = true)
    (ht : s.sort? = some (.set T)) (he : e.sort? = some T) :
    (MVal.sins e s).sort? = some (.set T) := by
  unfold MVal.sort? at *
  rw [MVal.sortWith, ht]
  simp [hs, he]

omit [LogosFacts] in
theorem insAll_props {s : MVal} {T : TypeNode} (hs : s.isSet = true) (hT : s.sort? = some (.set T)) :
    ∀ (es : List MVal), (∀ e ∈ es, e.sort? = some T) →
      (s.insAll es).isSet = true ∧ (s.insAll es).sort? = some (.set T) ∧ (s.insAll es).elems = es ++ s.elems
  | [], _ => by simpa [MVal.insAll] using ⟨hs, hT⟩
  | e :: es, h => by
    obtain ⟨h1, h2, h3⟩ := insAll_props hs hT es (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨rfl, insert_sort h1 h2 (h e (List.mem_cons_self ..)),
      by show (MVal.sins e (s.insAll es)).elems = _; simp [MVal.elems, h3]⟩

/-- `__smtx_set_op_rec` keeps the default leaf of its accumulator. -/
theorem set_op_rec_leaf (b : native_Bool) : ∀ (m1 m2 acc : SmtMap),
    mapLeaf (__smtx_set_op_rec b m1 m2 acc) = mapLeaf acc
  | SmtMap.default _ _, _, _ => by simp [__smtx_set_op_rec]
  | SmtMap.cons e _ m1, m2, acc => by
    simp only [__smtx_set_op_rec]
    rw [set_op_rec_leaf b m1 m2]
    unfold native_ite
    split <;> simp [LogosFacts.map_update_leaf]

/-- The map of a canonical set value. -/
theorem canon_of_value {m : SmtMap} (h : __smtx_value_canonical univ (.Set m) = true) :
    __smtx_map_canonical univ m = true := by
  simp [__smtx_value_canonical, native_and] at h; exact h.1

/-- **A Logos set operation, on maps of sets, has the map of a set** with the
expected lookups. -/
theorem set_result {r : MVal} {T : SmtType} {m : SmtMap} (hr : SetMap r T m) {m' : SmtMap}
    (hc : __smtx_map_canonical univ m' = true) (hl : mapLeaf m' = .default T (.Boolean false))
    (hk : ∀ v, __smtx_map_lookup m' v = __smtx_map_lookup m v) : SmtValue.Set m' = toVal r := by
  rw [hr.val, LogosFacts.map_ext univ m' m hc hr.canon (by rw [hl, hr.leaf]) hk]

omit [LogosFacts] in
private theorem MVal.elementSort_eq (v : MVal) :
    v.elementSort? = v.sort?.bind ModelElement.of? := by
  unfold MVal.elementSort?
  split
  · rename_i t ht
    simp only [ht, Option.bind_some, ModelElement.of?, sort_valid ht, Bool.and_true]
  · rename_i ht; rw [ht]; rfl

omit [LogosFacts] in
private theorem element_of {T : TypeNode} {E : ModelElement} (h : ModelElement.of? T = some E) :
    E.val = T := by
  unfold ModelElement.of? at h
  split at h <;> cases h
  rfl

theorem singleton_sound {x r : MVal} (h : Model.singleton x = some r) :
    __smtx_model_eval_set_singleton (toVal x) = toVal r := by
  simp only [Model.singleton, MVal.elementSort_eq, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨E, ⟨T, ht, he⟩, rfl⟩ := h
  obtain rfl := element_of he
  have hv := insert_sort (s := .sempty E) rfl rfl ht
  have hv' := (sort_sound hv).2
  simp [toVal, hv', __smtx_model_eval_set_singleton, upd, __smtx_map_update_aux,
    __smtx_map_update_aux_no_default, __smtx_map_get_default, native_ite, native_veq,
    typeof_toVal, (sort_sound ht).2, TypeNode.asTy]

theorem setOp_sound {a b r : MVal} {f : ModelElement → Option MVal} (h : Model.combine.setOp a b f = some r)
    {op : SmtValue → SmtValue → SmtValue}
    (hop : ∀ T : ModelElement, ∀ ma mb, a.isSet = true → b.isSet = true →
      a.sort? = some (.set T.val) → b.sort? = some (.set T.val) →
      SetMap a T.val.asTy ma → SetMap b T.val.asTy mb → ∀ r', f T = some r' → op (.Set ma) (.Set mb) = toVal r') :
    op (toVal a) (toVal b) = toVal r := by
  unfold Model.combine.setOp at h
  split at h
  · rename_i T U hT hU
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨ha, hb⟩, rfl⟩ := hc
      obtain ⟨ma, hma⟩ := (toVal_props a).2.2 T.asTy ha (sort_sound hT).2
      obtain ⟨mb, hmb⟩ := (toVal_props b).2.2 T.asTy hb (sort_sound hU).2
      rw [hma.val, hmb.val]
      exact hop ⟨T, MVal.sort_valid hT⟩ ma mb ha hb hT hU hma hmb r h
    · cases h
  · cases h

theorem union_sound {a b r : MVal} (h : Model.combine.setOp a b (fun _ => some (b.insAll a.elems)) = some r) :
    __smtx_model_eval_set_union (toVal a) (toVal b) = toVal r := by
  refine setOp_sound h (fun T ma mb ha hb hT hU hma hmb r' hr' => ?_)
  cases hr'
  obtain ⟨hi, hty, hel⟩ := insAll_props hb hU a.elems (elems_sort ha hT)
  obtain ⟨mr, hmr⟩ := (toVal_props _).2.2 T.val.asTy hi (sort_sound hty).2
  have hcan := LogosFacts.set_union_canonical univ _ _ (set_canonical_of hma.canon hma.dflt)
    (set_canonical_of hmb.canon hmb.dflt)
  simp only [__smtx_model_eval_set_union, __smtx_set_union] at hcan ⊢
  refine set_result hmr (canon_of_value hcan) (by rw [set_op_rec_leaf, hmb.leaf]) (fun v => ?_)
  rw [LogosFacts.set_union_lookup univ ma mb T.val.asTy v hma.typed hmb.typed hma.canon hmb.canon hma.dflt,
    hma.lookup, hmb.lookup, hmr.lookup, hel]
  by_cases h1 : ∃ e ∈ a.elems, toVal e = v <;> simp [native_ite, native_veq, h1, List.mem_append, or_and_right,
    exists_or]

/-- For Logos, inserting a value is union with a singleton. The native
evaluation can check the final set directly. -/
private theorem insert_sound {x s r : MVal}
    (h : (if (MVal.sins x s).sort?.isSome then some (MVal.sins x s) else none) = some r) :
    __smtx_model_eval_set_union (__smtx_model_eval_set_singleton (toVal x)) (toVal s) = toVal r := by
  split at h
  · rename_i hw
    cases h
    obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨T, rfl, hs, hT, hx⟩ := sins_sort ht
    let E : ModelElement := ⟨T, MVal.sort_valid hT⟩
    have he : (T.componentKind && T.valid) = true := E.property
    have hone : Model.singleton x = some (.sins x (.sempty E)) := by
      simp [Model.singleton, MVal.elementSort_eq, hx, ModelElement.of?, he, E]
    rw [singleton_sound hone]
    apply union_sound
    have ht' := insert_sort (s := .sempty E) rfl rfl (T := T) hx
    unfold Model.combine.setOp
    split
    · rename_i A B ha hb
      rw [ht'] at ha
      rw [hT] at hb
      cases ha
      cases hb
      rw [ite_eq_left (by rw [hs, beq_self_eq_true]; rfl)]
      rfl
    · grind
  · cases h

theorem any_veq_iff (e : MVal) (l : List MVal) :
    l.any (e.veq ·) = true ↔ ∃ f ∈ l, toVal f = toVal e := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, hv⟩; exact ⟨f, hf, ((veq_iff e f).1 hv).symm⟩
  · rintro ⟨f, hf, hfe⟩; exact ⟨f, hf, (veq_iff e f).2 hfe.symm⟩

/-- An intersection or a difference: the elements of `a` kept by `keep`
(whether they are in `b`), into the empty set. -/
theorem filter_sound {a b r : MVal} {T : ModelElement} (keep : Bool → Bool)
    (ha : a.isSet = true) (hT : a.sort? = some (.set T.val))
    (hr : (MVal.sempty T).insAll (a.elems.filter fun e => keep (b.elems.any (e.veq ·))) = r)
    {m' : SmtMap} (hc : __smtx_map_canonical univ m' = true) (hl : mapLeaf m' = .default T.val.asTy (.Boolean false))
    (hk : ∀ v, __smtx_map_lookup m' v =
      .Boolean (decide ((∃ e ∈ a.elems, toVal e = v) ∧ keep (decide (∃ f ∈ b.elems, toVal f = v)) = true))) :
    SmtValue.Set m' = toVal r := by
  subst hr
  have hes : ∀ e ∈ a.elems.filter (fun e => keep (b.elems.any (e.veq ·))), e.sort? = some T.val :=
    fun e he => elems_sort ha hT e (List.mem_of_mem_filter he)
  obtain ⟨hi, hty, hel⟩ := insAll_props (s := .sempty T) rfl rfl _ hes
  obtain ⟨mr, hmr⟩ := (toVal_props _).2.2 T.val.asTy hi (sort_sound hty).2
  refine set_result hmr hc hl (fun v => ?_)
  rw [hk, hmr.lookup, hel]
  congr 1
  rw [decide_eq_decide]
  simp only [MVal.elems, List.append_nil, List.mem_filter]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hkp⟩
    refine ⟨e, ⟨he, ?_⟩, rfl⟩
    have : b.elems.any (e.veq ·) = decide (∃ f ∈ b.elems, toVal f = toVal e) := by
      rw [Bool.eq_iff_iff, any_veq_iff, decide_eq_true_eq]
    rw [this]; exact hkp
  · rintro ⟨e, ⟨he, hkp⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ?_⟩
    have : b.elems.any (e.veq ·) = decide (∃ f ∈ b.elems, toVal f = toVal e) := by
      rw [Bool.eq_iff_iff, any_veq_iff, decide_eq_true_eq]
    rw [← this]; exact hkp

theorem inter_sound {a b r : MVal}
    (h : Model.combine.setOp a b
      (fun T => some ((MVal.sempty T).insAll (a.elems.filter fun e => b.elems.any (e.veq ·)))) = some r) :
    __smtx_model_eval_set_inter (toVal a) (toVal b) = toVal r := by
  refine setOp_sound h (fun T ma mb ha _ hT _ hma hmb r' hr' => ?_)
  have hcan := LogosFacts.set_inter_canonical univ _ _ (set_canonical_of hma.canon hma.dflt)
    (set_canonical_of hmb.canon hmb.dflt)
  simp only [__smtx_model_eval_set_inter, __smtx_set_inter] at hcan ⊢
  refine filter_sound id ha hT (Option.some.inj hr') (canon_of_value hcan)
    (by rw [set_op_rec_leaf, hma.typed]; rfl) (fun v => ?_)
  rw [LogosFacts.set_inter_lookup univ ma mb T.val.asTy v hma.typed hmb.typed hma.canon hma.dflt, hma.lookup, hmb.lookup]
  by_cases h1 : ∃ e ∈ a.elems, toVal e = v <;> by_cases h2 : ∃ f ∈ b.elems, toVal f = v <;>
    simp [native_ite, native_veq, native_and, h1, h2]

theorem minus_sound {a b r : MVal}
    (h : Model.combine.setOp a b
      (fun T => some ((MVal.sempty T).insAll (a.elems.filter fun e => !b.elems.any (e.veq ·)))) = some r) :
    __smtx_model_eval_set_minus (toVal a) (toVal b) = toVal r := by
  refine setOp_sound h (fun T ma mb ha _ hT _ hma hmb r' hr' => ?_)
  have hcan := LogosFacts.set_minus_canonical univ _ _ (set_canonical_of hma.canon hma.dflt)
    (set_canonical_of hmb.canon hmb.dflt)
  simp only [__smtx_model_eval_set_minus, __smtx_set_minus] at hcan ⊢
  refine filter_sound (! ·) ha hT (Option.some.inj hr') (canon_of_value hcan)
    (by rw [set_op_rec_leaf, hma.typed]; rfl) (fun v => ?_)
  rw [LogosFacts.set_minus_lookup univ ma mb T.val.asTy v hma.typed hmb.typed hma.canon hma.dflt, hma.lookup, hmb.lookup]
  by_cases h1 : ∃ e ∈ a.elems, toVal e = v <;> by_cases h2 : ∃ f ∈ b.elems, toVal f = v <;>
    simp [native_ite, native_veq, native_and, native_not, h1, h2]

theorem member_sound {x s r : MVal}
    (h : (match s.sort? with
      | some (.set _) => if s.isSet then some (MVal.bool (s.elems.any (x.veq ·))) else none
      | _ => none) = some r) :
    __smtx_model_eval_set_member (toVal x) (toVal s) = toVal r := by
  split at h
  · rename_i T hT
    split at h
    · rename_i hs
      cases h
      obtain ⟨m, hm⟩ := (toVal_props s).2.2 T.asTy hs (sort_sound hT).2
      simp only [__smtx_model_eval_set_member, __smtx_map_select, hm.val, hm.lookup, toVal]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq, any_veq_iff]
    · cases h
  · cases h

omit [LogosFacts] in
private theorem canonicalDefault_sound {t : TypeNode} {v : MVal} (h : canonicalDefault? t = some v) :
    toVal v = __smtx_type_default t.asTy := by
  simp only [canonicalDefault?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, _, h⟩ := h
  split at h
  · cases h
    rename_i hc
    obtain ⟨hd, ht⟩ := Bool.and_eq_true_iff.mp hc
    have hv := (sort_sound (beq_iff_eq.mp ht)).2
    rw [← hv]
    exact (isTypeDefault_toVal hd (by rw [hv]; exact t.asTy_ne) (by rw [hv]; exact asTy_ne_bad _)).1
  · cases h

/-- The choice from the empty set is the default of the sort of its elements. -/
theorem choose_empty_sound (N : SmtModel) {s r : MVal} {T : TypeNode} (hs : s.isSet = true)
    (hel : s.elems = []) (hT : s.ty = .Set T.asTy) (h : canonicalDefault? T = some r) :
    __smtx_map_diff N (toVal s) (.Set (SmtMap.default T.asTy (.Boolean false))) = toVal r := by
  obtain ⟨m, hm⟩ := (toVal_props s).2.2 T.asTy hs hT
  have hlk : ∀ i, __smtx_map_lookup m i = .Boolean false := by
    intro i
    rw [hm.lookup]
    simp [hel]
  have hex : ¬ ∃ i : SmtValue, __smtx_typeof_value i = T.asTy ∧ __smtx_value_canonical N.usortDom i = true ∧
      native_veq (__smtx_map_lookup m i)
        (__smtx_map_lookup (SmtMap.default T.asTy (.Boolean false)) i) = false := by
    rintro ⟨i, -, -, hi⟩
    simp [hlk, __smtx_map_lookup, native_veq] at hi
  rw [hm.val]
  simp only [__smtx_map_diff, hm.typed, __smtx_typeof_map_value, __smtx_typeof_value]
  simp only [native_Teq, native_and, native_ite, decide_true, Bool.and_self, ite_true]
  rw [dite_eq_right hex]
  exact (canonicalDefault_sound h).symm

/-- **The element of a singleton set** is what `set.choose` gives in any model. -/
theorem choose_sound (N : SmtModel) {s r : MVal} {T : SmtType} (hs : s.isSet = true)
    {e : MVal} {es : List MVal} (hel : s.elems = e :: es) (hp : e.isPrim = true)
    (hes : es.all (e.veq ·) = true) (hT : s.ty = .Set T) (heT : e.ty = T) (hr : e = r) :
    __smtx_map_diff N (toVal s) (.Set (SmtMap.default T (.Boolean false))) = toVal r := by
  subst hr
  obtain ⟨m, hm⟩ := (toVal_props s).2.2 T hs hT
  have hall : ∀ f ∈ s.elems, toVal f = toVal e := by
    intro f hf
    rw [hel, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rfl
    · exact ((veq_iff e f).1 (List.all_eq_true.1 hes f hf)).symm
  have hlk : ∀ i, __smtx_map_lookup m i = .Boolean (decide (toVal e = i)) := by
    intro i
    rw [hm.lookup]
    congr 1
    rw [decide_eq_decide]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact (hall f hf).symm
    · rintro rfl; exact ⟨e, by rw [hel]; exact List.mem_cons_self .., rfl⟩
  have hcan : __smtx_value_canonical N.usortDom (toVal e) = true := by
    cases e with
    | bv w v hv =>
      have h : (v : Int) % (2 : Int) ^ w = (v : Int) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hv)
      simp [toVal, __smtx_value_canonical, native_ite, native_zleq, native_zeq,
        native_mod_total, native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega, h]
    | str w => exact pack_chars_canonical N.usortDom _ (clamp_all w)
    | _ => simp_all [MVal.isPrim, toVal, __smtx_value_canonical]
  have hex : ∃ i : SmtValue, __smtx_typeof_value i = T ∧ __smtx_value_canonical N.usortDom i = true ∧
      native_veq (__smtx_map_lookup m i) (__smtx_map_lookup (SmtMap.default T (.Boolean false)) i) = false :=
    ⟨toVal e, by rw [(toVal_props e).1, heT], hcan, by simp [hlk, __smtx_map_lookup, native_veq]⟩
  rw [hm.val]
  simp only [__smtx_map_diff, hm.typed, __smtx_typeof_map_value, __smtx_typeof_value]
  simp only [native_Teq, native_and, native_ite, decide_true, Bool.and_self, ite_true]
  rw [dite_eq_left hex]
  have h3 := (Classical.choose_spec hex).2.2
  rw [hlk] at h3
  by_cases h4 : toVal e = Classical.choose hex
  · exact h4.symm
  · rw [decide_eq_false h4] at h3
    simp [__smtx_map_lookup, native_veq] at h3

private theorem singleton_eq (s : MVal) {T : SmtType} (hs : s.isSet = true) (hT : s.ty = .Set T)
    {v : SmtValue} (h : toVal s = __smtx_model_eval_set_singleton v) :
    ∀ i, (∃ e ∈ s.elems, toVal e = i) ↔ v = i := by
  obtain ⟨m, hm⟩ := (toVal_props s).2.2 T hs hT
  rw [hm.val, __smtx_model_eval_set_singleton, SmtValue.Set.injEq] at h
  intro i
  have hl := hm.lookup i
  rw [h] at hl
  simpa [__smtx_map_lookup, native_ite, native_veq] using congrArg (· = SmtValue.Boolean true) hl.symm

theorem isSingleton_sound (N : SmtModel) {s r : MVal} {T : SmtType}
    (hs : s.isSet = true) (hT : s.ty = .Set T)
    (h : (match s.elems with
      | [] => some (MVal.bool false)
      | e :: es =>
        let one := es.all (e.veq ·)
        if one && !e.isPrim then none else some (MVal.bool one)) = some r) :
    __smtx_model_eval_eq (toVal s) (__smtx_model_eval_set_singleton
      (__smtx_map_diff N (toVal s) (.Set (.default T (.Boolean false))))) = toVal r := by
  generalize hd : __smtx_map_diff N (toVal s) (.Set (.default T (.Boolean false))) = d
  have heq : __smtx_model_eval_eq (toVal s) (__smtx_model_eval_set_singleton d) =
      .Boolean (native_veq (toVal s) (__smtx_model_eval_set_singleton d)) := by
    obtain ⟨m, hm⟩ := (toVal_props s).2.2 T hs hT
    rw [hm.val]; rfl
  rw [heq]
  cases hel : s.elems with
  | nil =>
    simp only [hel, Option.some.injEq] at h
    subst r
    have hn : toVal s ≠ __smtx_model_eval_set_singleton d := by
      intro hsd
      have hm := (singleton_eq s hs hT hsd d).2 rfl
      simp [hel] at hm
    simp [native_veq, hn, toVal]
  | cons e es =>
    by_cases hu : es.all (e.veq ·) = true
    · have hp : e.isPrim = true := by
        by_contra hn
        simp [hel, hu, Bool.eq_false_iff.2 hn] at h
      simp only [hel, hu, hp, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst r
      have heT := elems_ty hs hT e (by simp [hel])
      rw [choose_sound N hs hel hp hu hT heT rfl] at hd
      obtain ⟨m, hm⟩ := (toVal_props s).2.2 T hs hT
      obtain ⟨E, hE, heq⟩ := set_sort hs hT
      have hev := elems_sort hs hE e (by simp [hel])
      have hei : (MVal.sins e (.sempty E)).isSet = true := rfl
      have het : (MVal.sins e (.sempty E)).ty = .Set T := by
        rw [← heq]
        exact (sort_sound (insert_sort (s := .sempty E) rfl rfl hev)).2
      obtain ⟨me, hme⟩ := (toVal_props _).2.2 T hei het
      have hse : toVal s = toVal (.sins e (.sempty E)) := by
        refine hm.val.trans (set_result hme hm.canon hm.leaf (fun i => ?_))
        rw [hm.lookup, hme.lookup]
        congr 1
        rw [decide_eq_decide]
        simp only [hel, MVal.elems, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨f, rfl | hf, rfl⟩
          · exact ⟨f, rfl, rfl⟩
          · exact ⟨e, rfl, (veq_iff e f).1 (List.all_eq_true.1 hu f hf)⟩
        · rintro ⟨f, rfl, h⟩; exact ⟨f, Or.inl rfl, h⟩
      have hone : Model.singleton e = some (.sins e (.sempty E)) := by
        simp [Model.singleton, MVal.elementSort_eq, hev, ModelElement.of?, E.property]
      rw [← hd, singleton_sound hone, hse]
      simp [native_veq, toVal]
    · simp only [hel, Bool.eq_false_iff.2 hu, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst r
      have hn : toVal s ≠ __smtx_model_eval_set_singleton d := by
        intro hsd
        apply hu
        apply List.all_eq_true.2
        intro f hf
        apply (veq_iff e f).2
        have he := (singleton_eq s hs hT hsd (toVal e)).1 ⟨e, by simp [hel], rfl⟩
        have hf' := (singleton_eq s hs hT hsd (toVal f)).1 ⟨f, by simp [hel, hf], rfl⟩
        exact he.symm.trans hf'
      simp [native_veq, hn, toVal]

private theorem eval_set_is_singleton (N : SmtModel) {t : SmtTerm} {s r : MVal} {T : SmtType}
    (hev : __smtx_model_eval N t = toVal s) (ht : __smtx_typeof t = .Set T)
    (hs : s.isSet = true) (hT : s.ty = .Set T)
    (h : (match s.elems with
      | [] => some (MVal.bool false)
      | e :: es =>
        let one := es.all (e.veq ·)
        if one && !e.isPrim then none else some (MVal.bool one)) = some r) :
    __smtx_model_eval N (.eq t (.set_singleton (.map_diff t
      (.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof t)))))) = toVal r := by
  rw [ht, __eo_to_smt_set_elem_type]
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [show ∀ a, __smtx_model_eval N (.set_singleton a) =
    __smtx_model_eval_set_singleton (__smtx_model_eval N a) by intro a; rw [__smtx_model_eval.eq_def]]
  rw [show ∀ a b, __smtx_model_eval N (.map_diff a b) =
    __smtx_map_diff N (__smtx_model_eval N a) (__smtx_model_eval N b) by intro a b; rw [__smtx_model_eval.eq_def]]
  rw [show __smtx_model_eval N (.set_empty T) = .Set (.default T (.Boolean false)) by
    rw [__smtx_model_eval.eq_def]]
  rw [hev]
  exact isSingleton_sound N hs hT h

/-- Only an ill-typed set is `NotValue`. -/
theorem toVal_ne_notValue (v : MVal) (h : v.notValue = false) : toVal v ≠ .NotValue := by
  by_cases hs : v.isSet = true
  · have hT : v.ty ≠ .None := by simpa [MVal.notValue, hs, ← set_invalid hs, Option.isSome_iff_ne_none] using h
    rcases set_ty_shape v hs with ⟨T, hT'⟩ | hT'
    · obtain ⟨m, hm⟩ := (toVal_props v).2.2 T hs hT'
      rw [hm.val]; simp
    · exact absurd hT' hT
  · exact (toVal_nonset_shape v (by simpa using hs)).2

theorem eval_eq_of_not_reglan (v w : SmtValue) (h : ∀ r, v ≠ .RegLan r) :
    __smtx_model_eval_eq v w = SmtValue.Boolean (native_veq v w) := by
  cases v <;> simp_all [__smtx_model_eval_eq]

theorem eval_eq_toVal (a b : MVal) (ha : a.isRe = false) :
    __smtx_model_eval_eq (toVal a) (toVal b) = SmtValue.Boolean (a.veq b) := by
  rw [eval_eq_of_not_reglan _ _ (toVal_not_reglan a ha)]
  congr 1
  by_cases h : a.veq b = true
  · simp [native_veq, (veq_iff a b).1 h, h]
  · have : toVal a ≠ toVal b := fun e => h ((veq_iff a b).2 e)
    simp [native_veq, this, h]

/-- Each node has the value of its value in the model. -/
abbrev ValsIn (N : SmtModel) (l : List Node) (vs : List MVal) : Prop :=
  List.Forall₂ (fun c v => __smtx_model_eval N c.toSmt = toVal v) l vs

abbrev Vals (M : Model) (env : Model.Env) (l : List Node) (vs : List MVal) : Prop := ValsIn (toSmtModelE M env) l vs

omit [LogosFacts] in
theorem vals_map {N : SmtModel} : ∀ {l : List Node} {vs : List MVal}, ValsIn N l vs →
    List.Forall₂ (fun x v => __smtx_model_eval N (__eo_to_smt x) = toVal v) (l.map Node.toEo) vs
  | _, _, .nil => .nil
  | _, _, .cons h hr => .cons h (vals_map hr)

omit [LogosFacts] in
theorem eval_andChain_vals (N : SmtModel) : ∀ (xs : List Term) (vs : List MVal) (bs : List Bool),
    List.Forall₂ (fun x v => __smtx_model_eval N (__eo_to_smt x) = toVal v) xs vs →
    Model.bools vs = some bs →
    __smtx_model_eval N (__eo_to_smt (andChain xs)) = SmtValue.Boolean (bs.all id)
  | [], [], bs, .nil, h => by
    simp only [Model.bools, Option.some.injEq] at h; subst h
    exact eval_true _
  | x :: xs, v :: vs, bs, .cons hx hr, h => by
    cases v with
    | bool b =>
      simp only [Model.bools] at h
      obtain ⟨bs', hb', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [toSmt_andChain_cons, eval_and, hx, eval_andChain_vals N xs vs bs' hr hb']
      simp [toVal, __smtx_model_eval_and, native_and]
    | _ => simp [Model.bools] at h

omit [LogosFacts] in
theorem eval_orChain_vals (N : SmtModel) : ∀ (xs : List Term) (vs : List MVal) (bs : List Bool),
    List.Forall₂ (fun x v => __smtx_model_eval N (__eo_to_smt x) = toVal v) xs vs →
    Model.bools vs = some bs →
    __smtx_model_eval N (__eo_to_smt (orChain xs)) = SmtValue.Boolean (bs.any id)
  | [], [], bs, .nil, h => by
    simp only [Model.bools, Option.some.injEq] at h; subst h
    exact eval_false _
  | x :: xs, v :: vs, bs, .cons hx hr, h => by
    cases v with
    | bool b =>
      simp only [Model.bools] at h
      obtain ⟨bs', hb', rfl⟩ := Option.map_eq_some_iff.1 h
      rw [toSmt_orChain_cons, eval_or, hx, eval_orChain_vals N xs vs bs' hr hb']
      simp [toVal, __smtx_model_eval_or, native_or]
    | _ => simp [Model.bools] at h

/-! ### Arithmetic -/

omit [LogosFacts] in
theorem plusV_sound {a b r : MVal} (h : Model.plusV a b = some r) :
    __smtx_model_eval_plus (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.plusV, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [toVal, __smtx_model_eval_plus, native_zplus, native_rplus]

omit [LogosFacts] in
theorem multV_sound {a b r : MVal} (h : Model.multV a b = some r) :
    __smtx_model_eval_mult (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.multV, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [toVal, __smtx_model_eval_mult, native_zmult, native_rmult]

omit [LogosFacts] in
theorem subV_sound {a b r : MVal} (h : Model.subV a b = some r) :
    __smtx_model_eval__ (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.subV, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [toVal, __smtx_model_eval__, native_zplus, native_zneg, native_rplus, native_rneg]

omit [LogosFacts] in
theorem divV_sound (N : SmtModel) {a b r : MVal} (h : Model.divV a b = some r) :
    (__smtx_model_eval_ite
      (__smtx_model_eval_eq (__smtx_to_real_coerce (toVal b)) (SmtValue.Real (native_mk_real 0 1)))
      (__smtx_model_eval_apply N (native_model_lookup N native_qdiv_by_zero_id
        (SmtType.FunType SmtType.Real SmtType.Real)) (__smtx_to_real_coerce (toVal a)))
      (__smtx_model_eval_qdiv_total (__smtx_to_real_coerce (toVal a)) (__smtx_to_real_coerce (toVal b)))) =
    toVal r := by
  cases a <;> cases b <;> simp only [Model.divV, reduceCtorEq] at h
  rename_i qa qb
  split at h
  · cases h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst h
    have hb' : (qb : ℝ) ≠ 0 := by exact_mod_cast (by simpa using hb)
    simp [toVal, __smtx_to_real_coerce, __smtx_model_eval_eq, native_veq, native_mk_real, hb',
      __smtx_model_eval_ite, __smtx_model_eval_qdiv_total, native_rdiv_total]

omit [LogosFacts] in
theorem negV_sound {a r : MVal} (h : Model.negV a = some r) :
    __smtx_model_eval_uneg (toVal a) = toVal r := by
  cases a <;> simp only [Model.negV, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [toVal, __smtx_model_eval_uneg, native_zneg, native_rneg]

omit [LogosFacts] in
/-- Mathlib's floor of a rational is `Rat.floor`. -/
theorem floor_eq_rat_floor (q : ℚ) : ⌊q⌋ = q.floor := by
  rw [Rat.floor_def']; exact (Rat.floor_def q).symm

/-- The floor of a rational is it, as a real, exactly when it is an integer. -/
theorem floor_cast_eq_iff (q : ℚ) : (((⌊q⌋ : ℤ) : ℝ) = (q : ℝ)) ↔ q.den = 1 := by
  rw [show (((⌊q⌋ : ℤ) : ℝ)) = (((⌊q⌋ : ℤ) : ℚ) : ℝ) by push_cast; rfl, Rat.cast_inj]
  constructor
  · intro h; rw [← h]; exact Rat.den_intCast _
  · intro h
    have : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).1 h
    rw [← this, Int.floor_intCast]

/-- Logos's `is_int` of a rational: whether it is an integer. -/
theorem isInt_eval (q : Rat) :
    __smtx_model_eval_is_int (toVal (.rat q)) = toVal (.bool (q.den == 1)) := by
  simp only [toVal, __smtx_model_eval_is_int, __smtx_model_eval_to_int, __smtx_model_eval_to_real,
    native_real_to_int, native_int_to_real, Rat.floor_cast, __smtx_model_eval_eq, native_veq]
  congr 1
  rw [show ((q.den == 1) = decide (q.den = 1)) from rfl]
  exact decide_eq_decide.2 (by rw [SmtValue.Real.injEq]; exact floor_cast_eq_iff q)

theorem absV_sound {a r : MVal} (h : Model.absV a = some r) :
    __smtx_model_eval_abs (toVal a) = toVal r := by
  cases a <;> simp only [Model.absV, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · simp [toVal, __smtx_model_eval_abs, native_zabs]
  · rename_i q
    simp only [toVal, __smtx_model_eval_abs, native_rabs, SmtValue.Real.injEq]
    split
    · rename_i hq; rw [abs_of_neg (by exact_mod_cast hq)]; push_cast; rfl
    · rename_i hq; rw [abs_of_nonneg (by exact_mod_cast not_lt.1 hq)]

omit [LogosFacts] in
theorem ltV_sound {a b r : MVal} (h : Model.ltV a b = some r) :
    __smtx_model_eval_lt (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.ltV, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [toVal, __smtx_model_eval_lt, native_zlt, native_rlt]

omit [LogosFacts] in
theorem leqV_sound {a b r : MVal} (h : Model.leqV a b = some r) :
    __smtx_model_eval_leq (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.leqV, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp [toVal, __smtx_model_eval_leq, native_zleq, native_rleq]

omit [LogosFacts] in
/-- A right-associated chain of `op` evaluates as `chainV` computes it. -/
theorem eval_opChain (N : SmtModel) (op : UserOp) (f : MVal → MVal → Option MVal)
    (sm : SmtTerm → SmtTerm → SmtTerm) (fe : SmtValue → SmtValue → SmtValue)
    (htr : ∀ x y, __eo_to_smt (eoApp2 op x y) = sm (__eo_to_smt x) (__eo_to_smt y))
    (hev : ∀ x y, __smtx_model_eval N (sm x y) = fe (__smtx_model_eval N x) (__smtx_model_eval N y))
    (hf : ∀ a b r, f a b = some r → fe (toVal a) (toVal b) = toVal r)
    (nil : Term) (nv : MVal) (hnil : __smtx_model_eval N (__eo_to_smt nil) = toVal nv) :
    ∀ (xs : List Term) (vs : List MVal) (r : MVal),
    List.Forall₂ (fun x v => __smtx_model_eval N (__eo_to_smt x) = toVal v) xs vs →
    Model.chainV f nv vs = some r →
    __smtx_model_eval N (__eo_to_smt (eoRightAssocNil op nil xs)) = toVal r
  | [], [], r, .nil, h => by
    simp only [Model.chainV, Option.some.injEq] at h; subst h; exact hnil
  | x :: xs, v :: vs, r, .cons hx hr, h => by
    simp only [Model.chainV, Option.bind_eq_some_iff] at h
    obtain ⟨w, hw, hr'⟩ := h
    rw [eoRightAssocNil, htr, hev, hx, eval_opChain N op f sm fe htr hev hf nil nv hnil xs vs w hr hw]
    exact hf v w r hr'

omit [LogosFacts] in
theorem toEo_typedChain {k : Kind} {op : UserOp} (hk : k.eoShape = .rightAssocNil op .typed)
    (cs : Array Node) (h : 2 ≤ cs.size) :
    (Node.app (.kind k) cs).toEo = eoRightAssocNil op (typedNil op cs[0].toEo) (cs.toList.map Node.toEo) := by
  rw [Node.toEo_app]
  have hhead : (cs.toList.map Node.toEo).headD Term.Stuck = cs[0].toEo := by
    rcases cs with ⟨l⟩
    cases l with
    | nil => simp at h
    | cons a l => rfl
  simp only [Op.eoShape, hk, AppShape.toEo, List.length_map, Array.length_toList, h, ↓reduceIte, Nil.eval, hhead]

omit [LogosFacts] in
theorem eval_numeral_term (N : SmtModel) (i : Int) :
    __smtx_model_eval N (__eo_to_smt (Term.Numeral i)) = SmtValue.Numeral i := by
  rw [show __eo_to_smt (Term.Numeral i) = SmtTerm.Numeral i from rfl, __smtx_model_eval.eq_def]

omit [LogosFacts] in
theorem eval_rational_term (N : SmtModel) (q : Rat) :
    __smtx_model_eval N (__eo_to_smt (Term.Rational q)) = SmtValue.Real (native_rat_to_real q) := by
  rw [show __eo_to_smt (Term.Rational q) = SmtTerm.Rational q from rfl, __smtx_model_eval.eq_def]

omit [LogosFacts] in
/-- The typed nil of a chain evaluates to `chainNil`'s value. -/
theorem eval_typedNil (N : SmtModel) (k : Kind) (op : UserOp) (x : Node) (nv : MVal)
    (hop : (k = .ADD ∧ op = UserOp.plus) ∨ (k = .MULT ∧ op = UserOp.mult))
    (h : Model.chainNil k x.checkedType = some nv) :
    __smtx_model_eval N (__eo_to_smt (typedNil op x.toEo)) = toVal nv := by
  rw [Node.typedNil_eq, Node.termTy_toEo]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    unfold Model.chainNil at h <;> split at h <;> try contradiction
  all_goals
    rename_i ht
    cases h
    rw [Node.checkedType_sound ht]
    simp [TypeNode.asTy, typedNilOfType, eval_numeral_term, eval_rational_term, toVal,
      native_rat_to_real, native_mk_rational]

omit [LogosFacts] in
private theorem seqEmptyValue_sound (N : SmtModel) (E : TypeNode) {v : MVal}
    (h : Model.seqEmptyValue E = some v) :
    __smtx_model_eval N (__eo_to_smt_seq_empty (__eo_to_smt_type (TypeNode.sequence E).toEo)) = toVal v := by
  obtain ⟨T, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain rfl := element_of ht
  have hv := TypeNode.valid_sound (TypeNode.sequence T.val) T.property
  rw [hv.translation, TypeNode.asTy, __eo_to_smt_seq_empty, __smtx_model_eval.eq_def]
  rfl

omit [LogosFacts] in
private theorem concatSeq_sound (E : ModelElement) {vs : List MVal} {v : MVal}
    (h : Model.concatSeq vs = some v) :
    Model.chainV Model.concatV (.qempty E) vs = some v := by
  induction vs generalizing v with
  | nil => contradiction
  | cons a vs ih =>
    cases vs with
    | nil =>
      rw [Model.concatSeq] at h
      split at h <;> try contradiction
      rename_i hs
      cases h
      obtain ⟨⟨T, xs⟩, ht⟩ := Option.isSome_iff_exists.mp hs
      simp [Model.chainV, Model.concatV, ht, MVal.seqElems]
      exact (seqElems_eq ht).symm
    | cons b vs =>
      rw [Model.concatSeq] at h
      obtain ⟨w, hw, he⟩ := Option.bind_eq_some_iff.mp h
      rw [Model.chainV, ih hw]
      exact he

omit [LogosFacts] in
private theorem concatChain_sound (N : SmtModel) (x : Node) {vs : List MVal} {v : MVal}
    (h : Model.combineConcat x vs = some v) :
    ∃ nv, __smtx_model_eval N (__eo_to_smt (typedNil UserOp.str_concat x.toEo)) = toVal nv ∧
      Model.chainV Model.concatV nv vs = some v := by
  rw [Node.typedNil_eq, Node.termTy_toEo]
  unfold Model.combineConcat at h
  split at h
  · rename_i ht
    refine ⟨.str [], ?_, h⟩
    rw [Node.checkedType_sound ht, TypeNode.asTy, typedNilOfType]
    rw [show __eo_to_smt (Term.String []) = SmtTerm.String [] from rfl, __smtx_model_eval.eq_def]
    rfl
  · rename_i e ht
    split at h <;> try contradiction
    rename_i hv
    have he := TypeNode.valid_sound _ hv
    refine ⟨.qempty ⟨e, hv⟩, ?_, concatSeq_sound _ h⟩
    have hnil : typedNilOfType UserOp.str_concat (.Seq e.asTy) =
        Term.UOp1 .seq_empty (TypeNode.eoOfSmt (.Seq e.asTy)) := by
      have hE := e.asTy_ne_char
      cases hh : e.asTy <;> first | rfl | exact False.elim (hE hh)
    have hr := he.roundtrip
    rw [TypeNode.asTy] at hr
    rw [Node.checkedType_sound ht, TypeNode.asTy, hnil, TypeNode.eoOfSmt, hr]
    apply seqEmptyValue_sound
    have hE : (e.componentKind && e.valid) = true := hv
    simp [Model.seqEmptyValue, ModelElement.of?, hE]
  · cases h

omit [LogosFacts] in
theorem toSmt_bin {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 2))
    {cs : Array Node} (h : cs.size = 2) :
    (Node.app (.kind k) cs).toSmt = __eo_to_smt (Term.Apply (Term.Apply (Term.UOp op) cs[0].toEo) cs[1].toEo) := by
  unfold Node.toSmt
  rw [Node.toEo_app, toList_two h]
  simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

omit [LogosFacts] in
theorem toSmt_un {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 1))
    {cs : Array Node} (h : cs.size = 1) :
    (Node.app (.kind k) cs).toSmt = __eo_to_smt (Term.Apply (Term.UOp op) cs[0].toEo) := by
  unfold Node.toSmt
  rw [Node.toEo_app, toList_one h]
  simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

omit [LogosFacts] in
theorem toSmt_tern {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 3))
    {cs : Array Node} (h : cs.size = 3) :
    (Node.app (.kind k) cs).toSmt =
      __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) cs[0].toEo) cs[1].toEo) cs[2].toEo) := by
  unfold Node.toSmt
  rw [Node.toEo_app, toList_three h]
  simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

/-! ### Regular expressions -/

omit [LogosFacts] in
theorem clampChar_eq : MVal.clampChar = reClamp := rfl

omit [LogosFacts] in
theorem unpack_str (w : List Nat) :
    native_unpack_seq (native_pack_string (w.map MVal.clampChar)) = (w.map reClamp).map SmtValue.Char := by
  simp only [native_pack_string, unpack_pack, clampChar_eq]

omit [LogosFacts] in
theorem reConcatV_sound {a b r : MVal} (h : Model.reConcatV a b = some r) :
    __smtx_model_eval_re_concat (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.reConcatV, reduceCtorEq, Option.some.injEq] at h
  subst h
  simp [toVal, __smtx_model_eval_re_concat, TRe.mkConcat_toS]

omit [LogosFacts] in
theorem reUnionV_sound {a b r : MVal} (h : Model.reUnionV a b = some r) :
    __smtx_model_eval_re_union (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.reUnionV, reduceCtorEq, Option.some.injEq] at h
  subst h
  simp [toVal, __smtx_model_eval_re_union, TRe.mkUnion_toS]

omit [LogosFacts] in
theorem reInterV_sound {a b r : MVal} (h : Model.reInterV a b = some r) :
    __smtx_model_eval_re_inter (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.reInterV, reduceCtorEq, Option.some.injEq] at h
  subst h
  simp [toVal, __smtx_model_eval_re_inter, TRe.mkInter_toS]

omit [LogosFacts] in
theorem toEo_constChain {k : Kind} {op : UserOp} {nil : Term} (hk : k.eoShape = .rightAssocNil op (.const nil))
    (cs : Array Node) (h : 2 ≤ cs.size) :
    (Node.app (.kind k) cs).toEo = eoRightAssocNil op nil (cs.toList.map Node.toEo) := by
  rw [Node.toEo_app]
  simp only [Op.eoShape, hk, AppShape.toEo, List.length_map, Array.length_toList, h, ↓reduceIte, Nil.eval]

omit [LogosFacts] in
theorem toSmt_nul {k : Kind} {op : UserOp} (hk : k.eoShape = .spine (Term.UOp op) (.exactly 0))
    {cs : Array Node} (h : cs.size = 0) :
    (Node.app (.kind k) cs).toSmt = __eo_to_smt (Term.UOp op) := by
  have : cs.toList = [] := by simpa using h
  unfold Node.toSmt
  rw [Node.toEo_app, this]
  simp [Op.eoShape, hk, AppShape.toEo, Arity.accepts]

omit [LogosFacts] in
/-- **A regular expression operation has its value.** -/
theorem combineRe_sound_in (N : SmtModel) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : ValsIn N cs.toList vs) (h : Model.combineRe k vs = some r) :
    __smtx_model_eval N (Node.app (.kind k) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.combineRe at h
  split at h
  · -- `re.++`
    split at h
    · have hs : 2 ≤ cs.size := by omega
      unfold Node.toSmt
      rw [toEo_constChain (op := UserOp.re_concat) rfl cs hs]
      exact eval_opChain N UserOp.re_concat Model.reConcatV SmtTerm.re_concat __smtx_model_eval_re_concat
        (fun _ _ => rfl) (fun _ _ => by rw [__smtx_model_eval.eq_def]) (fun _ _ _ => reConcatV_sound) _ _
        (by rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) =
              SmtTerm.str_to_re (SmtTerm.String []) from rfl, __smtx_model_eval.eq_def]
            simp only
            rw [__smtx_model_eval.eq_def]; rfl) _ _ _ (vals_map hv) h
    · cases h
  · -- `re.union`
    split at h
    · have hs : 2 ≤ cs.size := by omega
      unfold Node.toSmt
      rw [toEo_constChain (op := UserOp.re_union) rfl cs hs]
      exact eval_opChain N UserOp.re_union Model.reUnionV SmtTerm.re_union __smtx_model_eval_re_union
        (fun _ _ => rfl) (fun _ _ => by rw [__smtx_model_eval.eq_def]) (fun _ _ _ => reUnionV_sound) _ _
        (by rw [show __eo_to_smt (Term.UOp UserOp.re_none) = SmtTerm.re_none from rfl, __smtx_model_eval.eq_def]
            rfl) _ _ _ (vals_map hv) h
    · cases h
  · -- `re.inter`
    split at h
    · have hs : 2 ≤ cs.size := by omega
      unfold Node.toSmt
      rw [toEo_constChain (op := UserOp.re_inter) rfl cs hs]
      exact eval_opChain N UserOp.re_inter Model.reInterV SmtTerm.re_inter __smtx_model_eval_re_inter
        (fun _ _ => rfl) (fun _ _ => by rw [__smtx_model_eval.eq_def]) (fun _ _ _ => reInterV_sound) _ _
        (by rw [show __eo_to_smt (Term.UOp UserOp.re_all) = SmtTerm.re_all from rfl, __smtx_model_eval.eq_def]
            rfl) _ _ _ (vals_map hv) h
    · cases h
  all_goals first
    | (cases h; done)
    | skip
  -- the nullary operations
  all_goals first
    | (have hs : cs.size = 0 := by simpa using hlen
       cases h
       first
       | (rw [toSmt_nul (op := UserOp.re_none) rfl hs,
            show __eo_to_smt (Term.UOp UserOp.re_none) = SmtTerm.re_none from rfl, __smtx_model_eval.eq_def]; rfl)
       | (rw [toSmt_nul (op := UserOp.re_all) rfl hs,
            show __eo_to_smt (Term.UOp UserOp.re_all) = SmtTerm.re_all from rfl, __smtx_model_eval.eq_def]; rfl)
       | (rw [toSmt_nul (op := UserOp.re_allchar) rfl hs,
            show __eo_to_smt (Term.UOp UserOp.re_allchar) = SmtTerm.re_allchar from rfl, __smtx_model_eval.eq_def]; rfl))
    | skip
  -- the unary and binary operations
  all_goals first
    | (have hs : cs.size = 1 := by simpa using hlen
       rw [toList_one hs] at hv
       obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
       cases h
       first
       | (rw [toSmt_un (op := UserOp.str_to_re) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_re) x)
            = SmtTerm.str_to_re (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          simp only [toVal, __smtx_model_eval_str_to_re, unpack_str, TRe.ofList_toS])
       | (rw [toSmt_un (op := UserOp.re_mult) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.re_mult) x)
            = SmtTerm.re_mult (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          simp only [toVal, __smtx_model_eval_re_mult, TRe.mkStar_toS])
       | (rw [toSmt_un (op := UserOp.re_plus) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.re_plus) x)
            = SmtTerm.re_plus (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          simp only [toVal, __smtx_model_eval_re_plus, __smtx_model_eval_re_mult, __smtx_model_eval_re_concat,
            TRe.mkStar_toS, TRe.mkConcat_toS])
       | (rw [toSmt_un (op := UserOp.re_opt) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.re_opt) x)
            = SmtTerm.re_opt (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          simp only [toVal, __smtx_model_eval_re_opt, __smtx_model_eval_re_union, TRe.mkUnion_toS]; rfl)
       | (rw [toSmt_un (op := UserOp.re_comp) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.re_comp) x)
            = SmtTerm.re_comp (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          simp only [toVal, __smtx_model_eval_re_comp, TRe.mkComp_toS]))
    | (have hs : cs.size = 2 := by simpa using hlen
       rw [toList_two hs] at hv
       obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
       cases h
       first
       | (rw [toSmt_bin (op := UserOp.str_in_re) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) x) y)
            = SmtTerm.str_in_re (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [toVal, __smtx_model_eval_str_in_re, unpack_str, TRe.inRe_toS])
       | (rw [toSmt_bin (op := UserOp.re_diff) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) x) y)
            = SmtTerm.re_diff (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [toVal, __smtx_model_eval_re_diff, native_re_diff, TRe.mkInter_toS, TRe.mkComp_toS])
       | (rw [toSmt_bin (op := UserOp.re_range) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) x) y)
            = SmtTerm.re_range (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [toVal, __smtx_model_eval_re_range, unpack_str, TRe.mkRange_toS]))

theorem toVal_head (v : MVal) : __smtx_apply_head_value (toVal v) = toVal v.head := by
  induction v with
  | app f a ihf _ => simp only [toVal, __smtx_apply_head_value, MVal.head, ihf]
  | sins e s =>
    rcases toVal_set_shape (.sins e s) rfl with ⟨m, hm⟩ | hm <;> simp only [MVal.head, hm, __smtx_apply_head_value]
  | str w => simp [toVal, MVal.head, __smtx_apply_head_value]
  | qempty T => simp [toVal, MVal.head, __smtx_apply_head_value]
  | qcons e s _ _ =>
    rw [show (MVal.qcons e s).head = .qcons e s from rfl, toVal_qcons]; simp [__smtx_apply_head_value]
  | aconst I d =>
    obtain ⟨m, hm⟩ := toVal_arr_map (.aconst I d) rfl
    simp only [MVal.head, hm, __smtx_apply_head_value]
  | astore a i e =>
    obtain ⟨m, hm⟩ := toVal_arr_map (.astore a i e) rfl
    simp only [MVal.head, hm, __smtx_apply_head_value]
  | _ => rfl

omit [LogosFacts] in
/-- Booleans are compared as Booleans. -/
@[simp] theorem veq_bool (a b : Bool) : (MVal.bool a).veq (.bool b) = (a == b) := by
  rw [MVal.veq.eq_def]; simp [MVal.isSet, MVal.isArr]

/-- Comparing with a constructor is structural. -/
theorem veq_dtc (v : MVal) (D : ModelDatatype) (i : Nat) :
    v.veq (.dtc D i) = (v == .dtc D i) := by
  rw [MVal.veq.eq_def]
  cases v <;> simp [MVal.isSet, MVal.isArr]

theorem veq_toVal (a b : MVal) : native_veq (toVal a) (toVal b) = a.veq b := by
  by_cases h : a.veq b = true
  · simp [native_veq, (veq_iff a b).1 h, h]
  · have : toVal a ≠ toVal b := fun e => h ((veq_iff a b).2 e)
    simp [native_veq, this, h]

omit [LogosFacts] in
theorem toVal_argNth : ∀ (v : MVal) (n npos : Nat) {w : MVal}, v.argNth n npos = some w →
    __smtx_apply_arg_nth_value (toVal v) n npos = toVal w
  | .app f a, n, k + 1, w, h => by
    simp only [MVal.argNth] at h
    simp only [toVal, __smtx_apply_arg_nth_value, native_ite, native_nateq]
    by_cases e : n = k
    · subst e; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; simp
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : (n == k) = false := by simpa using e
      rw [this] at h
      exact toVal_argNth f n k h
  | .app _ _, _, 0, _, h => by simp [MVal.argNth] at h
  | .bool _, _, _, _, h | .uval .., _, _, _, h | .fn .., _, _, _, h | .dtc .., _, _, _, h => by
    simp [MVal.argNth] at h

theorem eval_apply_cons_toVal (M : SmtModel) (hv a : MVal)
    (h : (∃ D i, hv = .dtc D i) ∨ ∃ f x, hv = .app f x) (ha : a.notValue = false) :
    __smtx_model_eval_apply M (toVal hv) (toVal a) = SmtValue.Apply (toVal hv) (toVal a) := by
  have hnv := toVal_ne_notValue a ha
  generalize toVal a = w at hnv ⊢
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases w <;> simp_all [toVal, __smtx_model_eval_apply]

/-! ### Tuples -/

theorem eval_dtSel (N : SmtModel) {tail : SmtTerm} {v w : MVal} {s : native_String} {dd : SmtDatatypeDecl} {j : Nat}
    (ht : __smtx_model_eval N tail = toVal v) (hh : toVal v.head = .DtCons s dd 0)
    (hw : v.argNth j (__smtx_dt_num_sels (__smtx_dd_lookup s dd) 0) = some w) :
    __smtx_model_eval N (SmtTerm.Apply (SmtTerm.DtSel s dd native_nat_zero j) tail) = toVal w := by
  rw [__smtx_model_eval.eq_def]
  simp only [__smtx_model_eval_dt_sel, ht, toVal_head, native_ite, hh]
  simp only [native_veq, decide_true, ↓reduceIte]
  exact toVal_argNth _ _ _ hw

/-- The translation appends the first `n` fields by selecting each one
from the original tuple of arity `m`. -/
private def tuplePrefix (r : MVal) (m : Nat) : Nat → MVal → Option MVal
  | 0, f => some f
  | n + 1, f =>
    (tuplePrefix r m n f).bind fun g =>
      (r.argNth n m).bind fun x => if x.notValue then none else some (.app g x)

omit [LogosFacts] in
private theorem tuplePrefix_app (r x f : MVal) {m n : Nat} (h : n ≤ m) :
    tuplePrefix (.app r x) (m + 1) n f = tuplePrefix r m n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuplePrefix, tuplePrefix, ih (by omega)]
    simp [MVal.argNth, show n ≠ m by omega]

omit [LogosFacts] in
/-- The single traversal agrees with all the selectors, including on
incomplete applications and invalid fields. -/
private theorem tupleRest_eq (v f : MVal) (m : Nat) :
    Model.tupleRest v m f = tuplePrefix v m m f := by
  induction m generalizing v with
  | zero => simp [Model.tupleRest, tuplePrefix]
  | succ m ih =>
    rw [tuplePrefix]
    cases v with
    | app r x =>
      rw [Model.tupleRest, ih, tuplePrefix_app _ _ _ (Nat.le_refl m)]
      cases tuplePrefix r m m f <;> simp [MVal.argNth] <;> split <;> rfl
    | _ => simp [Model.tupleRest, MVal.argNth]

theorem tuplePrefix_sound (N : SmtModel) {tail : SmtTerm} {v : MVal} {s : native_String} {dd : SmtDatatypeDecl}
    {d : SmtDatatype} (hs : s = native_string_lit "@Tuple")
    (ht : __smtx_model_eval N tail = toVal v) (hh : toVal v.head = .DtCons s dd 0) :
    ∀ (n : Nat) (acc a b : SmtTerm) (f x r : MVal), acc = SmtTerm.Apply a b →
      __smtx_model_eval N acc = toVal (.app f x) →
      tuplePrefix v (__smtx_dt_num_sels (__smtx_dd_lookup s dd) 0) n (.app f x) = some r →
      __smtx_model_eval N (__eo_to_smt_tuple_prepend_rec dd d tail n acc) = toVal r ∧
        (∃ a b, __eo_to_smt_tuple_prepend_rec dd d tail n acc = SmtTerm.Apply a b) ∧ ∃ f x, r = .app f x
  | 0, acc, a, b, f, x, r, hacc, he, h => by
    simp only [tuplePrefix, Option.some.injEq] at h
    subst h
    exact ⟨he, ⟨a, b, hacc⟩, ⟨f, x, rfl⟩⟩
  | n + 1, acc, a, b, f, x, r, hacc, he, h => by
    simp only [tuplePrefix, Option.bind_eq_some_iff] at h
    obtain ⟨g, hg, y, hy, h⟩ := h
    split at h
    · cases h
    rename_i hnv
    cases h
    obtain ⟨ih, ⟨a', b', hab⟩, f', x', rfl⟩ := tuplePrefix_sound N hs ht hh n acc a b f x g hacc he hg
    refine ⟨?_, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    have hsel := eval_dtSel N ht hh hy
    subst hs
    show __smtx_model_eval N (SmtTerm.Apply (__eo_to_smt_tuple_prepend_rec dd d tail n acc) _) = _
    have e : ∀ z, __smtx_model_eval N (SmtTerm.Apply (__eo_to_smt_tuple_prepend_rec dd d tail n acc) z) =
        __smtx_model_eval_apply N (__smtx_model_eval N (__eo_to_smt_tuple_prepend_rec dd d tail n acc))
          (__smtx_model_eval N z) := by
      intro z; rw [hab, __smtx_model_eval.eq_def]
    rw [e, ih, hsel, eval_apply_cons_toVal _ _ _ (Or.inr ⟨_, _, rfl⟩) (by simpa using hnv)]
    rfl

omit [LogosFacts] in
private theorem tupleArity_sound (t : TypeNode) :
    Model.tupleArity t = __smtx_dtc_num_sels t.tupleFields := by
  cases t <;> try rfl
  case tuple a r =>
    rw [Model.tupleArity, TypeNode.tupleFields, __smtx_dtc_num_sels, tupleArity_sound r]

omit [LogosFacts] in
private theorem tupleInfo_sound {x : Node} {v : MVal} {D : ModelDatatype} {size : Nat}
    (h : Model.tupleInfo? x v = some (D, size)) :
    x.smtType = Node.tupleSmt D.val.tupleFields ∧ simpleTupleFields D.val.tupleFields = true ∧
    size = __smtx_dtc_num_sels D.val.tupleFields ∧
    toVal v.head = .DtCons (native_string_lit "@Tuple")
      (__eo_to_smt_tuple_decl (.sum D.val.tupleFields .null)) 0 := by
  unfold Model.tupleInfo? at h
  split at h
  · rename_i A hh
    split at h
    · rename_i he
      cases h
      obtain ⟨htup, ht⟩ := Bool.and_eq_true_iff.mp he
      have hd := TypeNode.asTy_tuple htup
      refine ⟨(Node.checkedType_sound (beq_iff_eq.mp ht)).trans hd, ?_, tupleArity_sound _, ?_⟩
      · have hs := (D.val.valid_sound D.property.1).simple
        simpa [hd, Node.tupleSmt, simpleTy, simpleTuple, __eo_to_smt_tuple_decl] using hs
      · rw [hh, toVal]
        rw [D.asTy] at hd
        obtain ⟨hn, hd⟩ := SmtType.Datatype.inj hd
        rw [hn, hd]
    · cases h
  · cases h

theorem tupleV_sound (N : SmtModel) {x y : Node} {a r v : MVal}
    (ha : __smtx_model_eval N x.toSmt = toVal a) (ht : __smtx_model_eval N y.toSmt = toVal r)
    (hv : Model.tupleV x y a r = some v) :
    __smtx_model_eval N (__eo_to_smt_tuple_prepend x.toSmt x.smtType y.toSmt) = toVal v := by
  simp only [Model.tupleV, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨⟨D, size⟩, hi, t, hx, hv⟩ := hv
  obtain ⟨hT, hfields, rfl, hh⟩ := tupleInfo_sound hi
  dsimp only at hv
  split at hv
  · rename_i hc
    split at hv
    · rename_i hv'
      obtain ⟨hm, hnv⟩ := Bool.and_eq_true_iff.mp hv'
      obtain ⟨⟨hk, hvT⟩, _⟩ := (by simpa only [Bool.and_eq_true] using hc :
        (t.componentKind = true ∧ t.valid = true) ∧ D.val.isTuple = true)
      have hty := t.valid_sound hvT
      have hwf := Node.tuple_wf (c := .cons t.asTy D.val.tupleFields)
        (by simp [simpleTupleFields, hty.simple, hty.component hk, hfields])
      rw [Node.checkedType_sound hx]
      unfold __eo_to_smt_tuple_prepend
      rw [show __smtx_typeof y.toSmt = _ from hT]
      unfold Node.tupleSmt at hwf ⊢
      simp only [__eo_to_smt_tuple_decl, __eo_to_smt_tuple_prepend_of_type, native_streq, native_and,
        native_ite, decide_true, Bool.and_self] at hwf ⊢
      rw [hwf]
      rw [tupleRest_eq] at hv
      refine (tuplePrefix_sound N rfl ht hh _ _ _ _ _ _ _ rfl ?_ hv).1
      have e : ∀ s dd z, __smtx_model_eval N (SmtTerm.Apply (SmtTerm.DtCons s dd native_nat_zero) z) =
          __smtx_model_eval_apply N (.DtCons s dd native_nat_zero) (__smtx_model_eval N z) := by
        intro s dd z; rw [__smtx_model_eval.eq_def]; simp only; rw [__smtx_model_eval.eq_def]
      rw [e, ha]
      have hd : (TypeNode.tuple t D.val).valid = true := by
        rw [TypeNode.valid, hc, Bool.true_and]; exact D.property.1
      exact eval_apply_cons_toVal N (.dtc ⟨.tuple t D.val, hd, rfl⟩ 0) a (Or.inl ⟨_, _, rfl⟩)
        (by simpa using hnv)
    · cases hv
  · cases hv

theorem tupleSel_sound (N : SmtModel) {x : Node} {i : Int} {v w : MVal}
    (ht : __smtx_model_eval N x.toSmt = toVal v) (h : Model.tupleSel x i v = some w) :
    __smtx_model_eval N (__eo_to_smt_tuple_select x.smtType (SmtTerm.Numeral i) x.toSmt) = toVal w := by
  unfold Model.tupleSel at h
  split at h
  · rename_i hi
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c, size⟩, hc, h⟩ := h
    obtain ⟨hT, _, rfl, hh⟩ := tupleInfo_sound hc
    rw [hT]
    simp only [Node.tupleSmt, __eo_to_smt_tuple_decl, __eo_to_smt_tuple_select, native_streq,
      native_and, native_ite, native_zleq, hi, decide_true, Bool.and_self, ↓reduceIte]
    exact eval_dtSel N ht hh h
  · cases h

omit [LogosFacts] in
theorem exp_toS (r : TRe) : ∀ n, __smtx_re_exp_rec n (.RegLan r.toS) = .RegLan (r.exp n).toS
  | 0 => rfl
  | n + 1 => by
    simp only [__smtx_re_exp_rec, exp_toS r n, __smtx_model_eval_re_concat, TRe.exp, TRe.mkConcat_toS]

omit [LogosFacts] in
theorem loopRec_toS (lo : Int) (r : TRe) : ∀ n hi,
    __smtx_re_loop_rec n (.Numeral lo) (.Numeral hi) (.RegLan r.toS) = .RegLan (r.loopRec lo n hi).toS
  | 0, hi => by simp [__smtx_re_loop_rec, __smtx_model_eval_re_exp, exp_toS, TRe.loopRec, native_int_to_nat]
  | n + 1, hi => by
    simp only [__smtx_re_loop_rec, loopRec_toS lo r n, __smtx_model_eval_re_exp, exp_toS, native_zplus, native_zneg,
      __smtx_model_eval_re_union, TRe.loopRec, TRe.mkUnion_toS, native_int_to_nat]

private theorem bvOfInt_toVal (w : Nat) (i : Int) :
    toVal (MVal.bvOfInt w i) = .Binary w (i % (2 : Int) ^ w) := by
  simp only [MVal.bvOfInt, toVal, BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  simp

/-- **An indexed operation has its value.** -/
theorem combineIdx_sound_in (N : SmtModel) {k : Kind} {is : Array Int} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : ValsIn N cs.toList vs) (h : Model.combineIdx k is.toList cs vs = some r) :
    __smtx_model_eval N (Node.app (.indexed k is) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.combineIdx at h
  split at h
  · -- a field of a tuple
    rename_i i v his
    have hs : cs.size = 1 := by simpa using hlen
    have h1 : cs[0]?.getD default = cs[0] := by simp [hs]
    rw [h1] at h
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
    unfold Node.toSmt
    rw [Node.toEo_app, toList_one hs]
    simp only [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    simp only [show ((0 + 1 == 1) = true) from rfl, ↓reduceIte]
    rw [show ∀ x, __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.tuple_select (Term.Numeral i)) x)
      = __eo_to_smt_tuple_select (__smtx_typeof (__eo_to_smt x)) (SmtTerm.Numeral i) (__eo_to_smt x) from fun _ => rfl]
    exact tupleSel_sound N h0 h
  · rename_i i rr his
    cases h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
    unfold Node.toSmt
    rw [Node.toEo_app, toList_one hs]
    simp only [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    simp only [show ((0 + 1 == 1) = true) from rfl, ↓reduceIte]
    rw [show ∀ x, __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.re_exp (Term.Numeral i)) x)
      = SmtTerm.re_exp (SmtTerm.Numeral i) (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only
    rw [← Node.toSmt, h0, __smtx_model_eval.eq_def]
    simp only [toVal, __smtx_model_eval_re_exp, exp_toS, native_int_to_nat]
  · rename_i i j rr his
    cases h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
    unfold Node.toSmt
    rw [Node.toEo_app, toList_one hs]
    simp only [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    simp only [show ((0 + 1 == 1) = true) from rfl, ↓reduceIte]
    rw [show ∀ x, __eo_to_smt (Term.Apply (Term.UOp2 UserOp2.re_loop (Term.Numeral i) (Term.Numeral j)) x)
      = SmtTerm.re_loop (SmtTerm.Numeral i) (SmtTerm.Numeral j) (__eo_to_smt x) from fun _ => rfl,
      __smtx_model_eval.eq_def]
    simp only
    rw [← Node.toSmt, h0, __smtx_model_eval.eq_def, __smtx_model_eval.eq_def]
    simp only [toVal, __smtx_model_eval_re_loop, __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt, TRe.loop,
      __smtx_model_eval_ite]
    by_cases hij : j < i
    · simp [hij, native_re_none, TRe.toS]
    · simp [hij, loopRec_toS, native_zplus, native_zneg, native_int_to_nat]
  · rename_i hi lo w x hx his
    split at h
    · rename_i hcheck
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have hs : cs.size = 1 := by simpa using hlen
      rw [toList_one hs] at hv
      obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
      unfold Node.toSmt
      rw [Node.toEo_app, toList_one hs]
      simp [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts]
      change __smtx_model_eval N (.extract (.Numeral hi) (.Numeral lo) cs[0].toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only [__smtx_model_eval, h0, toVal]
      exact BvEval.evalBvExtract (BitVec.ofNatLT x hx) hi lo _ hcheck.1.1 (by omega)
    · cases h
  · rename_i count w x hx his
    split at h
    · rename_i hcount
      obtain rfl := Option.some.inj h
      have hs : cs.size = 1 := by simpa using hlen
      rw [toList_one hs] at hv
      obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
      unfold Node.toSmt
      rw [Node.toEo_app, toList_one hs]
      simp [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts]
      change __smtx_model_eval N (.zero_extend (.Numeral count) cs[0].toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only [__smtx_model_eval, h0, toVal, __smtx_model_eval_zero_extend,
        native_zplus, Int.natCast_add, Int.toNat_of_nonneg hcount]
    · cases h
  · rename_i count w x hx his
    split at h
    · rename_i hcount
      obtain rfl := Option.some.inj h
      have hs : cs.size = 1 := by simpa using hlen
      rw [toList_one hs] at hv
      obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
      unfold Node.toSmt
      rw [Node.toEo_app, toList_one hs]
      simp [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts]
      change __smtx_model_eval N (.sign_extend (.Numeral count) cs[0].toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only [__smtx_model_eval, h0, toVal]
      rw [show SmtValue.Numeral count = .Numeral (count.toNat : Int) from
        congrArg SmtValue.Numeral (Int.toNat_of_nonneg hcount).symm]
      exact LogosFacts.eval_bv_sign_extend (BitVec.ofNatLT x hx) count.toNat
    · cases h
  · rename_i w x his
    split at h
    · rename_i hw
      obtain rfl := Option.some.inj h
      have hs : cs.size = 1 := by simpa using hlen
      rw [toList_one hs] at hv
      obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
      unfold Node.toSmt
      rw [Node.toEo_app, toList_one hs]
      simp [Op.eoShape, his, indexedEoShape, AppShape.toEo, Arity.accepts]
      change __smtx_model_eval N (.int_to_bv (.Numeral w) cs[0].toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only [__smtx_model_eval, h0, toVal, bvOfInt_toVal, __smtx_model_eval_int_to_bv]
      rw [Int.toNat_of_nonneg hw]
      simp [native_int_pow2, native_zexp_total, native_mod_total, not_lt.mpr hw]
    · cases h
  · cases h

/-! ### The extended functions of strings -/

omit [LogosFacts] in
theorem strV (w : List Nat) : toVal (.str w) = .Seq (native_pack_seq .Char (TRe.chars w)) := by
  simp only [toVal, native_pack_string, TRe.chars, clampChar_eq]

omit [LogosFacts] in
theorem intV (i : Int) : toVal (.int i) = .Numeral i := rfl

omit [LogosFacts] in
theorem boolV (b : Bool) : toVal (.bool b) = .Boolean b := rfl

omit [LogosFacts] in
theorem reV (r : TRe) : toVal (.re r) = .RegLan r.toS := rfl

omit [LogosFacts] in
theorem validStr_sound {w : List Nat} {r : MVal} (h : Model.validStr w = some r) :
    toVal r = .Seq (native_pack_string w) := by
  unfold Model.validStr at h
  split at h
  · rename_i hw
    cases h
    simp only [toVal]
    congr 2
    rw [List.map_congr_left (g := id) (fun c hc => by
      simpa using clampChar_of_lt (by simpa using List.all_eq_true.1 hw c hc))]
    simp
  · cases h

/-- **An extended function of strings has its value.** -/
theorem combineStr_sound_in (N : SmtModel) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : ValsIn N cs.toList vs) (h : Model.combineStr k vs = some r) :
    __smtx_model_eval N (Node.app (.kind k) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.combineStr at h
  split at h
  all_goals first
    | (cases h; done)
    | skip
  all_goals first
    | (have hs : cs.size = 2 := by simpa using hlen
       rw [toList_two hs] at hv
       obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
       obtain rfl := Option.some.inj h
       first
       | (rw [toSmt_bin (op := UserOp.str_at) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) x) y)
            = SmtTerm.str_at (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          exact extract_sound _ _ 1)
       | (rw [toSmt_bin (op := UserOp.str_contains) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) x) y)
            = SmtTerm.str_contains (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [strV, __smtx_model_eval_str_contains, unpack_pack, native_seq_contains, native_seq_indexof, TRe.indexOfStr_eq, ← TRe.ofList_toS, TRe.indexOf_toS, boolV]; try rfl)
       | (rw [toSmt_bin (op := UserOp.str_prefixof) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) x) y)
            = SmtTerm.str_prefixof (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [__smtx_model_eval_str_prefixof, show ∀ w : List Nat, __smtx_model_eval_str_len (toVal (.str w)) = .Numeral w.length from fun w => by
            simp [strV, __smtx_model_eval_str_len, native_seq_len, unpack_pack]]
          rw [extract_sound, eval_eq_toVal (.str _) (.str _) rfl]; try rfl)
       | (rw [toSmt_bin (op := UserOp.str_suffixof) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) x) y)
            = SmtTerm.str_suffixof (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [__smtx_model_eval_str_suffixof, show ∀ w : List Nat, __smtx_model_eval_str_len (toVal (.str w)) = .Numeral w.length from fun w => by
            simp [strV, __smtx_model_eval_str_len, native_seq_len, unpack_pack], __smtx_model_eval__, native_zplus, native_zneg]
          rw [extract_sound, eval_eq_toVal (.str _) (.str _) rfl]; try rfl)
       | (rw [toSmt_bin (op := UserOp.str_lt) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) x) y)
            = SmtTerm.str_lt (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [toVal, __smtx_model_eval_str_lt, unpack_pack_string, native_str_lt, Model.strLt])
       | (rw [toSmt_bin (op := UserOp.str_leq) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) x) y)
            = SmtTerm.str_leq (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          simp only [__smtx_model_eval_str_leq]
          rw [eval_eq_toVal (.str _) (.str _) rfl]
          simp only [toVal, __smtx_model_eval_str_lt, unpack_pack_string, native_str_lt, Model.strLt, __smtx_model_eval_or, native_or]))
    | skip
  all_goals first
    | (have hs : cs.size = 3 := by simpa using hlen
       rw [toList_three hs] at hv
       obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
       obtain rfl := Option.some.inj h
       first
       | (rw [toSmt_tern (op := UserOp.str_indexof) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) x) y) z)
              = SmtTerm.str_indexof (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, intV, __smtx_model_eval_str_indexof, unpack_pack, native_seq_indexof, TRe.indexOfStr_eq, ← TRe.ofList_toS, TRe.indexOf_toS])
       | (rw [toSmt_tern (op := UserOp.str_indexof_re) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) x) y) z)
              = SmtTerm.str_indexof_re (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, intV, reV, __smtx_model_eval_str_indexof_re, unpack_pack, TRe.indexOf_toS])
       | (rw [toSmt_tern (op := UserOp.str_replace) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) x) y) z)
              = SmtTerm.str_replace (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, __smtx_model_eval_str_replace, unpack_pack, elem_pack, native_seq_replace, TRe.replaceStr_eq, ← TRe.ofList_toS, TRe.replace_toS])
       | (rw [toSmt_tern (op := UserOp.str_replace_re) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) x) y) z)
              = SmtTerm.str_replace_re (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, reV, __smtx_model_eval_str_replace_re, unpack_pack, elem_pack, TRe.replace_toS])
       | (rw [toSmt_tern (op := UserOp.str_replace_all) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) x) y) z)
              = SmtTerm.str_replace_all (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, __smtx_model_eval_str_replace_all, unpack_pack, elem_pack, native_seq_replace_all, ← TRe.ofList_toS, TRe.replaceAll_toS])
       | (rw [toSmt_tern (op := UserOp.str_replace_re_all) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) x) y) z)
              = SmtTerm.str_replace_re_all (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, reV, __smtx_model_eval_str_replace_re_all, unpack_pack, elem_pack, TRe.replaceAll_toS])
       | (rw [toSmt_tern (op := UserOp.str_update) rfl hs, show ∀ x y z,
            __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) x) y) z)
              = SmtTerm.str_update (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
          simp only [strV, intV, __smtx_model_eval_str_update, unpack_pack, elem_pack, native_seq_update, Model.strUpdate]
          congr 2
          simp only [TRe.chars, List.length_map]
          split <;> simp [List.map_take, List.map_drop]))
    | skip
  all_goals
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
  · rw [toSmt_un (op := UserOp.str_from_code) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_code) x)
            = SmtTerm.str_from_code (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, h0]
    rw [validStr_sound h]
    simp only [toVal, __smtx_model_eval_str_from_code, native_str_from_code]
    congr 2
    simp [native_char_valid, native_z_max_code_point, native_string_lit]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.1, by have h : _ ≤ (196607 : Int) := h1.2; omega⟩ h2
    · exact absurd ⟨h2.1, by have h : _ < (196608 : Int) := h2.2; show _ ≤ (196607 : Int); omega⟩ h1
    · rfl
  · rw [toSmt_un (op := UserOp.str_to_int) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_int) x)
            = SmtTerm.str_to_int (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, h0]
    obtain rfl := Option.some.inj h
    simp only [toVal, __smtx_model_eval_str_to_int, unpack_pack_string]
    rfl
  · rw [toSmt_un (op := UserOp.str_from_int) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_int) x)
            = SmtTerm.str_from_int (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, h0]
    rw [validStr_sound h]
    simp only [toVal, __smtx_model_eval_str_from_int, native_str_from_int]
    rfl

/-- `divisible` on integers, as the evaluator has it. -/
theorem divisible_eval (k t : Int) :
    __smtx_model_eval_divisible (toVal (.int k)) (toVal (.int t)) = toVal (.bool (native_mod_total t k == 0)) := by
  simp only [toVal, __smtx_model_eval_divisible, __smtx_model_eval_mod_total, __smtx_model_eval_eq, native_veq]
  by_cases hz : native_mod_total t k = 0 <;> simp [hz]

/-- **A read of an array** is Logos's lookup of its map. -/
theorem select_sound {a k r : MVal}
    (h : (match a.sort? with
      | some (.array I _) => if a.isArr && k.isAtom && k.sort? == some I then some (a.aget k) else none
      | _ => none) = some r) :
    __smtx_model_eval_select (toVal a) (toVal k) = toVal r := by
  split at h
  · rename_i I U hT
    split at h
    · rename_i hc
      obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨ha, hk⟩ := Bool.and_eq_true_iff.mp h1
      cases h
      obtain ⟨m, hm⟩ := (toVal_props4 a).2.2.2 I.asTy U.asTy ha (sort_sound hT).2 I.asTy_ne
      have hw : a.ty ≠ badArrTy := by rw [(sort_sound hT).2]; exact asTy_ne_bad _
      simp only [__smtx_model_eval_select, __smtx_map_select, hm.val, hm.lookup]
      exact alookupV_aget ha hw hk
    · cases h
  · cases h

/-- **A store to an array** is Logos's update of its map. -/
theorem store_sound {a i e r : MVal}
    (h : (if (MVal.astore a i e).sort?.isSome then some (MVal.astore a i e) else none) = some r) :
    __smtx_model_eval_store (toVal a) (toVal i) (toVal e) = toVal r := by
  split at h
  · rename_i hw
    cases h
    rw [sort_success (arr_invalid (a := .astore a i e) rfl)] at hw
    have hw' : (MVal.astore a i e).ty ≠ badArrTy := by simpa using hw
    obtain ⟨I, U, -, haT, haA, hI, -⟩ := astore_ty hw'
    obtain ⟨ma, hma⟩ := (toVal_props4 a).2.2.2 I U haA haT hI
    have hv : toVal (.astore a i e) = .Map (upd ma (toVal i) (toVal e)) := by
      simp only [toVal, hw, ↓reduceIte, hma.val]
    rw [hv]
    simp only [__smtx_model_eval_store, __smtx_map_store, hma.val]
  · cases h

private theorem bvBin_sound (f : Int → Int → Int) (fe : SmtValue → SmtValue → SmtValue)
    (hp : ∀ (w a b : Nat), fe (.Binary w a) (.Binary w b) = .Binary w (f a b % (2 : Int) ^ w))
    (a b r : MVal) (h : Model.bvBinV f a b = some r) : fe (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.bvBinV, reduceCtorEq] at h
  split at h
  · rename_i he
    subst he
    obtain rfl := Option.some.inj h
    rw [bvOfInt_toVal]
    exact hp _ _ _
  · cases h

private theorem bvConcatV_sound (a b r : MVal) (h : Model.bvConcatV a b = some r) :
    __smtx_model_eval_concat (toVal a) (toVal b) = toVal r := by
  cases a <;> cases b <;> simp only [Model.bvConcatV, reduceCtorEq] at h
  rename_i w a ha v b hb
  obtain rfl := Option.some.inj h
  simpa only [toVal, Int.natCast_add, BitVec.toNat_ofNatLT] using
    BvEval.evalBvConcat (BitVec.ofNatLT a ha) (BitVec.ofNatLT b hb)

private theorem bvChain_sound (N : SmtModel) {k : Kind} {op : UserOp}
    (hk : k.eoShape = .rightAssocNil op .typed) (f : Int → Int → Int) (initial : Int)
    (sm : SmtTerm → SmtTerm → SmtTerm) (fe : SmtValue → SmtValue → SmtValue)
    (htr : ∀ x y, __eo_to_smt (eoApp2 op x y) = sm (__eo_to_smt x) (__eo_to_smt y))
    (hev : ∀ x y, __smtx_model_eval N (sm x y) = fe (__smtx_model_eval N x) (__smtx_model_eval N y))
    (hp : ∀ (w a b : Nat), fe (.Binary w a) (.Binary w b) = .Binary w (f a b % (2 : Int) ^ w))
    (hnil : ∀ w : Nat, typedNilOfType op (.BitVec w) = .Binary w (initial % (2 : Int) ^ w))
    {cs : Array Node} {vs : List MVal} {r : MVal} (hv : ValsIn N cs.toList vs)
    (h : Model.bvChain f initial cs vs = some r) :
    __smtx_model_eval N (Node.app (.kind k) cs).toSmt = toVal r := by
  unfold Model.bvChain at h
  split at h
  · cases h
  · rename_i hlen
    split at h
    · rename_i w hty
      have hsize : cs.size = vs.length := by simpa using hv.length_eq
      have hs : 2 ≤ cs.size := by omega
      have hty' : cs[0].smtType = .BitVec w := by
        rw [getElem?_pos cs 0 (by omega), Option.getD_some] at hty
        exact (Node.smtTypeF_eq _).symm.trans (Node.checkedWidth_sound hty)
      unfold Node.toSmt
      rw [toEo_typedChain hk cs hs, Node.typedNil_eq, Node.termTy_toEo, hty', hnil]
      apply eval_opChain N op _ sm fe htr hev (bvBin_sound f fe hp) _ (MVal.bvOfInt w initial) _ _ _ _ (vals_map hv) h
      rw [bvOfInt_toVal]
      rfl
    · cases h

omit [LogosFacts] in
/-- The sign-bit cases of Logos's arithmetic definition of signed conversion. -/
private theorem signedValue_eq {w x : Nat} (hx : x < 2 ^ w) :
    native_binary_uts w x = (BitVec.ofNatLT x hx).toInt := by
  cases w with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    rfl
  | succ w =>
    have pred : ((w + 1 : Nat) : Int) + -1 = w := by omega
    simp only [native_binary_uts, native_Int, native_zplus, native_zmult, native_zneg, native_mod_total,
      native_int_pow2, native_zexp_total, pred, Int.natCast_nonneg, not_lt.mpr, ↓reduceIte,
      Int.toNat_natCast, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNatLT]
    have hm : (x : Int) % 2 ^ w = ↑(x % 2 ^ w) := by simp
    rw [hm, Nat.pow_succ]
    rw [Nat.pow_succ] at hx
    split
    · rw [Nat.mod_eq_of_lt (show x < 2 ^ w by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (show 2 ^ w ≤ x by omega),
        Nat.mod_eq_of_lt (show x - 2 ^ w < 2 ^ w by omega)]
      omega

private theorem combineBv_sound (N : SmtModel) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : ValsIn N cs.toList vs) (h : Model.combineBv k cs vs = some r) :
    __smtx_model_eval N (Node.app (.kind k) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.combineBv at h
  split at h
  · apply bvChain_sound N (op := .bvadd) rfl (· + ·) 0 .bvadd __smtx_model_eval_bvadd _ _ _ _ hv h
    · intro x y; rfl
    · intro x y; rfl
    · intro w a b
      simp [__smtx_model_eval_bvadd, native_zplus, native_mod_total, native_int_pow2, native_zexp_total,
        show ¬ (w : Int) < 0 by omega]
    · intro w; simp [typedNilOfType]
  · apply bvChain_sound N (op := .bvmul) rfl (· * ·) 1 .bvmul __smtx_model_eval_bvmul _ _ _ _ hv h
    · intro x y; rfl
    · intro x y; rfl
    · intro w a b
      simp [__smtx_model_eval_bvmul, native_zmult, native_mod_total, native_int_pow2, native_zexp_total,
        show ¬ (w : Int) < 0 by omega]
    · intro w; rfl
  · apply bvChain_sound N (op := .bvand) rfl (fun x y => Int.ofNat (x.toNat &&& y.toNat)) (-1)
      .bvand __smtx_model_eval_bvand _ _ _ _ hv h
    · intro x y; rfl
    · intro x y; rfl
    · intro w a b
      by_cases hw : w = 0
      · subst w
        simp [__smtx_model_eval_bvand, native_mod_total, native_binary_and, native_ite, native_zeq,
          native_int_pow2, native_zexp_total]
      · have hn : ¬ (w : Int) = 0 := by omega
        simp only [__smtx_model_eval_bvand, native_mod_total, native_binary_and, native_ite, native_zeq,
          hn, decide_false, Bool.false_eq_true, ↓reduceIte, native_piand, Int.toNat_natCast,
          native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]
        rw [BitVec.toInt_emod_two_pow, BitVec.toNat_and]
        simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        congr 1
        exact congrArg Int.ofNat (Nat.and_mod_two_pow (a := a) (b := b) (n := w)).symm
    · intro w
      have hp : 0 < (2 : Int) ^ w := by positivity
      have hh : (-1 : Int) % 2 ^ w = 2 ^ w - 1 :=
        Int.neg_emod_eq_sub_emod.trans (Int.emod_eq_of_lt (by omega) (by omega))
      simp [typedNilOfType, hh]
  · apply bvChain_sound N (op := .bvor) rfl (fun x y => Int.ofNat (x.toNat ||| y.toNat)) 0
      .bvor __smtx_model_eval_bvor _ _ _ _ hv h
    · intro x y; rfl
    · intro x y; rfl
    · intro w a b
      by_cases hw : w = 0
      · subst w
        simp [__smtx_model_eval_bvor, native_mod_total, native_binary_or, native_ite, native_zeq,
          native_int_pow2, native_zexp_total]
      · have hn : ¬ (w : Int) = 0 := by omega
        simp only [__smtx_model_eval_bvor, native_mod_total, native_binary_or, native_ite, native_zeq,
          hn, decide_false, Bool.false_eq_true, ↓reduceIte, impl_native_pior, Int.toNat_natCast,
          native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]
        rw [BitVec.toInt_emod_two_pow, BitVec.toNat_or]
        simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        congr 1
        exact congrArg Int.ofNat (Nat.or_mod_two_pow (a := a) (b := b) (n := w)).symm
    · intro w; simp [typedNilOfType]
  · apply bvChain_sound N (op := .bvxor) rfl (fun x y => Int.ofNat (x.toNat ^^^ y.toNat)) 0
      .bvxor __smtx_model_eval_bvxor _ _ _ _ hv h
    · intro x y; rfl
    · intro x y; rfl
    · intro w a b
      by_cases hw : w = 0
      · subst w
        simp [__smtx_model_eval_bvxor, native_mod_total, native_binary_xor, native_ite, native_zeq,
          native_int_pow2, native_zexp_total]
      · have hn : ¬ (w : Int) = 0 := by omega
        simp only [__smtx_model_eval_bvxor, native_mod_total, native_binary_xor, native_ite, native_zeq,
          hn, decide_false, Bool.false_eq_true, ↓reduceIte, impl_native_pixor, Int.toNat_natCast,
          native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega]
        rw [BitVec.toInt_emod_two_pow, BitVec.toNat_xor]
        simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        congr 1
        exact congrArg Int.ofNat (Nat.xor_mod_two_pow (a := a) (b := b) (n := w)).symm
    · intro w; simp [typedNilOfType]
  · rename_i w x hx
    obtain rfl := Option.some.inj h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    rw [toSmt_un (op := .bvnot) rfl hs]
    change __smtx_model_eval N (SmtTerm.bvnot cs[0].toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [(List.forall₂_cons.1 hv).1, bvOfInt_toVal]
    simp only [toVal, __smtx_model_eval_bvnot, native_mod_total, native_binary_not, native_zplus,
      native_zneg, native_int_pow2, native_zexp_total, show ¬ (w : Int) < 0 by omega,
      ↓reduceIte, Int.toNat_natCast]
    congr 1
    rw [Int.add_comm, Int.add_emod_right]
    congr 1
    omega
  · rename_i w x hx
    obtain rfl := Option.some.inj h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    rw [toSmt_un (op := .bvneg) rfl hs]
    change __smtx_model_eval N (SmtTerm.bvneg cs[0].toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [(List.forall₂_cons.1 hv).1, bvOfInt_toVal]
    simp [toVal, __smtx_model_eval_bvneg, native_zneg, native_mod_total, native_int_pow2, native_zexp_total,
      show ¬ (w : Int) < 0 by omega]
  · have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hrest⟩ := List.forall₂_cons.1 hv
    have h1 := (List.forall₂_cons.1 hrest).1
    rw [toSmt_bin (op := .bvsub) rfl hs]
    change __smtx_model_eval N (SmtTerm.bvsub cs[0].toSmt cs[1].toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [h0, h1]
    refine bvBin_sound (· - ·) __smtx_model_eval_bvsub ?_ _ _ r h
    intro w a b
    simp [__smtx_model_eval_bvsub, __smtx_model_eval_bvadd, __smtx_model_eval_bvneg, native_zplus,
      native_zneg, native_mod_total, native_int_pow2, native_zexp_total, sub_eq_add_neg,
      show ¬ (w : Int) < 0 by omega, Int.add_emod_emod]
  · rename_i a b
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hrest⟩ := List.forall₂_cons.1 hv
    have h1 := (List.forall₂_cons.1 hrest).1
    rw [toSmt_bin (op := .bvult) rfl hs]
    change __smtx_model_eval N (SmtTerm.bvult cs[0].toSmt cs[1].toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [h0, h1]
    cases a <;> cases b <;> simp only [Model.bvUltV, reduceCtorEq] at h
    split at h
    · obtain rfl := Option.some.inj h
      simp [toVal, __smtx_model_eval_bvult, __smtx_model_eval_bvugt, native_zlt]
    · cases h
  · rename_i w x hx v y hy
    split at h
    · rename_i hw
      subst v
      obtain rfl := Option.some.inj h
      have hs : cs.size = 2 := by simpa using hlen
      rw [toList_two hs] at hv
      obtain ⟨h0, hrest⟩ := List.forall₂_cons.1 hv
      rw [toSmt_bin (op := .bvslt) rfl hs]
      change __smtx_model_eval N (SmtTerm.bvslt cs[0].toSmt cs[1].toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only [h0, (List.forall₂_cons.1 hrest).1, toVal]
      exact LogosFacts.eval_bv_slt (BitVec.ofNatLT x hx) (BitVec.ofNatLT y hy)
    · cases h
  · rename_i w x hx v y hy
    split at h
    · rename_i hw
      subst v
      obtain rfl := Option.some.inj h
      have hs : cs.size = 2 := by simpa using hlen
      rw [toList_two hs] at hv
      obtain ⟨h0, hrest⟩ := List.forall₂_cons.1 hv
      rw [toSmt_bin (op := .bvcomp) rfl hs]
      change __smtx_model_eval N (SmtTerm.bvcomp cs[0].toSmt cs[1].toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only [h0, (List.forall₂_cons.1 hrest).1, toVal]
      simpa [Bool.beq_eq_decide_eq, ← BitVec.toNat_inj] using
        Bv.BitBlast.evalBvComp (BitVec.ofNatLT x hx) (BitVec.ofNatLT y hy)
    · cases h
  · split at h
    · obtain rfl := Option.some.inj h
      have hs : cs.size = 3 := by simpa using hlen
      rw [toList_three hs] at hv
      obtain ⟨h0, hrest⟩ := List.forall₂_cons.1 hv
      obtain ⟨h1, hrest⟩ := List.forall₂_cons.1 hrest
      have h2 := (List.forall₂_cons.1 hrest).1
      rw [congrArg (Node.app (.kind .BITVECTOR_ITE)) (Bv.BitBlast.array_three cs hs),
        Bv.BitBlast.wordIte_sound N h0 h1 h2]
      split <;> rfl
    · cases h
  · split at h
    · cases h
    · rename_i hs
      split at h
      · rename_i w hw
        have hsize : 2 ≤ cs.size := by omega
        have ht : cs[0].smtType = .BitVec w := by
          rw [getElem?_pos cs 0 (by omega), Option.getD_some] at hw
          exact (Node.smtTypeF_eq _).symm.trans (Node.checkedWidth_sound hw)
        unfold Node.toSmt
        rw [toEo_typedChain (op := .concat) rfl cs hsize, Node.typedNil_eq,
          Node.termTy_toEo, ht, typedNilOfType]
        exact eval_opChain N .concat _ .concat __smtx_model_eval_concat (fun _ _ => rfl)
          (fun _ _ => rfl) bvConcatV_sound _ (MVal.bvZero 0) rfl _ _ _ (vals_map hv) h
      · cases h
  · obtain rfl := Option.some.inj h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    rw [toSmt_un (op := .ubv_to_int) rfl hs]
    change __smtx_model_eval N (.ubv_to_int cs[0].toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [(List.forall₂_cons.1 hv).1, toVal, __smtx_model_eval_ubv_to_int]
  · obtain rfl := Option.some.inj h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    rw [toSmt_un (op := .sbv_to_int) rfl hs]
    change __smtx_model_eval N (.sbv_to_int cs[0].toSmt) = _
    rw [__smtx_model_eval.eq_def]
    simp only [(List.forall₂_cons.1 hv).1, toVal, __smtx_model_eval_sbv_to_int]
    exact congrArg SmtValue.Numeral (signedValue_eq _)
  · obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i he
      cases he
      obtain rfl := Option.some.inj h
      have hs : cs.size = 2 := by simpa using hlen
      rw [toList_two hs] at hv
      obtain ⟨h0, hrest⟩ := List.forall₂_cons.1 hv
      have hcs : cs = #[cs[0], cs[1]] := by
        ext i hi hj
        · simpa using hs
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> rfl
      rw [congrArg (Node.app (.kind k)) hcs]
      exact Bv.BitBlast.wordBinOp_sound N hop h0 (List.forall₂_cons.1 hrest).1
    · cases h
  · cases h

/-- **A connective has its value.** -/
theorem combine_sound_in (N : SmtModel) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : ValsIn N cs.toList vs) (h : Model.combine k cs vs = some r) :
    __smtx_model_eval N (Node.app (.kind k) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.combine at h
  split at h
  · exact combineRe_sound_in N hv h
  rename_i hnre
  split at h
  · exact combineStr_sound_in N hv h
  rename_i hnstr
  split at h
  · exact combineBv_sound N hv h
  rename_i hnbv
  split at h
  · rename_i b
    cases h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    rw [toSmt_not hs, eval_not', (List.forall₂_cons.1 hv).1]
    rfl
  · split at h
    · rename_i h2
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h
      have hs : 2 ≤ cs.size := by omega
      unfold Node.toSmt
      rw [toEo_and cs hs]
      exact eval_andChain_vals N _ _ _ (vals_map hv) hbs
    · cases h
  · split at h
    · rename_i h2
      obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.1 h
      have hs : 2 ≤ cs.size := by omega
      unfold Node.toSmt
      rw [toEo_or cs hs]
      exact eval_orChain_vals N _ _ _ (vals_map hv) hbs
    · cases h
  · cases h
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_imp hs, eval_imp', h0, h1]
    simp [toVal, __smtx_model_eval_imp, __smtx_model_eval_or, __smtx_model_eval_not, native_or, native_not]
  · rename_i a b
    cases h
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_xor hs, eval_xor', h0, h1]
    cases a <;> cases b <;>
      simp [toVal, __smtx_model_eval_xor, __smtx_model_eval_eq, __smtx_model_eval_not, native_veq, native_not]
  · rename_i a b
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_eq hs, eval_eq', h0, h1]
    split at h
    · split at h
      · cases h
        rename_i hre hveq
        rw [← (veq_iff a b).1 hveq]
        cases a <;> simp [MVal.isRe] at hre
        rename_i r
        change SmtValue.Boolean (native_re_ext_eq r.toS r.toS) = SmtValue.Boolean true
        simp
      · cases h
    rename_i hre
    cases h
    rw [eval_eq_toVal a b (by simpa using hre)]
    rfl
  · rename_i c a b
    cases h
    have hs : cs.size = 3 := by simpa using hlen
    rw [toList_three hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_ite hs, eval_ite', h0, h1, h2]
    cases c <;> simp [toVal, __smtx_model_eval_ite]
  · -- `+`
    split at h
    · rename_i h2
      obtain ⟨nv, hnv, hc⟩ := Option.bind_eq_some_iff.1 h
      have hs : 2 ≤ cs.size := by omega
      have h0 : (cs[0]?.getD default) = cs[0] := by simp [Array.getElem?_eq_getElem (by omega : 0 < cs.size)]
      rw [h0] at hnv
      unfold Node.toSmt
      rw [toEo_typedChain (op := UserOp.plus) rfl cs hs]
      exact eval_opChain N UserOp.plus Model.plusV SmtTerm.plus __smtx_model_eval_plus (fun _ _ => rfl)
        (fun _ _ => by rw [__smtx_model_eval.eq_def]) (fun _ _ _ => plusV_sound) _ nv
        (eval_typedNil N .ADD UserOp.plus cs[0] nv (.inl ⟨rfl, rfl⟩) hnv) _ _ _ (vals_map hv) hc
    · cases h
  · -- `*`
    split at h
    · rename_i h2
      obtain ⟨nv, hnv, hc⟩ := Option.bind_eq_some_iff.1 h
      have hs : 2 ≤ cs.size := by omega
      have h0 : (cs[0]?.getD default) = cs[0] := by simp [Array.getElem?_eq_getElem (by omega : 0 < cs.size)]
      rw [h0] at hnv
      unfold Node.toSmt
      rw [toEo_typedChain (op := UserOp.mult) rfl cs hs]
      exact eval_opChain N UserOp.mult Model.multV SmtTerm.mult __smtx_model_eval_mult (fun _ _ => rfl)
        (fun _ _ => by rw [__smtx_model_eval.eq_def]) (fun _ _ _ => multV_sound) _ nv
        (eval_typedNil N .MULT UserOp.mult cs[0] nv (.inr ⟨rfl, rfl⟩) hnv) _ _ _ (vals_map hv) hc
    · cases h
  · -- `str.++`
    split at h
    · rename_i h2
      have hs : 2 ≤ cs.size := by omega
      have h0 : (cs[0]?.getD default) = cs[0] := by simp [Array.getElem?_eq_getElem (by omega : 0 < cs.size)]
      rw [h0] at h
      obtain ⟨nv, hnv, hc⟩ := concatChain_sound N cs[0] h
      unfold Node.toSmt
      rw [toEo_typedChain (op := UserOp.str_concat) rfl cs hs]
      exact eval_opChain N UserOp.str_concat Model.concatV SmtTerm.str_concat __smtx_model_eval_str_concat
        (fun _ _ => rfl) (fun _ _ => by rw [__smtx_model_eval.eq_def]) (fun _ _ _ => concatV_sound) _ nv
        hnv _ _ _ (vals_map hv) hc
    · cases h
  all_goals first
    | (cases h; done)
    | skip
  -- the binary and unary operations
  all_goals
    first
    | (have hs : cs.size = 2 := by simpa using hlen
       rw [toList_two hs] at hv
       obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
       first
       | (rw [toSmt_bin (op := UserOp.neg) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.neg) x) y)
            = SmtTerm.neg (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact subV_sound h)
       | (rw [toSmt_bin (op := UserOp.qdiv) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) x) y)
            = SmtTerm.qdiv (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact divV_sound N h)
       | (rw [toSmt_bin (op := UserOp.lt) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.lt) x) y)
            = SmtTerm.lt (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact ltV_sound h)
       | (rw [toSmt_bin (op := UserOp.leq) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.leq) x) y)
            = SmtTerm.leq (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact leqV_sound h)
       | (rw [toSmt_bin (op := UserOp.gt) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.gt) x) y)
            = SmtTerm.gt (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact ltV_sound h)
       | (rw [toSmt_bin (op := UserOp.geq) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.geq) x) y)
            = SmtTerm.geq (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact leqV_sound h)
       | (rw [toSmt_bin (op := UserOp.set_union) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_union) x) y)
            = SmtTerm.set_union (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact union_sound h)
       | (rw [toSmt_bin (op := UserOp.set_insert) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_insert) x) y)
            = SmtTerm.set_union (SmtTerm.set_singleton (__eo_to_smt x)) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [show ∀ t, __smtx_model_eval N (SmtTerm.set_singleton t) =
            __smtx_model_eval_set_singleton (__smtx_model_eval N t) by intro t; rw [__smtx_model_eval.eq_def]]
          rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          exact insert_sound h)
       | (rw [toSmt_bin (op := UserOp.set_inter) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_inter) x) y)
            = SmtTerm.set_inter (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact inter_sound h)
       | (rw [toSmt_bin (op := UserOp.set_minus) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_minus) x) y)
            = SmtTerm.set_minus (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact minus_sound h)
       | (rw [toSmt_bin (op := UserOp.set_member) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_member) x) y)
            = SmtTerm.set_member (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact member_sound h)
       | (rw [toSmt_bin (op := UserOp.select) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.select) x) y)
            = SmtTerm.select (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]; exact select_sound h)
       | (rw [toSmt_bin (op := UserOp.tuple) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.tuple) x) y)
            = __eo_to_smt_tuple_prepend (__eo_to_smt x) (__smtx_typeof (__eo_to_smt x)) (__eo_to_smt y) from fun _ _ => rfl]
          have e0 : cs[0]?.getD default = cs[0] := by simp [hs]
          have e1 : cs[1]?.getD default = cs[1] := by simp [hs]
          rw [e0, e1] at h
          exact tupleV_sound N h0 h1 h)
       | (rw [toSmt_bin (op := UserOp.divisible) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) x) y)
            = SmtTerm.divisible (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
          obtain rfl := Option.some.inj h
          exact divisible_eval _ _))
    | (have hs : cs.size = 1 := by simpa using hlen
       rw [toList_one hs] at hv
       obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
       first
       | (rw [toSmt_un (op := UserOp.__eoo_neg_2) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.__eoo_neg_2) x)
            = SmtTerm.uneg (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]; exact negV_sound h)
       | (rw [toSmt_un (op := UserOp.abs) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.abs) x)
            = SmtTerm.abs (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]; exact absV_sound h)
       | (rw [toSmt_un (op := UserOp.to_real) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.to_real) x)
            = SmtTerm.to_real (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          try (obtain rfl := Option.some.inj h)
          simp [toVal, __smtx_model_eval_to_real, native_int_to_real, Rat.cast_intCast])
       | (rw [toSmt_un (op := UserOp.to_int) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.to_int) x)
            = SmtTerm.to_int (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          simp [toVal, __smtx_model_eval_to_int, native_real_to_int, Rat.floor_cast, floor_eq_rat_floor])
       | (rw [toSmt_un (op := UserOp.is_int) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.is_int) x)
            = SmtTerm.is_int (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          exact isInt_eval _)
       | (rw [toSmt_un (op := UserOp.set_singleton) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.set_singleton) x)
            = SmtTerm.set_singleton (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]; exact singleton_sound h)
       | (rw [toSmt_un (op := UserOp.set_is_singleton) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.set_is_singleton) x) =
            SmtTerm.eq (__eo_to_smt x) (SmtTerm.set_singleton (SmtTerm.map_diff (__eo_to_smt x)
              (SmtTerm.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof (__eo_to_smt x)))))) from fun _ => rfl]
          split at h
          · rename_i T hT
            split at h
            · rename_i hc
              obtain ⟨hset, hty⟩ := Bool.and_eq_true_iff.1 hc
              have hty : __smtx_typeof cs[0].toSmt = .Set T.asTy := by
                have h1 : cs[0]?.getD default = cs[0] := by simp [hs]
                rw [h1] at hty
                exact Model.hasSort_sound hty
              exact eval_set_is_singleton N h0 hty hset (sort_sound hT).2 h
            · cases h
          · cases h)
       | (rw [toSmt_un (op := UserOp.set_choose) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.set_choose) x)
            = SmtTerm.map_diff (__eo_to_smt x) (SmtTerm.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof (__eo_to_smt x))))
              from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only
          split at h
          · rename_i e es hel
            split at h
            · rename_i T hT
              split at h
              · rename_i hc
                simp only [Bool.and_eq_true] at hc
                obtain ⟨⟨⟨hset, hp⟩, hes⟩, hty⟩ := hc
                have heT := elems_sort hset hT _ (by rw [hel]; exact List.mem_cons_self ..)
                have ht : __smtx_typeof (__eo_to_smt cs[0].toEo) = .Set T.asTy := by
                  have h1 : cs[0]?.getD default = cs[0] := by simp [hs]
                  rw [h1] at hty
                  exact Model.hasSort_sound hty
                rw [ht, ← Node.toSmt, h0]
                simp only [__eo_to_smt_set_elem_type]
                rw [show __smtx_model_eval N (SmtTerm.set_empty T.asTy) =
                    .Set (SmtMap.default T.asTy (.Boolean false)) by rw [__smtx_model_eval.eq_def]]
                exact choose_sound N hset hel hp hes (sort_sound hT).2 (sort_sound heT).2 (Option.some.inj h)
              · cases h
            · cases h
          · rename_i hel
            split at h
            · rename_i T hT
              split at h
              · rename_i hc
                obtain ⟨hset, hty⟩ := Bool.and_eq_true_iff.1 hc
                have ht : __smtx_typeof (__eo_to_smt cs[0].toEo) = .Set T.asTy := by
                  have h1 : cs[0]?.getD default = cs[0] := by simp [hs]
                  rw [h1] at hty
                  exact Model.hasSort_sound hty
                rw [ht, ← Node.toSmt, h0]
                simp only [__eo_to_smt_set_elem_type]
                rw [show __smtx_model_eval N (SmtTerm.set_empty T.asTy) =
                    .Set (SmtMap.default T.asTy (.Boolean false)) by rw [__smtx_model_eval.eq_def]]
                exact choose_empty_sound N hset hel (sort_sound hT).2 h
              · cases h
            · cases h)
       | (rw [toSmt_un (op := UserOp.str_len) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_len) x)
            = SmtTerm.str_len (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          simp [toVal, __smtx_model_eval_str_len, native_seq_len, native_pack_string, unpack_pack])
       | (rw [toSmt_un (op := UserOp.str_to_code) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_code) x)
            = SmtTerm.str_to_code (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          exact strCode_sound _)
       | (rw [toSmt_un (op := UserOp.str_is_digit) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_is_digit) x)
            = SmtTerm.str_is_digit (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          simp only [__smtx_model_eval_str_is_digit, strCode_sound]
          simp [toVal, __smtx_model_eval_leq, __smtx_model_eval_and, native_and, native_zleq])
       | (rw [toSmt_un (op := UserOp.str_rev) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_rev) x)
            = SmtTerm.str_rev (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          exact rev_sound _)
       | (rw [toSmt_un (op := UserOp.str_to_lower) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_lower) x)
            = SmtTerm.str_to_lower (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          exact lower_sound _)
       | (rw [toSmt_un (op := UserOp.str_to_upper) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_upper) x)
            = SmtTerm.str_to_upper (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
          simp only; rw [← Node.toSmt, h0]
          obtain rfl := Option.some.inj h
          exact upper_sound _))
    | (have hs : cs = #[] := by
         have : cs.size = 0 := by simpa using hlen
         exact Array.eq_empty_of_size_eq_zero this
       subst hs
       obtain rfl := Option.some.inj h
       have e : (Node.app (.kind .TUPLE_UNIT) #[]).toSmt =
           SmtTerm.DtCons (native_string_lit "@Tuple") (__eo_to_smt_tuple_decl (.sum .unit .null)) native_nat_zero := by
         unfold Node.toSmt
         rw [Node.toEo_app]
         rfl
       rw [e, __smtx_model_eval.eq_def]
       rfl)
    | (have hs : cs.size = 3 := by simpa using hlen
       rw [toList_three hs] at hv
       obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
       rw [toSmt_tern (op := UserOp.str_substr) rfl hs, show ∀ x y z,
           __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) x) y) z)
             = SmtTerm.str_substr (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl,
         __smtx_model_eval.eq_def]
       simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
       obtain rfl := Option.some.inj h
       exact extract_sound _ _ _)
    | (have hs : cs.size = 3 := by simpa using hlen
       rw [toList_three hs] at hv
       obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
       obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
       rw [toSmt_tern (op := UserOp.store) rfl hs, show ∀ x y z,
           __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) x) y) z)
             = SmtTerm.store (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl,
         __smtx_model_eval.eq_def]
       simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
       exact store_sound h)

theorem combine_sound (M : Model) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : Vals M env cs.toList vs) (h : Model.combine k cs vs = some r) :
    __smtx_model_eval (toSmtModelE M env) (Node.app (.kind k) cs).toSmt = toVal r :=
  combine_sound_in _ hv h

/-! ### `distinct` -/

/-- A CPC typed list. -/
abbrev tl (nl : Term) (xs : List Term) : Term := eoRightAssocNil UserOp._at__at_TypedList_cons nl xs

private def distinctList (cs : Array Node) : Term :=
  let xs := cs.toList.map Node.toEo
  tl (typedNil UserOp._at__at_TypedList_cons (xs.headD Term.Stuck)) xs

omit [LogosFacts] in
theorem elem_tail {x : Term} {xs : List Term} {nl : Term}
    (h : __eo_to_smt_typed_list_elem_type (tl nl (x :: xs)) ≠ SmtType.None) :
    __eo_to_smt_typed_list_elem_type (tl nl xs) ≠ SmtType.None := by
  intro h'
  apply h
  simp only [tl, eoRightAssocNil, eoApp2] at h' ⊢
  rw [__eo_to_smt_typed_list_elem_type.eq_def]
  simp only [h', native_ite, native_Teq]
  split <;> simp_all

omit [LogosFacts] in
theorem elem_nil {xs : List Term} {nl : Term}
    (h : __eo_to_smt_typed_list_elem_type (tl nl xs) ≠ SmtType.None) :
    __eo_to_smt_typed_list_elem_type nl ≠ SmtType.None := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ih (elem_tail h)

omit [LogosFacts] in
theorem typedNil_cons (x : Term) :
    typedNil UserOp._at__at_TypedList_cons x = Term.Stuck ∨
      ∃ T, typedNil UserOp._at__at_TypedList_cons x = Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T := by
  unfold typedNil
  simp only [typedNilOfType]
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

theorem eval_pairs (N : SmtModel) (T : Term) (s : SmtTerm) (sv : MVal)
    (hs : __smtx_model_eval N s = toVal sv) (hsr : sv.isRe = false) : ∀ (xs : List Term) (vs : List MVal),
    List.Forall₂ (fun x v => __smtx_model_eval N (__eo_to_smt x) = toVal v) xs vs →
    __smtx_model_eval N
        (__eo_to_smt_distinct_pairs s (tl (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) xs)) =
      SmtValue.Boolean (vs.all fun w => !(sv.veq w))
  | [], [], .nil => by
    simp only [tl, eoRightAssocNil, __eo_to_smt_distinct_pairs]
    exact eval_true _
  | x :: xs, v :: vs, .cons hx hr => by
    simp only [tl, eoRightAssocNil, eoApp2, __eo_to_smt_distinct_pairs]
    rw [eval_and, eval_not', eval_eq', hs, hx, eval_eq_toVal _ _ hsr]
    have := eval_pairs N T s sv hs hsr xs vs hr
    simp only [tl] at this
    rw [this]
    cases hb : (sv.veq v) <;> simp [hb, __smtx_model_eval_not, __smtx_model_eval_and, native_and, native_not]

theorem eval_distinct (N : SmtModel) (T : Term) : ∀ (xs : List Term) (vs : List MVal),
    List.Forall₂ (fun x v => __smtx_model_eval N (__eo_to_smt x) = toVal v) xs vs →
    vs.any (·.isRe) = false →
    __smtx_model_eval N
        (__eo_to_smt_distinct (tl (Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) xs)) =
      SmtValue.Boolean (Model.distinctVals vs)
  | [], [], .nil, _ => by
    simp only [tl, eoRightAssocNil, __eo_to_smt_distinct]
    exact eval_true _
  | x :: xs, v :: vs, .cons hx hr, hnr => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hnr
    simp only [tl, eoRightAssocNil, eoApp2, __eo_to_smt_distinct]
    have hp := eval_pairs N T _ v hx hnr.1 xs vs hr
    have hd := eval_distinct N T xs vs hr hnr.2
    simp only [tl] at hp hd
    rw [eval_and, hp, hd]
    simp [Model.distinctVals, __smtx_model_eval_and, native_and]

/-- **A `distinct` has its value.** -/
theorem distinct_sound_in (N : SmtModel) {cs : Array Node} {vs : List MVal}
    (hv : ValsIn N cs.toList vs) (hty : Model.distinctTyped cs = true) (h2 : 2 ≤ vs.length)
    (hnr : vs.any (·.isRe) = false) :
    __smtx_model_eval N (Node.app (.kind .DISTINCT) cs).toSmt =
      toVal (.bool (Model.distinctVals vs)) := by
  have hs : 2 ≤ cs.size := by have := hv.length_eq; simp at this; omega
  have hte : (Node.app (.kind .DISTINCT) cs).toEo =
      Term.Apply (Term.UOp UserOp.distinct) (distinctList cs) := by
    rw [Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, hs, distinctList, eoApp1]
  have hel : __eo_to_smt_typed_list_elem_type (distinctList cs) ≠ .None := by
    have ht := Node.checkedBool_sound (n := .app (.kind .DISTINCT) cs) hty
    rw [← Node.termTy_toEo, hte] at ht
    change __smtx_typeof (native_ite (native_Teq (__eo_to_smt_typed_list_elem_type (distinctList cs))
      SmtType.None) SmtTerm.None (__eo_to_smt_distinct (distinctList cs))) = .Bool at ht
    intro he
    rw [he] at ht
    contradiction
  unfold Node.toSmt
  rw [hte]
  show __smtx_model_eval _ (native_ite (native_Teq (__eo_to_smt_typed_list_elem_type (distinctList cs))
    SmtType.None) SmtTerm.None (__eo_to_smt_distinct (distinctList cs))) = _
  simp only [native_ite, native_Teq, hel, decide_false, Bool.false_eq_true, ↓reduceIte]
  unfold distinctList at hel ⊢
  have hnl := elem_nil hel
  rcases typedNil_cons ((cs.toList.map Node.toEo).headD Term.Stuck) with hn | ⟨T, hn⟩
  · rw [hn] at hnl
    exact absurd (by rw [__eo_to_smt_typed_list_elem_type.eq_def]) hnl
  · simp only [hn]
    exact eval_distinct N T _ _ (vals_map hv) hnr

theorem distinct_sound (M : Model) {cs : Array Node} {vs : List MVal}
    (hv : Vals M env cs.toList vs) (hty : Model.distinctTyped cs = true) (h2 : 2 ≤ vs.length)
    (hnr : vs.any (·.isRe) = false) :
    __smtx_model_eval (toSmtModelE M env) (Node.app (.kind .DISTINCT) cs).toSmt =
      toVal (.bool (Model.distinctVals vs)) :=
  distinct_sound_in _ hv hty h2 hnr

/-! ### Applications of declared functions -/

/-- A curried application of a constant. -/
inductive UHead : Term → Prop
  | uconst (i : native_Nat) (T : Term) : UHead (Term.UConst i T)
  | app {g : Term} (x : Term) : UHead g → UHead (Term.Apply g x)

omit [LogosFacts] in
/-- Past the operators Logos translates specially, an application of an
application is translated as an SMT application. -/
theorem toSmt_apply_apply_uhead {g x : Term} (h : UHead g) (y : Term) :
    __eo_to_smt (Term.Apply (Term.Apply g x) y) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply g x)) (__eo_to_smt y) := by
  rcases h with _ | ⟨_, h⟩
  · rfl
  rcases h with _ | ⟨_, h⟩
  · rfl
  rcases h with _ | ⟨_, h⟩
  · rfl
  rename_i g _ _
  cases g <;> first | rfl | cases h

omit [LogosFacts] in
theorem toSmt_apply_uhead {f : Term} (h : UHead f) (y : Term) :
    __eo_to_smt (Term.Apply f y) = SmtTerm.Apply (__eo_to_smt f) (__eo_to_smt y) := by
  induction h generalizing y with
  | uconst => rfl
  | app x hg _ => exact toSmt_apply_apply_uhead hg y

omit [LogosFacts] in
theorem toSmt_foldl_uhead : ∀ (xs : List Term) {f : Term}, UHead f →
    __eo_to_smt (xs.foldl Term.Apply f) = (xs.map __eo_to_smt).foldl SmtTerm.Apply (__eo_to_smt f)
  | [], _, _ => rfl
  | x :: xs, f, hf => by
    simp only [List.foldl, List.map]
    rw [toSmt_foldl_uhead xs (UHead.app x hf), toSmt_apply_uhead hf]

omit [LogosFacts] in
theorem toSmt_apply_uf (f : String) (T : TypeNode) (cs : Array Node) (h : 1 ≤ cs.size) :
    (Node.app (.node .APPLY_UF (.var f T)) cs).toSmt =
      (cs.toList.map Node.toSmt).foldl SmtTerm.Apply (Node.var f T).toSmt := by
  have h1 : decide (1 ≤ cs.size) = true := by simpa using h
  unfold Node.toSmt
  rw [Node.toEo_app]
  have hf : isFnSkolemTerm (Node.var f T).toEo = false := by rw [Node.toEo]; rfl
  simp only [Op.eoShape, nodeEoShape, hf, Bool.false_eq_true, AppShape.toEo, Arity.accepts, List.length_map,
    Array.length_toList, h1, ↓reduceIte]
  rw [show (Node.var f T).toEo = Term.UConst (constId f) T.toEo by rw [Node.toEo],
    toSmt_foldl_uhead _ (UHead.uconst _ _), List.map_map]
  rfl

omit [LogosFacts] in
theorem eval_apply_of {g x : SmtTerm} (M : SmtModel)
    (hg : (∃ s T, g = SmtTerm.UConst s T) ∨ ∃ a b, g = SmtTerm.Apply a b) :
    __smtx_model_eval M (SmtTerm.Apply g x) =
      __smtx_model_eval_apply M (__smtx_model_eval M g) (__smtx_model_eval M x) := by
  rcases hg with ⟨s, T, rfl⟩ | ⟨a, b, rfl⟩ <;> rw [__smtx_model_eval.eq_def]

/-- **An application of a function value has its value.** -/
theorem apply_sound_withDom (dom : SmtUSortDom) {M : Model} {f a g : MVal} (h : M.apply f a = some g) :
    __smtx_model_eval_apply ({ toSmtModelE M env with usortDom := dom }) (toVal f) (toVal a) = toVal g := by
  unfold Model.apply FunTable.entry? at h
  split at h
  · cases h
  rename_i hna
  split at h
  · rename_i fid dom rng
    split at h
    · rename_i t ht
      split at h
      · rename_i hty
        simp only [Bool.and_eq_true, beq_iff_eq] at hty
        obtain ⟨rfl, rfl⟩ := hty
        have e1 : __smtx_model_eval_apply ({ toSmtModelE M env with usortDom := dom }) (toVal (.fn fid t.dom t.rng)) (toVal a) =
            native_eval_fun_apply ({ toSmtModelE M env with usortDom := dom }) ((fid : ℝ) + 1) (tyS t.dom.val) (tyS t.rng.val) (toVal a) := by
          have hnv := toVal_ne_notValue a (by simpa using hna)
          simp only [toVal]
          generalize toVal a = w at hnv ⊢
          cases w <;> simp_all [__smtx_model_eval_apply]
        have hne : ((fid : ℝ) + 1) ≠ native_default_fun_id := by
          simp only [native_default_fun_id]; positivity
        have hex : ∃ k : ℕ, ((fid : ℝ) + 1) = (k : ℝ) + 1 := ⟨fid, rfl⟩
        have hc : ∀ p : (∃ k : ℕ, ((fid : ℝ) + 1) = (k : ℝ) + 1), Classical.choose p = fid := by
          intro hex
          have := Classical.choose_spec hex
          have h2 : ((Classical.choose hex : ℕ) : ℝ) = fid := by linarith
          exact_mod_cast h2
        have hp : (fun p : MVal × MVal => decide (toVal p.1 = toVal a)) = (fun p => p.1.veq a) := by
          funext p
          by_cases e : p.1.veq a = true
          · simp [e, (veq_iff _ _).1 e]
          · have : toVal p.1 ≠ toVal a := fun h => e ((veq_iff _ _).2 h)
            simp [e, this]
        rw [e1]
        simp only [native_eval_fun_apply, model_fun_lookup, toSmtModelE, tableFun]
        simp only [hne, hex, ↓reduceIte, ↓reduceDIte, hc, ht, and_self, hp]
        cases hf : t.entries.find? (·.1.veq a) with
        | none => simp only [hf] at h ⊢; cases h; rfl
        | some p => rcases p with ⟨_, w⟩; simp only [hf] at h ⊢; cases h; rfl
      · cases h
    · cases h
  · cases h

theorem applyAll_sound_withDom (dom : SmtUSortDom) {M : Model} : ∀ (vs : List MVal) (ts : List SmtTerm) (h : SmtTerm) (f r : MVal),
    List.Forall₂ (fun t v => __smtx_model_eval ({ toSmtModelE M env with usortDom := dom }) t = toVal v) ts vs →
    ((∃ s T, h = SmtTerm.UConst s T) ∨ ∃ a b, h = SmtTerm.Apply a b) →
    __smtx_model_eval ({ toSmtModelE M env with usortDom := dom }) h = toVal f → M.applyAll f vs = some r → __smtx_model_eval ({ toSmtModelE M env with usortDom := dom }) (ts.foldl SmtTerm.Apply h) = toVal r
  | [], [], h, f, r, .nil, _, hh, ha => by
    simp only [Model.applyAll, Option.some.injEq] at ha; subst ha; exact hh
  | v :: vs, t :: ts, h, f, r, .cons ht hr, hs, hh, ha => by
    simp only [Model.applyAll] at ha
    split at ha
    · rename_i g hg
      simp only [List.foldl]
      refine applyAll_sound_withDom dom vs ts _ g r hr (Or.inr ⟨_, _, rfl⟩) ?_ ha
      show __smtx_model_eval _ _ = _
      rw [eval_apply_of _ hs, hh, ht]
      exact apply_sound_withDom dom hg
    · cases ha

theorem apply_sound {M : Model} {f a g : MVal} (h : M.apply f a = some g) :
    __smtx_model_eval_apply (toSmtModelE M env) (toVal f) (toVal a) = toVal g :=
  apply_sound_withDom univ h

theorem applyAll_sound {M : Model} (vs : List MVal) (ts : List SmtTerm) (h : SmtTerm) (f r : MVal)
    (hv : List.Forall₂ (fun t v => __smtx_model_eval (toSmtModelE M env) t = toVal v) ts vs)
    (hh : (∃ s T, h = SmtTerm.UConst s T) ∨ ∃ a b, h = SmtTerm.Apply a b)
    (hf : __smtx_model_eval (toSmtModelE M env) h = toVal f)
    (ha : M.applyAll f vs = some r) :
    __smtx_model_eval (toSmtModelE M env) (ts.foldl SmtTerm.Apply h) = toVal r :=
  applyAll_sound_withDom univ vs ts h f r hv hh hf ha

/-! ### Datatypes -/

/-- A curried application of a datatype constructor. -/
inductive DHead : Term → Prop
  | dtcons (s : native_String) (d : DatatypeDecl) (i : native_Nat) : DHead (Term.DtCons s d i)
  | app {g : Term} (x : Term) : DHead g → DHead (Term.Apply g x)

omit [LogosFacts] in
/-- Past the operators Logos translates specially, an application of an
application is translated as an SMT application. -/
theorem toSmt_apply_apply_dhead {g x : Term} (h : DHead g) (y : Term) :
    __eo_to_smt (Term.Apply (Term.Apply g x) y) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply g x)) (__eo_to_smt y) := by
  rcases h with _ | ⟨_, h⟩
  · rfl
  rcases h with _ | ⟨_, h⟩
  · rfl
  rcases h with _ | ⟨_, h⟩
  · rfl
  rename_i g _ _
  cases g <;> first | rfl | cases h

omit [LogosFacts] in
theorem toSmt_apply_dhead {f : Term} (h : DHead f) (y : Term) :
    __eo_to_smt (Term.Apply f y) = SmtTerm.Apply (__eo_to_smt f) (__eo_to_smt y) := by
  induction h generalizing y with
  | dtcons => rfl
  | app x hg _ => exact toSmt_apply_apply_dhead hg y

omit [LogosFacts] in
theorem toSmt_foldl_dhead : ∀ (xs : List Term) {f : Term}, DHead f →
    __eo_to_smt (xs.foldl Term.Apply f) = (xs.map __eo_to_smt).foldl SmtTerm.Apply (__eo_to_smt f)
  | [], _, _ => rfl
  | x :: xs, f, hf => by
    simp only [List.foldl, List.map]
    rw [toSmt_foldl_dhead xs (DHead.app x hf), toSmt_apply_dhead hf]

omit [LogosFacts] in
private theorem userDatatype_spec {T : TypeNode} {D : ModelDatatype} (h : Model.userDatatype? T = some D) :
    ∃ s d, ∃ hv : (TypeNode.datatype s d).valid = true,
      T = .datatype s d ∧ D = ⟨.datatype s d, hv, rfl⟩ := by
  cases T with
  | datatype s d =>
    simp only [Model.userDatatype?, ModelDatatype.of?] at h
    split at h
    · rename_i hc
      cases h
      exact ⟨_, _, (Bool.and_eq_true_iff.mp hc).1, rfl, rfl⟩
    · cases h
  | _ => cases h

omit [LogosFacts] in
private theorem dtCons_toSmt {s : String} {d : DtDecl} (hv : (TypeNode.datatype s d).valid = true) (i : Nat) :
    (Node.const (.dtCons (.datatype s d) i)).toSmt =
      .DtCons (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i := by
  rw [Node.toSmt, Node.toEo]
  change native_ite (__eo_to_smt_reserved_datatype_name (native_string_lit s)) SmtTerm.None
    (.DtCons (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i) = _
  rw [TypeNode.reserved (TypeNode.valid_decl hv).1]
  rfl

omit [LogosFacts] in
private theorem dtSel_toSmt {s : String} {d : DtDecl} (hv : (TypeNode.datatype s d).valid = true)
    (i j : Nat) :
    (Node.const (.dtSel (.datatype s d) i j)).toSmt =
      .DtSel (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i j := by
  rw [Node.toSmt, Node.toEo]
  change native_ite (__eo_to_smt_reserved_datatype_name (native_string_lit s)) SmtTerm.None
    (.DtSel (native_string_lit s) (__eo_to_smt_datatype_decl d.toEo) i j) = _
  rw [TypeNode.reserved (TypeNode.valid_decl hv).1]
  rfl

omit [LogosFacts] in
private theorem lookupWrongSel_eq {M : Model} {a : String} {d : DtDecl} {i j : Nat} {v : MVal}
    (hd : (TypeNode.datatype a d).valid = true)
    (h : M.lookupWrongSel (.datatype a d) i j = some v) :
    M.lookup (native_wrong_apply_sel_id i j)
      (.FunType (.Datatype (native_string_lit a) (__eo_to_smt_datatype_decl d.toEo))
        (__smtx_ret_typeof_sel (native_string_lit a) (__eo_to_smt_datatype_decl d.toEo) i j)) = some v := by
  simp only [Model.lookupWrongSel, Model.wrongSelSort, Bind.bind, pure, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_, ⟨xs, hx, t, ht, rfl⟩, hl⟩ := h
  have hv : (TypeNode.function (.datatype a d) t).valid = true := by
    unfold Model.lookupSort at hl
    split at hl
    · assumption
    · cases hl
  have hl' := Model.lookupSort_lookup hl
  rw [tyS_eq, (TypeNode.valid_sound _ hv).translation, TypeNode.asTy, TypeNode.asTy] at hl'
  rw [Node.dt_selector_result hd hx ht]
  exact hl'

omit [LogosFacts] in
theorem toSmt_cons (f : Node) (cs : Array Node) (hf : DHead f.toEo) :
    (Node.app (.node .APPLY_CONSTRUCTOR f) cs).toSmt = (cs.toList.map Node.toSmt).foldl SmtTerm.Apply f.toSmt := by
  unfold Node.toSmt
  rw [Node.toEo_app]
  simp only [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, List.length_map, Array.length_toList,
    Nat.zero_le, decide_true, ↓reduceIte]
  rw [toSmt_foldl_dhead _ hf, List.map_map]
  rfl

omit [LogosFacts] in
theorem toSmt_tester (f x : Node) (cs : Array Node) (hcs : cs.toList = [x]) :
    (Node.app (.node .APPLY_TESTER f) cs).toSmt = SmtTerm.Apply (__eo_to_smt_tester f.toSmt) x.toSmt := by
  unfold Node.toSmt
  rw [Node.toEo_app]
  simp only [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, hcs,
    List.map_cons, List.map_nil, List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte, List.foldl]
  rfl

omit [LogosFacts] in
theorem toSmt_selector (f x : Node) (cs : Array Node) (hcs : cs.toList = [x]) {a : native_String} {d : DatatypeDecl}
    {i j : Nat} (hf : f.toEo = Term.DtSel a d i j) :
    (Node.app (.node .APPLY_SELECTOR f) cs).toSmt = SmtTerm.Apply f.toSmt x.toSmt := by
  unfold Node.toSmt
  rw [Node.toEo_app]
  simp only [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, hcs,
    List.map_cons, List.map_nil, List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte, List.foldl, hf]
  rfl

/-- **A constructor applied to arguments has its value.** -/
theorem eval_chain (M : Model) : ∀ (vs : List MVal) (ts : List SmtTerm) (h : SmtTerm) (hv : MVal),
    List.Forall₂ (fun t v => __smtx_model_eval (toSmtModelE M env) t = toVal v) ts vs →
    ((∃ s dd i, h = SmtTerm.DtCons s dd i) ∨ ∃ a b, h = SmtTerm.Apply a b) →
    ((∃ D i, hv = .dtc D i) ∨ ∃ f x, hv = .app f x) →
    __smtx_model_eval (toSmtModelE M env) h = toVal hv → (∀ v ∈ vs, v.notValue = false) →
    __smtx_model_eval (toSmtModelE M env) (ts.foldl SmtTerm.Apply h) = toVal (vs.foldl .app hv)
  | [], [], _, _, .nil, _, _, hh, _ => hh
  | v :: vs, t :: ts, h, hv, .cons ht hr, hs, hvs, hh, hna => by
    simp only [List.foldl]
    refine eval_chain M vs ts _ _ hr (Or.inr ⟨_, _, rfl⟩) (Or.inr ⟨_, _, rfl⟩) ?_
      (fun w hw => hna w (List.mem_cons_of_mem _ hw))
    have e : __smtx_model_eval (toSmtModelE M env) (SmtTerm.Apply h t) =
        __smtx_model_eval_apply (toSmtModelE M env) (__smtx_model_eval (toSmtModelE M env) h)
          (__smtx_model_eval (toSmtModelE M env) t) := by
      rcases hs with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rw [__smtx_model_eval.eq_def]
    rw [e, hh, ht, eval_apply_cons_toVal _ _ _ hvs (hna v (List.mem_cons_self ..))]
    rfl

omit [LogosFacts] in
theorem lookup_sound {M : Model} {x : native_String} {T : SmtType} {v : MVal} (h : M.lookup x T = some v) :
    native_model_lookup (toSmtModelE M env) x T = toVal v := by
  simp only [native_model_lookup, model_key, toSmtModelE, Bool.false_eq_true, ↓reduceIte, h]

/-! ### The evaluation -/

/-- **Integer division and modulus, and division by zero, are Logos's**
(`Model.divMod?`): by a nonzero integer, Logos's total operations; by zero,
the model's function of division by zero applied to the dividend. -/
theorem divMod_sound (M : Model) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : Vals M env cs.toList vs) (h : M.divMod? k vs = some (some r)) :
    __smtx_model_eval (toSmtModelE M env) (Node.app (.kind k) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.divMod? at h
  split at h
  · -- `div`
    rename_i a b
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.div) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div) x) y)
      = SmtTerm.div (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    simp only [Option.some.injEq] at h
    split at h
    · rename_i hb
      obtain ⟨fv, hl, ha⟩ := Option.bind_eq_some_iff.1 h
      have hb' : b = 0 := by simpa using hb
      subst hb'
      simp only [toVal, __smtx_model_eval_eq, native_veq, decide_true, __smtx_model_eval_ite]
      have hlookup : M.lookup native_div_by_zero_id (.FunType .Int .Int) = some fv :=
        Model.lookupSort_lookup hl
      rw [lookup_sound hlookup]
      exact apply_sound ha
    · rename_i hb
      have hb' : b ≠ 0 := by simpa using hb
      cases h
      simp [toVal, __smtx_model_eval_eq, native_veq, hb', __smtx_model_eval_ite,
        __smtx_model_eval_div_total, native_div_total]
  · -- `mod`
    rename_i a b
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.mod) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod) x) y)
      = SmtTerm.mod (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    simp only [Option.some.injEq] at h
    split at h
    · rename_i hb
      obtain ⟨fv, hl, ha⟩ := Option.bind_eq_some_iff.1 h
      have hb' : b = 0 := by simpa using hb
      subst hb'
      simp only [toVal, __smtx_model_eval_eq, native_veq, decide_true, __smtx_model_eval_ite]
      have hlookup : M.lookup native_mod_by_zero_id (.FunType .Int .Int) = some fv :=
        Model.lookupSort_lookup hl
      rw [lookup_sound hlookup]
      exact apply_sound ha
    · rename_i hb
      have hb' : b ≠ 0 := by simpa using hb
      cases h
      simp [toVal, __smtx_model_eval_eq, native_veq, hb', __smtx_model_eval_ite,
        __smtx_model_eval_mod_total, native_mod_total]
  · -- `div_total`
    rename_i a b
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.div_total) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) x) y)
      = SmtTerm.div_total (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    simp only [Option.some.injEq] at h
    cases h
    rfl
  · -- `mod_total`
    rename_i a b
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.mod_total) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) x) y)
      = SmtTerm.mod_total (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    simp only [Option.some.injEq] at h
    cases h
    rfl
  · -- `/` by zero
    rename_i a b
    split at h
    · rename_i hb
      have hs : cs.size = 2 := by simpa using hlen
      rw [toList_two hs] at hv
      obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
      obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
      rw [toSmt_bin (op := UserOp.qdiv) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) x) y)
        = SmtTerm.qdiv (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
      simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
      simp only [Option.some.injEq] at h
      obtain ⟨fv, hl, ha⟩ := Option.bind_eq_some_iff.1 h
      have hb' : b = 0 := by simpa using hb
      subst hb'
      simp only [toVal, __smtx_to_real_coerce, __smtx_model_eval_eq, native_veq, native_mk_real,
        __smtx_model_eval_ite]
      simp only [Rat.cast_zero, Int.cast_zero, Int.cast_one, zero_div, decide_true]
      have hlookup : M.lookup native_qdiv_by_zero_id (.FunType .Real .Real) = some fv :=
        Model.lookupSort_lookup hl
      rw [lookup_sound hlookup]
      exact apply_sound ha
    · cases h
  · cases h


/-- The evaluation at fuel `n` is sound. -/
def EvOk (M : Model) (n : Nat) : Prop :=
  ∀ env t S, MemoOk M env S → MemoOk M env (M.ev env n t S).2 ∧ ∀ v, (M.ev env n t S).1 = some v → __smtx_model_eval (toSmtModelE M env) t.toSmt = toVal v

omit [LogosFacts] in
omit [LogosFacts] in
theorem seq_len_eq {v : MVal} {T : ModelElement} {l : List MVal} (h : v.seqElems = some (T, l)) :
    __smtx_model_eval_str_len (toVal v) = .Numeral l.length := by
  rw [toVal_seqElems h]
  simp [__smtx_model_eval_str_len, unpack_pack, native_seq_len]

omit [LogosFacts] in
theorem seq_extract_eq {v : MVal} {T : ModelElement} {l : List MVal} (h : v.seqElems = some (T, l)) (i n : Int) :
    __smtx_model_eval_str_substr (toVal v) (.Numeral i) (.Numeral n) = toVal (.mkSeq T (Model.seqExtract l i n)) := by
  rw [toVal_seqElems h, (toVal_mkSeq _ _).1]
  simp only [__smtx_model_eval_str_substr, unpack_pack, elem_pack, native_seq_extract, Model.seqExtract, List.length_map]
  split <;> simp [List.map_take, List.map_drop]

omit [LogosFacts] in
theorem isRe_seqElems {v : MVal} {T : ModelElement} {l : List MVal} (h : v.seqElems = some (T, l)) : v.isRe = false := by
  rw [seqElems_eq h]; cases l <;> rfl

omit [LogosFacts] in
theorem seq_nth_eq (T : SmtType) : ∀ (l : List MVal) (i : Int) (d : SmtValue) {r : MVal}, 0 ≤ i →
    l[i.toNat]? = some r → __smtx_seq_value_nth (native_pack_seq T (l.map toVal)) i d = toVal r
  | [], i, d, r, _, h => by simp at h
  | e :: l, i, d, r, hi, h => by
    simp only [List.map_cons, native_pack_seq]
    rcases eq_or_lt_of_le hi with rfl | hi
    · simp at h; subst h; rw [__smtx_seq_value_nth]
    · have hne : i ≠ 0 := by omega
      rw [__smtx_seq_value_nth]
      · refine seq_nth_eq T l _ d (by simp [native_zplus, native_zneg]; omega) ?_
        have : i.toNat = (native_zplus i (native_zneg 1)).toNat + 1 := by simp [native_zplus, native_zneg]; omega
        rw [this] at h
        simpa using h
      · exact hne

omit [LogosFacts] in
private theorem seq_nth_oob (T : SmtType) (l : List MVal) (i : Int) (d : SmtValue)
    (h : i < 0 ∨ (l.length : Int) ≤ i) :
    __smtx_seq_value_nth (native_pack_seq T (l.map toVal)) i d = d := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    have hi : i ≠ 0 := by simp at h; omega
    simp only [List.map_cons, native_pack_seq]
    rw [__smtx_seq_value_nth]
    · apply ih
      simp [native_zplus, native_zneg] at h ⊢
      omega
    · exact hi

private theorem defaultSymbol_oob (M : Model) {t : TypeNode} (ht : t.valid = true) :
    defaultSymbol M native_oob_seq_nth_id (Model.oobSeqNthType t.asTy) =
      .Map (seqNthMap t.asTy M.oobSeqNth) := by
  cases he : M.oobSeqNth with
  | cons => simp [defaultSymbol, Model.oobSeqNthType, he]
  | nil =>
    have hw := (t.valid_sound ht).wf
    have hd : __smtx_type_default t.asTy ≠ .NotValue := by
      intro hn
      have hh := (default_ok hw).1
      rw [hn] at hh
      exact t.asTy_ne (by simpa [__smtx_typeof_value] using hh.symm)
    simp [defaultSymbol, he, Model.oobSeqNthType, __smtx_type_default, native_ite, native_veq,
      hd, seqNthMap, seqNthIndexMap, seqNthDefault, hw]

private theorem seqNthIndexMap_lookup (T : SmtType) (i : Int) :
    ∀ entries : List (Int × MVal),
      __smtx_map_lookup (seqNthIndexMap T entries) (.Numeral i) =
        match entries.find? fun (j, v) => j == i && hasValueType v T with
        | some (_, v) => toVal v
        | none => seqNthDefault T
  | [] => by simp [seqNthIndexMap, __smtx_map_lookup]
  | (j, v) :: rest => by
    by_cases ht : hasValueType v T = true
    · simp only [seqNthIndexMap, ht, ↓reduceIte]
      have hc := (seqNthIndexMap_ok T rest).1
      by_cases hi : j = i
      · subst j
        rw [LogosFacts.map_lookup_update_same univ _ _ _ hc]
        simp [ht]
      · rw [LogosFacts.map_lookup_update_other univ _ _ _ _ hc (by simp [native_veq, hi])]
        simpa [List.find?_cons, hi] using seqNthIndexMap_lookup T i rest
    · simpa [seqNthIndexMap, ht, List.find?_cons] using seqNthIndexMap_lookup T i rest

private theorem seqNthMap_lookup (T : SmtType) (s : MVal) :
    ∀ entries : List (MVal × List (Int × MVal)),
      __smtx_map_lookup (seqNthMap T entries) (toVal s) =
        .Map (seqNthIndexMap T (((entries.find? fun (w, _) =>
          hasValueType w (.Seq T) && w.veq s).map Prod.snd).getD []))
  | [] => by simp [seqNthMap, __smtx_map_lookup]
  | (w, indexes) :: rest => by
    by_cases ht : hasValueType w (.Seq T) = true
    · simp only [seqNthMap, ht, ↓reduceIte]
      have hc := (seqNthMap_ok T rest).1
      by_cases hw : w.veq s = true
      · simp [ht, hw]
        rw [← (veq_iff _ _).1 hw]
        exact LogosFacts.map_lookup_update_same univ _ _ _ hc
      · rw [LogosFacts.map_lookup_update_other univ _ _ _ _ hc (by simp [veq_toVal, hw])]
        simpa [List.find?_cons, hw] using seqNthMap_lookup T s rest
    · simpa [seqNthMap, ht, List.find?_cons] using seqNthMap_lookup T s rest

private theorem evalOobSeqNth_sound (M : Model) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : Vals M env cs.toList vs) (h : M.evalOobSeqNth k vs = some r) :
    __smtx_model_eval (toSmtModelE M env) (Node.app (.kind k) cs).toSmt = toVal r := by
  unfold Model.evalOobSeqNth at h
  split at h
  · rename_i s i
    have hs : cs.size = 2 := by simpa using hv.length_eq
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    cases hseq : s.seqElems with
    | none => simp [hseq] at h
    | some pair =>
      rcases pair with ⟨T, es⟩
      simp only [hseq, lookupOobSeqNth_eq] at h
      revert h
      let P := (0 ≤ i && i.toNat < es.length) || s.sort? != some (.sequence T.val) ||
        (M.lookup native_oob_seq_nth_id (Model.oobSeqNthType T.val.asTy)).isSome
      change (if P then none else _) = some r → _
      intro h
      split at h
      · cases h
      · rename_i hguards
        have ht : s.sort? = some (.sequence T.val) := by
          by_contra hn
          exact hguards (by simp [P, hn])
        have hnone : M.lookup native_oob_seq_nth_id (Model.oobSeqNthType T.val.asTy) = none := by
          cases hlookup : M.lookup native_oob_seq_nth_id (Model.oobSeqNthType T.val.asTy)
          · rfl
          · exact (hguards (by simp [P, hlookup])).elim
        have hbound : i < 0 ∨ (es.length : Int) ≤ i := by
          by_cases hi : 0 ≤ i
          · right
            by_contra hn
            have hi' : i.toNat < es.length := by omega
            exact hguards (by simp [P, hi, hi'])
          · left; omega
        have htT := (Bool.and_eq_true_iff.mp T.property).2
        have hmap : native_model_lookup (toSmtModelE M env) native_oob_seq_nth_id (Model.oobSeqNthType T.val.asTy)
            = .Map (seqNthMap T.val.asTy M.oobSeqNth) := by
          simp only [native_model_lookup, model_key, toSmtModelE, Bool.false_eq_true, ↓reduceIte, hnone]
          exact defaultSymbol_oob M htT
        have hst : __smtx_typeof_seq_value (native_pack_seq T.val.asTy (es.map toVal)) = .Seq T.val.asTy := by
          have hh := typeof_toVal s
          rw [toVal_seqElems hseq] at hh
          exact hh.trans (sort_sound ht).2
        rw [toSmt_bin (op := UserOp.seq_nth) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.seq_nth) x) y)
          = SmtTerm.seq_nth (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
        simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1, toVal_seqElems hseq]
        simp only [toVal, __smtx_seq_nth, hst, __smtx_seq_nth_wrong]
        rw [seq_nth_oob _ _ _ _ hbound, ← Model.oobSeqNthType, hmap]
        simp only [__smtx_map_select]
        have he := hasValueType_eq (Bool.and_eq_true_iff.mp T.property).2
        have hu := hasValueType_eq (T := .sequence T.val) T.property
        simp only [TypeNode.asTy] at hu
        rw [← toVal_seqElems hseq, seqNthMap_lookup]
        simp only [seqNthIndexMap_lookup, hu, he, seqNthDefault, (T.val.valid_sound htT).wf, ↓reduceIte]
        split at h
        · rename_i hfound
          cases h
          rw [hfound]
        · rename_i hmissing
          rw [hmissing]
          exact (canonicalDefault_sound h).symm
  · cases h

theorem evList_sound (M : Model) (n : Nat) (IH : EvOk M n) : ∀ (l : List Node) (S : Model.Memo),
    MemoOk M env S → MemoOk M env (M.evList env n l S).2 ∧ ∀ vs, (M.evList env n l S).1 = some vs → Vals M env l vs
  | [], S, hS => by
    rw [Model.evList]
    exact ⟨hS, fun vs h => by cases h; exact .nil⟩
  | c :: cs, S, hS => by
    rw [Model.evList]
    obtain ⟨hS1, hv1⟩ := IH env c S hS
    rcases e1 : M.ev env n c S with ⟨r1, S1⟩
    rw [e1] at hS1 hv1
    try dsimp only
    cases r1 with
    | none => exact ⟨hS1, fun vs h => by cases h⟩
    | some v =>
      dsimp only
      obtain ⟨hS2, hv2⟩ := evList_sound M n IH cs S1 hS1
      rcases e2 : M.evList env n cs S1 with ⟨r2, S2⟩
      rw [e2] at hS2 hv2
      try dsimp only
      cases r2 with
      | none => exact ⟨hS2, fun vs h => by cases h⟩
      | some vs => exact ⟨hS2, fun vs' h => by cases h; exact .cons (hv1 v rfl) (hv2 vs rfl)⟩

omit [LogosFacts] in
theorem mem_dedupVals {v : MVal} : ∀ {l : List MVal}, v ∈ Model.dedupVals l → v ∈ l
  | [], h => by simp [Model.dedupVals] at h
  | w :: ws, h => by
    simp only [Model.dedupVals] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupVals h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_dedupVals h)

omit [LogosFacts] in
theorem candidates_ty {M : Model} {T : TypeNode} {v : MVal} (h : v ∈ M.candidates T) :
    T.valid = true ∧ v.ty = tyS T := by
  unfold Model.candidates at h
  split at h
  · cases h
  · rename_i ht
    have valid : T.valid = true := by simpa using ht
    exact ⟨valid, matchesSort_ty valid (List.mem_filter.1 (mem_dedupVals h)).2⟩

omit [LogosFacts] in
/-- The Logos translation of a chain of `exists` binders. -/
theorem eval_exists_cons (N : SmtModel) (s : native_String) (T : SmtType) (b : SmtTerm) (w : SmtValue)
    (hty : __smtx_typeof_value w = T) (hc : __smtx_value_canonical N.usortDom w = true)
    (hb : __smtx_model_eval (native_model_push N s T w) b = SmtValue.Boolean true) :
    __smtx_model_eval N (SmtTerm.exists s T b) = SmtValue.Boolean true := by
  rw [__smtx_model_eval.eq_def]
  simp only
  split
  · rfl
  · rename_i hn; exact absurd ⟨w, hty, hc, hb⟩ hn

/-- The goal of the witnesses: the body, or its negation. -/
def witnessGoal (pol : Bool) (body : Node) : SmtTerm := if pol then body.toSmt else SmtTerm.not body.toSmt

/-- **An operator of sequences has its value.** -/
theorem combineSeq_sound (N : SmtModel) {k : Kind} {cs : Array Node} {vs : List MVal} {r : MVal}
    (hv : ValsIn N cs.toList vs) (h : Model.combineSeq k vs = some r) :
    __smtx_model_eval N (Node.app (.kind k) cs).toSmt = toVal r := by
  have hlen : cs.size = vs.length := by simpa using hv.length_eq
  unfold Model.combineSeq at h
  split at h
  · -- `seq.unit`
    simp only [MVal.elementSort_eq, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨E, ⟨T, ht, he⟩, rfl⟩ := h
    obtain rfl := element_of he
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_un (op := UserOp.seq_unit) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.seq_unit) x)
      = SmtTerm.seq_unit (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, h0, toVal_qcons, typeof_toVal, (sort_sound ht).2]
    rfl
  · -- `seq.len`
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, rfl⟩ := h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_un (op := UserOp.str_len) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_len) x)
      = SmtTerm.str_len (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, h0, toVal_seqElems hl]
    simp [__smtx_model_eval_str_len, unpack_pack, native_seq_len, toVal]
  · -- `seq.rev`
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, rfl⟩ := h
    have hs : cs.size = 1 := by simpa using hlen
    rw [toList_one hs] at hv
    obtain ⟨h0, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_un (op := UserOp.str_rev) rfl hs, show ∀ x, __eo_to_smt (Term.Apply (Term.UOp UserOp.str_rev) x)
      = SmtTerm.str_rev (__eo_to_smt x) from fun _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, h0, toVal_seqElems hl, (toVal_mkSeq _ _).1]
    simp only [__smtx_model_eval_str_rev, unpack_pack, elem_pack, native_seq_rev, List.map_reverse]
  · -- `seq.nth`
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, h⟩ := h
    split at h
    · rename_i i hi
      have hs : cs.size = 2 := by simpa using hlen
      rw [toList_two hs] at hv
      obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
      obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
      rw [toSmt_bin (op := UserOp.seq_nth) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.seq_nth) x) y)
        = SmtTerm.seq_nth (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
      simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1, toVal_seqElems hl]
      simp only [toVal, __smtx_seq_nth]
      exact seq_nth_eq _ _ _ _ hi h
    · cases h
  · -- `seq.extract`
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, rfl⟩ := h
    have hs : cs.size = 3 := by simpa using hlen
    rw [toList_three hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_tern (op := UserOp.str_substr) rfl hs, show ∀ x y z,
      __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) x) y) z)
        = SmtTerm.str_substr (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2]
    exact seq_extract_eq hl _ _
  · -- `seq.at`
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, rfl⟩ := h
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.str_at) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) x) y)
      = SmtTerm.str_at (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    exact seq_extract_eq hl _ 1
  · -- `seq.update`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, rfl⟩ := h
    have hs : cs.size = 3 := by simpa using hlen
    rw [toList_three hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_tern (op := UserOp.str_update) rfl hs, show ∀ x y z,
      __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) x) y) z)
        = SmtTerm.str_update (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2, toVal_seqElems hl, toVal_seqElems hm,
      (toVal_mkSeq _ _).1]
    simp only [toVal, __smtx_model_eval_str_update, unpack_pack, elem_pack, native_seq_update, Model.seqUpdate,
      List.length_map]
    congr 2
    split <;> simp [List.map_take, List.map_drop]
  · -- `seq.prefixof`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, rfl⟩ := h
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.str_prefixof) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) x) y)
      = SmtTerm.str_prefixof (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    simp only [__smtx_model_eval_str_prefixof, seq_len_eq hl, seq_extract_eq hm]
    rw [eval_eq_toVal _ _ (by simp [isRe_seqElems hl])]
    rfl
  · -- `seq.suffixof`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, rfl⟩ := h
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.str_suffixof) rfl hs, show ∀ x y, __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) x) y)
      = SmtTerm.str_suffixof (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl, __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1]
    simp only [__smtx_model_eval_str_suffixof, seq_len_eq hl, seq_len_eq hm, __smtx_model_eval__, native_zplus, native_zneg,
      seq_extract_eq hm]
    rw [eval_eq_toVal _ _ (by simp [isRe_seqElems hl])]
    rfl
  · -- `seq.contains`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, rfl⟩ := h
    have hs : cs.size = 2 := by simpa using hlen
    rw [toList_two hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_bin (op := UserOp.str_contains) rfl hs, show ∀ x y,
      __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) x) y) =
        SmtTerm.str_contains (__eo_to_smt x) (__eo_to_smt y) from fun _ _ => rfl,
      __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, h0, h1,
      toVal_seqElems hl, toVal_seqElems hm]
    simp only [__smtx_model_eval_str_contains, unpack_pack, native_seq_contains,
      SequencePattern.indexOf_toS toVal veq_iff, toVal]
  · -- `seq.indexof`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, rfl⟩ := h
    have hs : cs.size = 3 := by simpa using hlen
    rw [toList_three hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_tern (op := UserOp.str_indexof) rfl hs, show ∀ x y z,
      __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) x) y) z) =
        SmtTerm.str_indexof (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl,
      __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2,
      toVal_seqElems hl, toVal_seqElems hm]
    simp only [toVal, __smtx_model_eval_str_indexof, unpack_pack, SequencePattern.indexOf_toS toVal veq_iff]
  · -- `seq.replace`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, V, ns, hn, rfl⟩ := h
    have hs : cs.size = 3 := by simpa using hlen
    rw [toList_three hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_tern (op := UserOp.str_replace) rfl hs, show ∀ x y z,
      __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) x) y) z) =
        SmtTerm.str_replace (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl,
      __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2,
      toVal_seqElems hl, toVal_seqElems hm, toVal_seqElems hn, (toVal_mkSeq _ _).1]
    simp only [__smtx_model_eval_str_replace, unpack_pack, elem_pack,
      SequencePattern.replace_toS toVal veq_iff]
  · -- `seq.replace_all`
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨T, l, hl, U, m, hm, V, ns, hn, rfl⟩ := h
    have hs : cs.size = 3 := by simpa using hlen
    rw [toList_three hs] at hv
    obtain ⟨h0, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h1, hv⟩ := List.forall₂_cons.1 hv
    obtain ⟨h2, -⟩ := List.forall₂_cons.1 hv
    rw [toSmt_tern (op := UserOp.str_replace_all) rfl hs, show ∀ x y z,
      __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) x) y) z) =
        SmtTerm.str_replace_all (__eo_to_smt x) (__eo_to_smt y) (__eo_to_smt z) from fun _ _ _ => rfl,
      __smtx_model_eval.eq_def]
    simp only; rw [← Node.toSmt, ← Node.toSmt, ← Node.toSmt, h0, h1, h2,
      toVal_seqElems hl, toVal_seqElems hm, toVal_seqElems hn, (toVal_mkSeq _ _).1]
    simp only [__smtx_model_eval_str_replace_all, unpack_pack, elem_pack,
      SequencePattern.replaceAll_toS toVal veq_iff]
  · cases h

private theorem witnessWith_sound (M : Model) (n : Nat) (IH : EvOk M n) (pol : Bool) (body : Node)
    (levels : Model.WitnessLevels) :
    ∀ (vs : List Node) (env env' : Model.Env) (depth : Nat), M.witnessWith env n pol body levels depth vs = some env' →
      __smtx_model_eval (toSmtModelE M env)
        (__eo_to_smt_exists (eoList (vs.map Node.toEo)) (witnessGoal pol body)) = SmtValue.Boolean true
  | [], env, env', _, h => by
    unfold Model.witnessWith at h
    obtain ⟨-, hv⟩ := IH env body {} (memoOk_empty M env)
    rcases e : (M.ev env n body {}).1 with _ | r
    · rw [e] at h; cases h
    · rw [e] at h
      cases r with
      | bool b =>
        dsimp only at h
        split at h
        · rename_i hb
          have hb : b = pol := by simpa using hb
          subst hb
          have hev := hv _ e
          simp only [List.map_nil, eoList, __eo_to_smt_exists, witnessGoal]
          cases b with
          | true => simpa [toVal] using hev
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [__smtx_model_eval.eq_def]
            simp only
            rw [hev]; rfl
        · cases h
      | _ => cases h
  | .boundVar x T :: rest, env, env', depth, h => by
    unfold Model.witnessWith at h
    dsimp only at h
    split at h
    · cases h
    obtain ⟨v, hmem, hw⟩ := List.exists_of_findSome?_eq_some h
    have ih := witnessWith_sound M n IH pol body levels rest _ _ (depth + 1) hw
    obtain ⟨ht, hv⟩ := candidates_ty hmem
    rw [← toSmtModelE_push _ _ _ _ _ ht] at ih
    simp only [List.map_cons, eoList]
    rw [show (Node.boundVar x T).toEo = Term.Var (Term.String (native_string_lit x)) T.toEo by rw [Node.toEo]]
    simp only [__eo_to_smt_exists, ← tyS_eq]
    exact eval_exists_cons _ _ _ _ _ (by rw [typeof_toVal]; exact hv)
      (canonical_toVal v) ih
  | .const _ :: _, _, _, _, h | .var .. :: _, _, _, _, h
  | .skolem .. :: _, _, _, _, h | .app .. :: _, _, _, _, h => by
    unfold Model.witnessWith at h; cases h

theorem witness_sound (M : Model) (n : Nat) (IH : EvOk M n) (pol : Bool) (body : Node)
    (vs : List Node) (env env' : Model.Env) (h : M.witness env n pol body vs = some env') :
    __smtx_model_eval (toSmtModelE M env)
      (__eo_to_smt_exists (eoList (vs.map Node.toEo)) (witnessGoal pol body)) = SmtValue.Boolean true := by
  unfold Model.witness at h
  exact witnessWith_sound M n IH pol body _ vs env env' 0 h

theorem quant_sound (M : Model) (n : Nat) (IH : EvOk M n) (k : Kind) (cs : Array Node) (v : MVal)
    (hk : (k == .FORALL || k == .EXISTS) = true) (h : M.quant env n (k == .EXISTS) cs = some v) :
    __smtx_model_eval (toSmtModelE M env) (Node.app (.kind k) cs).toSmt = toVal v := by
  unfold Model.quant at h
  split at h
  · rename_i vs body hcs
    split at h
    · rename_i hif
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at hif
      obtain ⟨hne, env', hw⟩ := hif
      have ih := witnessWith_sound M n IH _ body _ vs.toList env env' 0 hw
      obtain ⟨a, rest, hvs⟩ : ∃ a rest, vs.toList = a :: rest := by
        cases e : vs.toList with
        | nil =>
          have : vs = #[] := Array.toList_eq_nil_iff.1 e
          subst this; simp at hne
        | cons a rest => exact ⟨a, rest, rfl⟩
      have hbvl : (Node.app (.kind .BOUND_VAR_LIST) vs).toEo = eoList (vs.toList.map Node.toEo) := by
        rw [Node.toEo_app]; rfl
      unfold Node.toSmt at ih ⊢
      rw [Node.toEo_app, hcs]
      simp only [List.map_cons, List.map_nil]
      rw [hbvl]
      rw [hvs] at ih ⊢
      simp only [List.map_cons, eoList] at ih ⊢
      simp only [Bool.or_eq_true, beq_iff_eq] at hk
      rcases hk with rfl | rfl
      · show __smtx_model_eval _ (__eo_to_smt (eoApp2 UserOp.forall _ _)) = _
        simp only [eoApp2, __eo_to_smt]
        rw [__smtx_model_eval.eq_def]
        simp only [witnessGoal, show (Kind.FORALL == Kind.EXISTS) = false from rfl, Bool.false_eq_true,
          ↓reduceIte, Node.toSmt] at ih
        simp only
        rw [ih]; rfl
      · show __smtx_model_eval _ (__eo_to_smt (eoApp2 UserOp.exists _ _)) = _
        simp only [eoApp2, __eo_to_smt]
        simp only [witnessGoal, show (Kind.EXISTS == Kind.EXISTS) = true from rfl, ↓reduceIte,
          Node.toSmt] at ih
        rw [ih]; rfl
    · cases h
  · cases h

omit [LogosFacts] in
private theorem eval_ite_selected (N : SmtModel) (cs : Array Node) (hlen : cs.size = 3)
    (p : Bool) (v : SmtValue)
    (hc : __smtx_model_eval N cs[0].toSmt = .Boolean p)
    (hv : __smtx_model_eval N (if p then cs[1] else cs[2]).toSmt = v) :
    __smtx_model_eval N (Node.app (.kind .ITE) cs).toSmt = v := by
  rw [toSmt_ite hlen, eval_ite', hc]
  cases p <;> exact hv

theorem evNode_sound (M : Model) (n : Nat) (IH : EvOk M n) (t : Node) (S : Model.Memo) (hS : MemoOk M env S) :
    MemoOk M env (M.evNode env n t S).2 ∧ ∀ v, (M.evNode env n t S).1 = some v → __smtx_model_eval (toSmtModelE M env) t.toSmt = toVal v := by
  unfold Model.evNode
  split
  · rename_i b
    exact ⟨hS, fun v h => by cases h; exact evalsTo_const _ b⟩
  · rename_i i
    exact ⟨hS, fun v h => by
      cases h; simpa [Node.toSmt, Node.toEo, Const.toEo, toVal] using eval_numeral_term (toSmtModelE M env) i⟩
  · rename_i q
    exact ⟨hS, fun v h => by
      cases h; simpa [Node.toSmt, Node.toEo, Const.toEo, toVal, native_rat_to_real] using
        eval_rational_term (toSmtModelE M env) q⟩
  · rename_i w i
    refine ⟨hS, fun v h => ?_⟩
    unfold MVal.ofBvLiteral at h
    split at h
    · rename_i hw
      cases h
      have hs : (Node.const (.bitVector w i)).toSmt = SmtTerm.Binary w i := by
        unfold Node.toSmt Node.toEo Const.toEo
        rw [__eo_to_smt.eq_def]
      rw [hs, __smtx_model_eval.eq_def]
      simpa [toVal] using And.intro (Int.toNat_of_nonneg hw.1).symm (Int.toNat_of_nonneg hw.2.1).symm
    · cases h
  · rename_i w
    refine ⟨hS, fun v h => ?_⟩
    dsimp only at h
    split at h
    · rename_i hw
      cases h
      have hid : w.map MVal.clampChar = w := by
        rw [List.all_eq_true] at hw
        conv_rhs => rw [← List.map_id w]
        apply List.map_congr_left
        intro c hc
        have := hw c hc
        simp only [decide_eq_true_eq] at this
        simp [MVal.clampChar, this]
      have e : (Node.const (.string w)).toSmt = SmtTerm.String w := by
        simp only [Node.toSmt, Node.toEo, Const.toEo]
        rfl
      rw [e, __smtx_model_eval.eq_def]
      simp only [toVal, hid]
    · cases h
  · -- an empty sequence
    rename_i T
    refine ⟨hS, fun v h => ?_⟩
    rw [Node.toSmt, Node.toEo]
    exact seqEmptyValue_sound _ T h
  · rename_i T
    refine ⟨hS, fun v h => ?_⟩
    obtain ⟨E, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := element_of ht
    have he := E.val.valid_sound (Bool.and_eq_true_iff.mp E.property).2
    have eq : (Node.const (.emptySet E.val)).toSmt = SmtTerm.set_empty E.val.asTy := by
      simp only [Node.toSmt, Node.toEo, Const.toEo]
      rw [show (TypeNode.set E.val).toEo = Term.Apply (Term.UOp UserOp.Set) E.val.toEo from rfl]
      simp only [__eo_to_smt, __eo_to_smt_type, he.translation]
      simp [__smtx_typeof_guard, native_ite, native_Teq, TypeNode.asTy_ne, __eo_to_smt_set_empty]
    rw [eq, __smtx_model_eval.eq_def]
    rfl
  · exact ⟨hS, fun v h => eval_var h⟩
  · exact ⟨hS, fun v h => eval_boundVar (Model.Env.boundVar_lookup h)⟩
  · -- a purification skolem
    rename_i cs
    split
    · rename_i x hcs
      have hc : cs = #[x] := by rcases cs with ⟨l⟩; simp only at hcs; subst hcs; rfl
      subst hc
      obtain ⟨hS1, hv1⟩ := IH env x S hS
      refine ⟨hS1, fun v h => ?_⟩
      have e : (Node.skolem .PURIFY #[x]).toSmt = SmtTerm._at_purify x.toSmt := by
        unfold Node.toSmt; rw [Node.toEo]; rfl
      rw [e, __smtx_model_eval.eq_def]
      exact hv1 v h
    · exact ⟨hS, fun v h => by cases h⟩
  · rename_i cs
    split
    · rename_i c a b hcs
      have hc : cs = #[c, a, b] := by rcases cs with ⟨l⟩; simp only at hcs; subst hcs; rfl
      subst hc
      obtain ⟨hS1, hv⟩ := IH env c S hS
      split
      · rename_i p S1 e
        rw [e] at hS1 hv
        obtain ⟨hS2, hb⟩ := IH env (if p then a else b) S1 hS1
        exact ⟨hS2, fun v h => eval_ite_selected _ #[c, a, b] rfl p _ (hv _ rfl) (hb v h)⟩
      · rename_i r S1 _ e
        rw [e] at hS1
        exact ⟨hS1, fun v h => by cases h⟩
    · exact ⟨hS, fun v h => by cases h⟩
  · rename_i cs
    split
    · rename_i hty
      obtain ⟨hS1, hv1⟩ := evList_sound M n IH cs.toList S hS
      rcases e1 : M.evList env n cs.toList S with ⟨r1, S1⟩
      rw [e1] at hS1 hv1
      try dsimp only
      cases r1 with
      | none => exact ⟨hS1, fun v h => by cases h⟩
      | some vs =>
        refine ⟨hS1, fun v h => ?_⟩
        dsimp only at h
        split at h
        · rename_i h2
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
          exact distinct_sound M (hv1 vs rfl) hty h2.1 h2.2
        · cases h
    · exact ⟨hS, fun v h => by cases h⟩
  · rename_i k cs _ _
    split
    · rename_i hk
      exact ⟨hS, fun v h => quant_sound M n IH k cs v hk h⟩
    obtain ⟨hS1, hv1⟩ := evList_sound M n IH cs.toList S hS
    rcases e1 : M.evList env n cs.toList S with ⟨r1, S1⟩
    rw [e1] at hS1 hv1
    try dsimp only
    cases r1 with
    | none => exact ⟨hS1, fun v h => by cases h⟩
    | some vs =>
      dsimp only
      cases hq : Model.combineSeq k vs with
      | some r =>
        exact ⟨hS1, fun v h => by cases h; exact combineSeq_sound _ (hv1 vs rfl) hq⟩
      | none =>
        cases hq' : M.evalOobSeqNth k vs with
        | some r =>
          exact ⟨hS1, fun v h => by cases h; exact evalOobSeqNth_sound M (hv1 vs rfl) hq'⟩
        | none =>
          refine ⟨hS1, fun v h => ?_⟩
          dsimp only at h
          cases hd : M.divMod? k vs with
          | none =>
            rw [hd] at h
            exact combine_sound M (hv1 vs rfl) h
          | some o =>
            rw [hd] at h
            simp only [Option.getD_some] at h
            exact divMod_sound M (hv1 vs rfl) (by rw [hd, h])
  · rename_i k is cs
    obtain ⟨hS1, hv1⟩ := evList_sound M n IH cs.toList S hS
    rcases e1 : M.evList env n cs.toList S with ⟨r1, S1⟩
    rw [e1] at hS1 hv1
    try dsimp only
    cases r1 with
    | none => exact ⟨hS1, fun v h => by cases h⟩
    | some vs => exact ⟨hS1, fun v h => combineIdx_sound_in _ (hv1 vs rfl) h⟩
  · rename_i f T cs
    cases hf : M.const f T with
    | none => exact ⟨hS, fun v h => by cases h⟩
    | some fv =>
      dsimp only
      obtain ⟨hS1, hv1⟩ := evList_sound M n IH cs.toList S hS
      rcases e1 : M.evList env n cs.toList S with ⟨r1, S1⟩
      rw [e1] at hS1 hv1
      try dsimp only
      cases r1 with
      | none => exact ⟨hS1, fun v h => by cases h⟩
      | some vs =>
        refine ⟨hS1, fun v h => ?_⟩
        dsimp only at h
        split at h
        · cases h
        · rename_i hne
          have hvs := hv1 vs rfl
          have hlen : 1 ≤ cs.size := by
            have := hvs.length_eq
            cases vs with
            | nil => simp at hne
            | cons => simp at this; omega
          rw [toSmt_apply_uf f T cs hlen]
          refine applyAll_sound vs _ _ fv v ?_ (Or.inl ⟨_, _, toSmt_var f T⟩) (eval_var hf) h
          exact (List.forall₂_map_left_iff).2 hvs
  · -- a constructor applied
    rename_i T idx cs
    split
    · exact ⟨hS, fun v h => by cases h⟩
    · rename_i D hc
      obtain ⟨a, d, hd, rfl, rfl⟩ := userDatatype_spec hc
      obtain ⟨hS1, hv1⟩ := evList_sound M n IH cs.toList S hS
      rcases e1 : M.evList env n cs.toList S with ⟨r1, S1⟩
      rw [e1] at hS1 hv1
      try dsimp only
      cases r1 with
      | none => exact ⟨hS1, fun v h => by cases h⟩
      | some vs =>
        refine ⟨hS1, fun v h => ?_⟩
        dsimp only at h
        split at h
        · cases h
        rename_i hna
        cases h
        have he : DHead (Node.const (.dtCons (.datatype a d) idx)).toEo := by
          rw [Node.toEo]
          exact DHead.dtcons (native_string_lit a) d.toEo idx
        rw [toSmt_cons _ cs he, dtCons_toSmt hd]
        refine eval_chain M vs _ _ _ ((List.forall₂_map_left_iff).2 (hv1 vs rfl))
          (Or.inl ⟨_, _, _, rfl⟩) (Or.inl ⟨_, _, rfl⟩) ?_ ?_
        · rw [__smtx_model_eval.eq_def]; rfl
        · intro w hw
          simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hna
          exact hna w hw
  · -- a tester applied
    rename_i T idx cs
    split
    · rename_i D x hc hcs
      obtain ⟨a, d, hd, rfl, rfl⟩ := userDatatype_spec hc
      obtain ⟨hS1, hv1⟩ := IH env x S hS
      rcases e1 : M.ev env n x S with ⟨r1, S1⟩
      rw [e1] at hS1 hv1
      try dsimp only
      cases r1 with
      | none => exact ⟨hS1, fun v h => by cases h⟩
      | some w =>
        refine ⟨hS1, fun v h => ?_⟩
        cases h
        rw [toSmt_tester _ x cs hcs, dtCons_toSmt hd]
        show __smtx_model_eval _ (SmtTerm.Apply (SmtTerm.DtTester (native_string_lit a) (__eo_to_smt_datatype_decl d.toEo) idx) _) = _
        rw [__smtx_model_eval.eq_def]
        simp only [__smtx_model_eval_dt_tester, hv1 w rfl, toVal_head]
        rw [show SmtValue.DtCons (native_string_lit a) (__eo_to_smt_datatype_decl d.toEo) idx =
              toVal (.dtc ⟨.datatype a d, hd, rfl⟩ idx) from rfl, veq_toVal, veq_dtc]
        rfl
    · exact ⟨hS, fun v h => by cases h⟩
  · -- a selector applied
    rename_i T idx jdx cs
    split
    · rename_i D fields x hc hfields hcs
      obtain ⟨a, d, hd, rfl, rfl⟩ := userDatatype_spec hc
      have he : (Node.const (.dtSel (.datatype a d) idx jdx)).toEo =
          Term.DtSel (native_string_lit a) d.toEo idx jdx := by rw [Node.toEo]; rfl
      obtain ⟨hS1, hv1⟩ := IH env x S hS
      rcases e1 : M.ev env n x S with ⟨r1, S1⟩
      rw [e1] at hS1 hv1
      try dsimp only
      cases r1 with
      | none => exact ⟨hS1, fun v h => by cases h⟩
      | some w =>
        refine ⟨hS1, fun v h => ?_⟩
        dsimp only at h
        rw [toSmt_selector _ x cs hcs he, dtSel_toSmt hd]
        rw [__smtx_model_eval.eq_def]
        simp only [__smtx_model_eval_dt_sel, hv1 w rfl, toVal_head, native_ite]
        rw [show SmtValue.DtCons (native_string_lit a) (__eo_to_smt_datatype_decl d.toEo) idx =
              toVal (.dtc ⟨.datatype a d, hd, rfl⟩ idx) from rfl, veq_toVal, veq_dtc]
        split at h
        · rename_i hh
          simp only [hh, ↓reduceIte]
          rw [Node.dt_arity hd hfields]
          exact toVal_argNth _ _ _ h
        · rename_i hh
          simp only [hh, Bool.false_eq_true, ↓reduceIte]
          cases hl : M.lookupWrongSel (.datatype a d) idx jdx with
          | none => simp [hl] at h
          | some fv =>
            simp only [hl, Option.bind_some] at h
            rw [lookup_sound (lookupWrongSel_eq hd hl)]
            exact apply_sound h
    · exact ⟨hS, fun v h => by cases h⟩
  · -- a nullary constructor
    rename_i T idx
    refine ⟨hS, fun v h => ?_⟩
    cases hc : Model.userDatatype? T with
    | none => simp [hc] at h
    | some D =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨a, d, hd, rfl, rfl⟩ := userDatatype_spec hc
      rw [dtCons_toSmt hd, __smtx_model_eval.eq_def]; rfl
  · exact ⟨hS, fun v h => by cases h⟩

/-- **The evaluation is sound**, at every fuel. -/
theorem ev_sound (M : Model) : ∀ n, EvOk M n
  | 0 => fun env t S hS => by
    rw [Model.ev]
    exact ⟨hS, fun v h => by cases h⟩
  | n + 1 => fun env t S hS => by
    rw [Model.ev]
    split
    · rename_i w hw
      exact ⟨hS, fun v h => hS t v (by dsimp only at h; rw [hw, h])⟩
    · obtain ⟨hS1, hv1⟩ := evNode_sound M n (ev_sound M n) t S hS
      rcases e1 : M.evNode env n t S with ⟨r, S1⟩
      rw [e1] at hS1 hv1
      exact ⟨memoOk_insert hS1 hv1, hv1⟩

omit [LogosFacts] in
theorem eval_andChain_true_in (N : SmtModel) : ∀ (xs : List Term),
    (∀ x ∈ xs, __smtx_model_eval N (__eo_to_smt x) = SmtValue.Boolean true) →
    __smtx_model_eval N (__eo_to_smt (andChain xs)) = SmtValue.Boolean true
  | [], _ => eval_true _
  | x :: xs, h => by
    rw [toSmt_andChain_cons, eval_and, h x (by simp), eval_andChain_true_in N xs (fun y hy => h y (by simp [hy]))]
    rfl

omit [LogosFacts] in
theorem eval_andChain_true (M : Model) (xs : List Term)
    (h : ∀ x ∈ xs, __smtx_model_eval (toSmtModel M) (__eo_to_smt x) = SmtValue.Boolean true) :
    __smtx_model_eval (toSmtModel M) (__eo_to_smt (andChain xs)) = SmtValue.Boolean true :=
  eval_andChain_true_in (toSmtModel M) xs h

omit [LogosFacts] in
theorem vals_true {M : Model} : ∀ {l : List Node} {vs : List MVal}, Vals M [] l vs →
    (∀ v ∈ vs, v = .bool true) → ∀ a ∈ l, __smtx_model_eval (toSmtModel M) a.toSmt = SmtValue.Boolean true
  | _, _, .nil, _ => by simp
  | _, _, .cons h hr, hv => by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · have hb := hv _ (List.mem_cons.2 (Or.inl rfl))
      rw [← toSmtModelE_nil, h, hb]; rfl
    · exact vals_true hr (fun v hv' => hv v (by simp [hv'])) a ha

omit [LogosFacts] in
private theorem checkGoals_sound (M : Model) (P : Node → Prop) (all : Bool)
    (check : Node → Model.Memo → Bool × Model.Memo)
    (hcheck : ∀ t S, MemoOk M [] S →
      MemoOk M [] (check t S).2 ∧ ((check t S).1 = true → P t)) :
    ∀ ts S, MemoOk M [] S →
      MemoOk M [] (Model.checkGoals all check ts S).2 ∧
        ((Model.checkGoals all check ts S).1 = true →
          if all then ∀ t ∈ ts, P t else ∃ t ∈ ts, P t) := by
  intro ts
  induction ts with
  | nil =>
    intro S hS
    cases all <;> simp [Model.checkGoals, hS]
  | cons t ts ih =>
    intro S hS
    obtain ⟨hS1, ht⟩ := hcheck t S hS
    rcases e : check t S with ⟨ok, S1⟩
    rw [e] at hS1 ht
    obtain ⟨hS2, hts⟩ := ih S1 hS1
    cases all <;> cases ok <;>
      simp [Model.checkGoals, e] at *
    · exact ⟨hS2, fun h => Or.inr (hts h)⟩
    · exact ⟨hS1, Or.inl ht⟩
    · exact hS1
    · exact ⟨hS2, fun h => ⟨ht, hts h⟩⟩

private noncomputable def modelBool (N : SmtModel) (t : Node) : Bool :=
  match __smtx_model_eval N t.toSmt with
  | .Boolean b => b
  | _ => false

private theorem modelBool_eval (N : SmtModel) (hN : model_wf N) (t : Node)
    (ht : t.smtType = .Bool) :
    __smtx_model_eval N t.toSmt = .Boolean (modelBool N t) := by
  obtain ⟨b, hb⟩ := LogosFacts.eval_bool N t.toSmt hN ht
  simp [modelBool, hb]

private theorem eval_checkedAnd (N : SmtModel) (hN : model_wf N) :
    ∀ (ts : List Node), (∀ t ∈ ts, t.smtType = .Bool) →
    __smtx_model_eval N (__eo_to_smt (andChain (ts.map Node.toEo))) =
      .Boolean (ts.all (modelBool N)) := by
  intro ts ht
  induction ts with
  | nil => exact eval_true _
  | cons t ts ih =>
    rw [List.map_cons, toSmt_andChain_cons, eval_and]
    change __smtx_model_eval_and (__smtx_model_eval N t.toSmt) _ = _
    rw [modelBool_eval N hN t (ht t (by simp)), ih (fun u hu => ht u (by simp [hu]))]
    rfl

private theorem eval_checkedOr (N : SmtModel) (hN : model_wf N) :
    ∀ (ts : List Node), (∀ t ∈ ts, t.smtType = .Bool) →
    __smtx_model_eval N (__eo_to_smt (orChain (ts.map Node.toEo))) =
      .Boolean (ts.any (modelBool N)) := by
  intro ts ht
  induction ts with
  | nil => exact eval_false _
  | cons t ts ih =>
    rw [List.map_cons, toSmt_orChain_cons, eval_or]
    change __smtx_model_eval_or (__smtx_model_eval N t.toSmt) _ = _
    rw [modelBool_eval N hN t (ht t (by simp)), ih (fun u hu => ht u (by simp [hu]))]
    rfl

omit [LogosFacts] in
private theorem boolChainOk_sound {cs : Array Node} (h : Model.boolChainOk cs = true) :
    2 ≤ cs.size ∧ ∀ t ∈ cs.toList, t.smtType = .Bool := by
  simp only [Model.boolChainOk, Bool.and_eq_true, decide_eq_true_eq,
    Node.allCheckedBool_eq, List.all_eq_true] at h
  exact ⟨h.1, fun t ht => Node.checkedBool_sound (h.2 t ht)⟩

private theorem checkGoalNode_sound (M : Model) (hM : model_wf (toSmtModel M)) (n : Nat)
    (check : Bool → Node → Model.Memo → Bool × Model.Memo)
    (hcheck : ∀ p t S, MemoOk M [] S → MemoOk M [] (check p t S).2 ∧
      ((check p t S).1 = true → __smtx_model_eval (toSmtModel M) t.toSmt = .Boolean p))
    (pol : Bool) (t : Node) (S : Model.Memo) (hS : MemoOk M [] S) :
    MemoOk M [] (M.checkGoalNode n check pol t S).2 ∧
      ((M.checkGoalNode n check pol t S).1 = true →
        __smtx_model_eval (toSmtModel M) t.toSmt = .Boolean pol) := by
  unfold Model.checkGoalNode
  split
  · rename_i cs
    split
    · rename_i hok
      obtain ⟨hsz, hty⟩ := boolChainOk_sound hok
      obtain ⟨hs, hp⟩ := checkGoals_sound M _ pol (check pol) (hcheck pol) cs.toList S hS
      refine ⟨hs, fun h => ?_⟩
      unfold Node.toSmt
      rw [toEo_and cs hsz, eval_checkedAnd _ hM _ hty]
      have hb : ∀ t ∈ cs.toList, __smtx_model_eval (toSmtModel M) t.toSmt = .Boolean pol →
          modelBool (toSmtModel M) t = pol := fun t _ ht => by simp [modelBool, ht]
      cases pol
      · obtain ⟨t, ht, he⟩ := hp h
        exact congrArg SmtValue.Boolean (List.all_eq_false.2 ⟨t, ht, by simp [hb t ht he]⟩)
      · exact congrArg SmtValue.Boolean (List.all_eq_true.2 (fun t ht => hb t ht (hp h t ht)))
    · exact ⟨hS, fun h => by cases h⟩
  · rename_i cs
    split
    · rename_i hok
      obtain ⟨hsz, hty⟩ := boolChainOk_sound hok
      obtain ⟨hs, hp⟩ := checkGoals_sound M _ (!pol) (check pol) (hcheck pol) cs.toList S hS
      refine ⟨hs, fun h => ?_⟩
      unfold Node.toSmt
      rw [toEo_or cs hsz, eval_checkedOr _ hM _ hty]
      have hb : ∀ t ∈ cs.toList, __smtx_model_eval (toSmtModel M) t.toSmt = .Boolean pol →
          modelBool (toSmtModel M) t = pol := fun t _ ht => by simp [modelBool, ht]
      cases pol
      · exact congrArg SmtValue.Boolean (List.any_eq_false.2 (fun t ht => by simp [hb t ht (hp h t ht)]))
      · obtain ⟨t, ht, he⟩ := hp h
        exact congrArg SmtValue.Boolean (List.any_eq_true.2 ⟨t, ht, hb t ht he⟩)
    · exact ⟨hS, fun h => by cases h⟩
  · rename_i cs
    split
    · rename_i hlen
      obtain ⟨hs, hp⟩ := hcheck (!pol) cs[0] S hS
      refine ⟨hs, fun h => ?_⟩
      rw [toSmt_not hlen, eval_not', hp h]
      cases pol <;> rfl
    · exact ⟨hS, fun h => by cases h⟩
  · rename_i cs
    split
    · rename_i hlen
      obtain ⟨hs, hc⟩ := ev_sound M n [] cs[0] S hS
      split
      · rename_i p S1 e
        rw [e] at hs hc
        obtain ⟨hs', hv⟩ := hcheck pol (if p then cs[1] else cs[2]) S1 hs
        exact ⟨hs', fun h => eval_ite_selected _ cs hlen p _
          (by simpa only [toSmtModelE_nil, toVal] using hc _ rfl) (hv h)⟩
      · rename_i r S1 _ e
        rw [e] at hs
        exact ⟨hs, fun h => by cases h⟩
    · exact ⟨hS, fun h => by cases h⟩
  · split
    · exact ⟨hS, fun h => by cases h⟩
    · obtain ⟨hs, hv⟩ := ev_sound M (n + 1) [] t S hS
      rcases e : M.ev [] (n + 1) t S with ⟨v, S1⟩
      rw [e] at hs hv
      exact ⟨hs, fun h => by
        have hv' := hv _ (Model.boolValue_beq_true h)
        simpa only [toSmtModelE_nil, toVal] using hv'⟩

private theorem checkGoal_sound (M : Model) (hM : model_wf (toSmtModel M)) :
    ∀ n pol t S, MemoOk M [] S → MemoOk M [] (M.checkGoal n pol t S).2 ∧
      ((M.checkGoal n pol t S).1 = true →
        __smtx_model_eval (toSmtModel M) t.toSmt = .Boolean pol) := by
  intro n
  induction n with
  | zero => intro pol t S hS; exact ⟨hS, fun h => by cases h⟩
  | succ n ih =>
    intro pol t S hS
    rw [Model.checkGoal]
    split
    · rename_i v h
      refine ⟨hS, fun hv => ?_⟩
      have e := Model.boolValue_beq_true hv
      cases e
      simpa only [toSmtModelE_nil, toVal] using hS t _ h
    · obtain ⟨hs, hp⟩ := checkGoalNode_sound M hM n (M.checkGoal n) ih pol t S hS
      rcases e : M.checkGoalNode n (M.checkGoal n) pol t S with ⟨ok, S1⟩
      rw [e] at hs hp
      cases ok
      · exact ⟨hs, fun h => by cases h⟩
      · refine ⟨memoOk_insert hs (t := t) ?_, hp⟩
        intro v h
        cases h
        simpa only [toSmtModelE_nil, toVal] using hp rfl

/-- The assertions that a model satisfies are true in it. -/
theorem satisfies_mem {M : Model} {as : List Node} (h : M.satisfies as = true) :
    ∀ a ∈ as, __smtx_model_eval (toSmtModel M) a.toSmt = SmtValue.Boolean true := by
  unfold Model.satisfies at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hc⟩, -⟩, he⟩ := h
  exact (checkGoals_sound M _ true _ (checkGoal_sound M (toSmtModel_wf hc ht) _ true) _ _
    (memoOk_empty M [])).2 he

/-- **A model that satisfies the assertions shows that they are
satisfiable**: its Logos model is well formed, and their conjunction is true
in it. -/
theorem satisfies_sound {M : Model} {as : List Node} (h : M.satisfies as = true) :
    model_wf (toSmtModel M) ∧ TrueIn (toSmtModel M) (Preprocess.inputNode as).toEo := by
  have htrue := satisfies_mem h
  unfold Model.satisfies at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hc⟩, -⟩, -⟩ := h
  refine ⟨toSmtModel_wf hc ht, ?_⟩
  unfold TrueIn Preprocess.inputNode Node.mkNode
  rw [toEo_and _ (by simp)]
  apply eval_andChain_true
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  rcases (by simpa using ha : a ∈ as ∨ a = Node.mkTrue) with ha | rfl
  · exact htrue a ha
  · exact evalsTo_const _ true

end Telos.Solver
