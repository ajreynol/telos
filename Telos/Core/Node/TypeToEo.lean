import Telos.Core.Native.SmtGen
import Telos.Core.Node.TypeNode
import Std.Data.HashMap

/-!
# The CPC terms of types

`TypeNode.toEo` defines the CPC translation. The separate `sortTyping` walk
computes the SMT type and validity directly from Telos data. Its agreement
with the translation is proved by `sortTyping_eq`.
-/

open Eo
open Smtm
open SmtEval

namespace Telos

/-- The translated type and its checks as a variable type and as a component
of a larger type. Logos allows additional types at the outermost position. -/
structure SortTyping where
  type : SmtType
  inhabited : Bool
  component : Bool
  wellFormed : Bool

namespace SortTyping

def atomic (T : SmtType) : SortTyping :=
  ⟨T, __smtx_inhabited_type T, __smtx_type_wf_component T, __smtx_type_wf T⟩

def invalid : SortTyping := ⟨.None, false, false, false⟩

def container (wrap : SmtType → SmtType) (e : SortTyping) : SortTyping :=
  if e.type = .None then invalid else ⟨wrap e.type, true, e.component, e.component⟩

def map (i e : SortTyping) : SortTyping :=
  if i.type = .None || e.type = .None then invalid
  else ⟨.Map i.type e.type, e.inhabited, i.component && e.component, i.component && e.component⟩

def function (a r : SortTyping) : SortTyping :=
  if a.type = .None || r.type = .None then invalid
  else ⟨.FunType a.type r.type, true, false, a.component && r.wellFormed⟩

end SortTyping

/-- The datatype names and their inhabitation in an instantiated block. -/
abbrev DatatypeNames := Std.HashMap native_String Bool

/-- A translated part of a declaration, with its field checks and inhabitation
parameterized by the resolution of recursive references. -/
structure DatatypeLayout (α : Type) where
  smt : α
  check : DatatypeNames → Bool
  inhabited : DatatypeNames → Bool

structure DatatypeBlock where
  smt : SmtDatatypeDecl
  names : DatatypeNames
  check : DatatypeNames → Bool
  valid : Thunk Bool

def DatatypeBlock.cons (name : native_String) (dt : DatatypeLayout SmtDatatype) (rest : DatatypeBlock) :
    DatatypeBlock :=
  -- Logos's inhabitation of a declaration resolves its references in the
  -- suffix after that declaration. Compute it once, from that suffix.
  let smt := SmtDatatypeDecl.cons name dt.smt rest.smt
  let names := rest.names.insert name (dt.inhabited rest.names)
  let check (full : DatatypeNames) :=
    dt.check full && (full[name]?.getD false) && rest.check full && !rest.names.contains name
  ⟨smt, names, check, Thunk.mk fun _ => check names⟩

def SortTyping.datatype (s : native_String) (block : DatatypeBlock) : SortTyping :=
  if __eo_to_smt_reserved_datatype_name s then .invalid
  else
    let name := block.names[s]?
    let valid := block.valid.get && name.isSome
    ⟨.Datatype s block.smt, name.getD false, valid, valid⟩

def DatatypeLayout.field (f : SortTyping) (rest : DatatypeLayout SmtDatatypeCons) :
    DatatypeLayout SmtDatatypeCons :=
  match f.type with
  | .TypeRef s => ⟨.cons f.type rest.smt,
      fun full => full.contains s && rest.check full,
      fun suffix => suffix[s]?.getD false && rest.inhabited suffix⟩
  | _ => ⟨.cons f.type rest.smt,
      fun full => f.component && rest.check full,
      fun suffix => f.inhabited && rest.inhabited suffix⟩

mutual

/-- Compute the translated sort and the checks needed by the typing rules
without constructing a CPC term. -/
def TypeNode.sortTyping : TypeNode → SortTyping
  | .boolean => .atomic .Bool
  | .integer => .atomic .Int
  | .real => .atomic .Real
  | .string => .atomic (.Seq .Char)
  | .regExp => .atomic .RegLan
  | .bitVector w => .atomic (native_ite (native_zleq 0 w) (.BitVec (native_int_to_nat w)) .None)
  | .array i e => .map i.sortTyping e.sortTyping
  | .sequence e => .container .Seq e.sortTyping
  | .set e => .container .Set e.sortTyping
  | .function a r => .function a.sortTyping r.sortTyping
  | .sort id => .atomic (.USort id)
  | .datatype s d => .datatype (native_string_lit s) d.smtLayout
  | .typeRef s =>
    let name := native_string_lit s
    .atomic (native_ite (__eo_to_smt_reserved_datatype_name name) .None (.TypeRef name))
  | .unitTuple =>
    let name := native_string_lit "@Tuple"
    .atomic (.Datatype name (.cons name (.sum .unit .null) .nil))
  | .tuple h r =>
    let T := __eo_to_smt_type_tuple h.sortTyping.type r.sortTyping.type
    .atomic (if __smtx_type_wf T then T else .None)

/-- Resolve field references in the entire instantiated declaration. -/
def DtDecl.smtLayout : DtDecl → DatatypeBlock
  | .nil => ⟨.nil, {}, fun _ => true, .pure true⟩
  | .cons s d rest => .cons (native_string_lit s) d.smtLayout rest.smtLayout

def Dt.smtLayout : Dt → DatatypeLayout SmtDatatype
  | .null => ⟨.null, fun _ => true, fun _ => false⟩
  | .sum c rest =>
    let head := c.smtLayout
    let tail := rest.smtLayout
    ⟨.sum head.smt tail.smt, fun full => head.check full && tail.check full,
      fun suffix => head.inhabited suffix || tail.inhabited suffix⟩

def DtCons.smtLayout : DtCons → DatatypeLayout SmtDatatypeCons
  | .unit => ⟨.unit, fun _ => true, fun _ => true⟩
  | .cons f rest => DatatypeLayout.field f.sortTyping rest.smtLayout

end

namespace TypeNode

mutual

def toEo : TypeNode → Term
  | .boolean => Term.Bool
  | .integer => Term.UOp UserOp.Int
  | .real => Term.UOp UserOp.Real
  | .string => Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char)
  | .regExp => Term.UOp UserOp.RegLan
  | .bitVector w => Term.Apply (Term.UOp UserOp.BitVec) (Term.Numeral w)
  | .array i e => Term.Apply (Term.Apply (Term.UOp UserOp.Array) i.toEo) e.toEo
  | .sequence e => Term.Apply (Term.UOp UserOp.Seq) e.toEo
  | .set e => Term.Apply (Term.UOp UserOp.Set) e.toEo
  | .function a r => Term.Apply (Term.Apply Term.FunType a.toEo) r.toEo
  | .sort id => Term.USort id
  | .datatype s d => Term.DatatypeType (native_string_lit s) (DtDecl.toEo d)
  | .typeRef s => Term.DatatypeTypeRef (native_string_lit s)
  | .unitTuple => Term.UOp UserOp.UnitTuple
  | .tuple h rest => Term.Apply (Term.Apply (Term.UOp UserOp.Tuple) h.toEo) rest.toEo

def _root_.Telos.DtDecl.toEo : DtDecl → DatatypeDecl
  | .nil => .nil
  | .cons s d rest => .cons (native_string_lit s) (Dt.toEo d) (DtDecl.toEo rest)

def _root_.Telos.Dt.toEo : Dt → Datatype
  | .null => .null
  | .sum c rest => .sum (DtCons.toEo c) (Dt.toEo rest)

def _root_.Telos.DtCons.toEo : DtCons → DatatypeCons
  | .unit => .unit
  | .cons f rest => .cons (toEo f) (DtCons.toEo rest)

end

theorem containerTyping_eq (wrap : SmtType → SmtType) (T : SmtType)
    (h : wrap = .Seq ∨ wrap = .Set) :
    SortTyping.container wrap (.atomic T) = .atomic (__smtx_typeof_guard T (wrap T)) := by
  rcases h with rfl | rfl <;>
    by_cases hT : T = .None <;>
      simp [SortTyping.container, SortTyping.invalid, SortTyping.atomic, hT, __smtx_typeof_guard,
        __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type,
        native_Teq, native_ite, native_and]

theorem mapTyping_eq (I E : SmtType) :
    SortTyping.map (.atomic I) (.atomic E) =
      .atomic (__smtx_typeof_guard I (__smtx_typeof_guard E (.Map I E))) := by
  by_cases hI : I = .None <;> by_cases hE : E = .None <;>
    simp [SortTyping.map, SortTyping.invalid, SortTyping.atomic, hI, hE, __smtx_typeof_guard,
      __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type,
      native_Teq, native_ite, native_and]
  cases __smtx_inhabited_type E <;> simp

theorem functionTyping_eq (A R : SmtType) :
    SortTyping.function (.atomic A) (.atomic R) =
      .atomic (__smtx_typeof_guard A (__smtx_typeof_guard R (.FunType A R))) := by
  by_cases hA : A = .None <;> by_cases hR : R = .None <;>
    simp [SortTyping.function, SortTyping.invalid, SortTyping.atomic, hA, hR, __smtx_typeof_guard,
      __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type,
      native_Teq, native_ite, native_and]

private def NamesAgree (names : DatatypeNames) (D : SmtDatatypeDecl) : Prop :=
  ∀ s : native_String,
    names.contains s = __smtx_dd_has_dt s D ∧ names[s]?.getD false = __smtx_decl_inhabited s D

private structure LayoutMatches {α : Type} (l : DatatypeLayout α) (smt : α)
    (check inhabited : SmtDatatypeDecl → Bool) : Prop where
  translated : l.smt = smt
  check_eq : ∀ names D, NamesAgree names D → l.check names = check D
  inhabited_eq : ∀ names D, NamesAgree names D → l.inhabited names = inhabited D

private structure BlockMatches (b : DatatypeBlock) (D : SmtDatatypeDecl) : Prop where
  translated : b.smt = D
  names_eq : NamesAgree b.names D
  check_eq : ∀ names full, NamesAgree names full → b.check names = __smtx_decl_wf_rec full D
  valid_eq : b.valid.get = __smtx_decl_wf_rec D D

private theorem blockCons_matches {s : native_String} {l : DatatypeLayout SmtDatatype} {d : SmtDatatype}
    {rest : DatatypeBlock} {D : SmtDatatypeDecl}
    (hd : LayoutMatches l d (fun full => __smtx_dt_wf_rec full d) (__smtx_dt_inhabited d))
    (hrest : BlockMatches rest D) : BlockMatches (DatatypeBlock.cons s l rest) (.cons s d D) := by
  have hnames : NamesAgree (DatatypeBlock.cons s l rest).names (.cons s d D) := by
    intro name
    by_cases h : s = name
    · subst name
      simp [DatatypeBlock.cons, hd.inhabited_eq _ _ hrest.names_eq, __smtx_dd_has_dt,
        __smtx_decl_inhabited, native_streq, native_ite, native_or]
    · simp [DatatypeBlock.cons, Std.HashMap.getElem?_insert, h, Ne.symm h, (hrest.names_eq name).1,
        (hrest.names_eq name).2, __smtx_dd_has_dt, __smtx_decl_inhabited, native_streq, native_ite,
        native_or, beq_iff_eq]
  have hcheck : ∀ names full, NamesAgree names full →
      (DatatypeBlock.cons s l rest).check names = __smtx_decl_wf_rec full (.cons s d D) := by
    intro names full hfull
    simp [DatatypeBlock.cons, hd.check_eq names full hfull, hrest.check_eq names full hfull, (hfull s).2,
      (hrest.names_eq s).1, __smtx_decl_wf_rec,
      __smtx_inhabited_type, native_and, native_not, Bool.and_assoc]
  refine ⟨by simp [DatatypeBlock.cons, hd.translated, hrest.translated], hnames, hcheck, ?_⟩
  exact hcheck _ _ hnames

private theorem inhabited_of_decl_wf (s : native_String) (full : SmtDatatypeDecl) :
    ∀ rest : SmtDatatypeDecl, __smtx_decl_wf_rec full rest = true →
      __smtx_dd_has_dt s rest = true → __smtx_decl_inhabited s full = true
  | .nil, _, hs => by simp [__smtx_dd_has_dt] at hs
  | .cons n d rest, hwf, hs => by
    simp only [__smtx_decl_wf_rec, native_and, Bool.and_eq_true, __smtx_inhabited_type] at hwf
    simp only [__smtx_dd_has_dt, native_or, Bool.or_eq_true, native_streq, decide_eq_true_eq] at hs
    rcases hs with rfl | hs
    · exact hwf.2.1
    · exact inhabited_of_decl_wf s full rest hwf.2.2.1 hs

private theorem datatype_matches (s : native_String) {b : DatatypeBlock} {D : SmtDatatypeDecl}
    (h : BlockMatches b D) :
    SortTyping.datatype s b =
      .atomic (native_ite (__eo_to_smt_reserved_datatype_name s) .None (.Datatype s D)) := by
  by_cases hs : __eo_to_smt_reserved_datatype_name s = true <;>
    simp [SortTyping.datatype, SortTyping.invalid, SortTyping.atomic, hs, h.translated,
      h.valid_eq, (h.names_eq s).1, (h.names_eq s).2,
      __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type,
      native_ite, native_and]
  by_cases hwf : __smtx_decl_wf_rec D D = true <;> by_cases hhas : __smtx_dd_has_dt s D = true <;>
    simp [hwf, hhas]
  exact inhabited_of_decl_wf s D D hwf hhas

private theorem fieldLayout_matches (T : SmtType) {rest : DatatypeLayout SmtDatatypeCons}
    {R : SmtDatatypeCons} (h : LayoutMatches rest R (fun D => __smtx_dt_cons_wf_rec D R)
      (__smtx_dt_cons_inhabited R)) :
    LayoutMatches (DatatypeLayout.field (.atomic T) rest) (.cons T R)
      (fun D => __smtx_dt_cons_wf_rec D (.cons T R)) (__smtx_dt_cons_inhabited (.cons T R)) := by
  constructor
  · cases T <;> simp [DatatypeLayout.field, SortTyping.atomic, h.translated]
  · intro names D hnames
    cases T <;> simp [DatatypeLayout.field, SortTyping.atomic, h.check_eq names D hnames,
      __smtx_dt_cons_wf_rec, __smtx_type_wf_component, native_and, (hnames _).1]
  · intro names D hnames
    cases T <;> simp [DatatypeLayout.field, SortTyping.atomic, h.inhabited_eq names D hnames,
      __smtx_dt_cons_inhabited, native_and, (hnames _).2]

mutual

/-- Direct sort typing gives the same translation and validation as the CPC type. -/
theorem sortTyping_eq : (T : TypeNode) → T.sortTyping = .atomic (__eo_to_smt_type T.toEo)
  | .boolean | .integer | .real | .string | .regExp | .bitVector _ | .sort _ | .typeRef _
  | .unitTuple => by rfl
  | .array i e => by
    simp [sortTyping, sortTyping_eq i, sortTyping_eq e, toEo, __eo_to_smt_type, mapTyping_eq]
  | .sequence e => by
    simp [sortTyping, sortTyping_eq e, toEo, __eo_to_smt_type, containerTyping_eq .Seq _ (.inl rfl)]
  | .set e => by
    simp [sortTyping, sortTyping_eq e, toEo, __eo_to_smt_type, containerTyping_eq .Set _ (.inr rfl)]
  | .function a r => by
    simp [sortTyping, sortTyping_eq a, sortTyping_eq r, toEo, __eo_to_smt_type, functionTyping_eq]
  | .datatype s d => by
    simpa [sortTyping, toEo, __eo_to_smt_type]
      using datatype_matches (native_string_lit s) (dtDecl_layout_matches d)
  | .tuple h r => by
    simp [sortTyping, sortTyping_eq h, sortTyping_eq r, toEo, __eo_to_smt_type,
      SortTyping.atomic, native_ite]

private theorem dtDecl_layout_matches : (d : DtDecl) →
    BlockMatches d.smtLayout (__eo_to_smt_datatype_decl d.toEo)
  | .nil => by
    constructor
    · rfl
    · intro s
      simp [DtDecl.smtLayout, DtDecl.toEo, __eo_to_smt_datatype_decl,
        __smtx_dd_has_dt, __smtx_decl_inhabited]
    · intros
      rfl
    · rfl
  | .cons s d rest => by
    simpa [DtDecl.smtLayout, DtDecl.toEo, __eo_to_smt_datatype_decl]
      using blockCons_matches (s := native_string_lit s) (dt_layout_matches d) (dtDecl_layout_matches rest)

private theorem dt_layout_matches : (d : Dt) →
    LayoutMatches d.smtLayout (__eo_to_smt_datatype d.toEo)
      (fun D => __smtx_dt_wf_rec D (__eo_to_smt_datatype d.toEo))
      (__smtx_dt_inhabited (__eo_to_smt_datatype d.toEo))
  | .null => by
    constructor
    · rfl
    · intros
      rfl
    · intros
      simp [Dt.smtLayout, Dt.toEo, __eo_to_smt_datatype, __smtx_dt_inhabited]
  | .sum c rest => by
    have hc := dtCons_layout_matches c
    have hr := dt_layout_matches rest
    constructor
    · simp [Dt.smtLayout, Dt.toEo, hc.translated, hr.translated, __eo_to_smt_datatype]
    · intro names D h
      simp [Dt.smtLayout, Dt.toEo, __eo_to_smt_datatype, hc.check_eq names D h,
        hr.check_eq names D h, __smtx_dt_wf_rec, native_and]
    · intro names D h
      simp [Dt.smtLayout, Dt.toEo, __eo_to_smt_datatype, hc.inhabited_eq names D h,
        hr.inhabited_eq names D h, __smtx_dt_inhabited, native_or]

private theorem dtCons_layout_matches : (c : DtCons) →
    LayoutMatches c.smtLayout (__eo_to_smt_datatype_cons c.toEo)
      (fun D => __smtx_dt_cons_wf_rec D (__eo_to_smt_datatype_cons c.toEo))
      (__smtx_dt_cons_inhabited (__eo_to_smt_datatype_cons c.toEo))
  | .unit => by
    constructor
    · rfl
    · intros
      rfl
    · intros
      simp [DtCons.smtLayout, DtCons.toEo, __eo_to_smt_datatype_cons,
        __smtx_dt_cons_inhabited]
  | .cons f rest => by
    simpa [DtCons.smtLayout, DtCons.toEo, __eo_to_smt_datatype_cons, sortTyping_eq f]
      using fieldLayout_matches (__eo_to_smt_type f.toEo) (dtCons_layout_matches rest)

end

/-- Summarize a declaration already in SMT form, using the same layout as native nodes. -/
def datatypeBlockOfSmt : SmtDatatypeDecl → DatatypeBlock
  | .nil => ⟨.nil, {}, fun _ => true, Thunk.pure true⟩
  | .cons s d rest => DatatypeBlock.cons s (layout d) (datatypeBlockOfSmt rest)
where
  layout : SmtDatatype → DatatypeLayout SmtDatatype
    | .null => ⟨.null, fun _ => true, fun _ => false⟩
    | .sum c rest =>
      let a := fields c
      let b := layout rest
      ⟨.sum a.smt b.smt, fun full => a.check full && b.check full,
        fun suffix => a.inhabited suffix || b.inhabited suffix⟩
  fields : SmtDatatypeCons → DatatypeLayout SmtDatatypeCons
    | .unit => ⟨.unit, fun _ => true, fun _ => true⟩
    | .cons T rest => DatatypeLayout.field (.atomic T) (fields rest)

private theorem smtFields_match : ∀ c,
    LayoutMatches (datatypeBlockOfSmt.fields c) c (fun D => __smtx_dt_cons_wf_rec D c) (__smtx_dt_cons_inhabited c)
  | .unit => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => by simp [datatypeBlockOfSmt.fields, __smtx_dt_cons_inhabited]⟩
  | .cons T rest => fieldLayout_matches T (smtFields_match rest)

private theorem smtLayout_matches : ∀ d,
    LayoutMatches (datatypeBlockOfSmt.layout d) d (fun D => __smtx_dt_wf_rec D d) (__smtx_dt_inhabited d)
  | .null => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => by simp [datatypeBlockOfSmt.layout, __smtx_dt_inhabited]⟩
  | .sum c rest => by
    have hc := smtFields_match c
    have hr := smtLayout_matches rest
    constructor
    · simp [datatypeBlockOfSmt.layout, hc.translated, hr.translated]
    · intro names D h
      simp [datatypeBlockOfSmt.layout, hc.check_eq names D h, hr.check_eq names D h, __smtx_dt_wf_rec, native_and]
    · intro names D h
      simp [datatypeBlockOfSmt.layout, hc.inhabited_eq names D h, hr.inhabited_eq names D h,
        __smtx_dt_inhabited, native_or]

private theorem smtBlock_matches : ∀ D, BlockMatches (datatypeBlockOfSmt D) D
  | .nil => by
    exact ⟨rfl, fun _ => by simp [datatypeBlockOfSmt, __smtx_dd_has_dt, __smtx_decl_inhabited],
      fun _ _ _ => rfl, rfl⟩
  | .cons s d rest => blockCons_matches (smtLayout_matches d) (smtBlock_matches rest)

theorem datatypeBlockOfSmt_typing (s : native_String) (D : SmtDatatypeDecl) :
    SortTyping.datatype s (datatypeBlockOfSmt D) =
      .atomic (native_ite (__eo_to_smt_reserved_datatype_name s) .None (.Datatype s D)) :=
  datatype_matches _ (smtBlock_matches D)

theorem datatypeBlockOfSmt_smt (D : SmtDatatypeDecl) : (datatypeBlockOfSmt D).smt = D :=
  (smtBlock_matches D).translated

theorem smtBlock_translation (d : DtDecl) : d.smtLayout.smt = __eo_to_smt_datatype_decl d.toEo :=
  (dtDecl_layout_matches d).translated

private theorem block_name_wf {b : DatatypeBlock} {D : SmtDatatypeDecl} (h : BlockMatches b D)
    (s : native_String) :
    (b.valid.get && b.names.contains s) = __smtx_type_wf (.Datatype s b.smt) := by
  simp [h.translated, h.valid_eq, (h.names_eq s).1, __smtx_type_wf, __smtx_type_wf_component,
    __smtx_type_wf_rec, __smtx_inhabited_type, native_and]
  change (__smtx_decl_wf_rec D D && __smtx_dd_has_dt s D) =
    (__smtx_decl_inhabited s D && (__smtx_dd_has_dt s D && __smtx_decl_wf_rec D D))
  by_cases hwf : __smtx_decl_wf_rec D D = true <;> by_cases hhas : __smtx_dd_has_dt s D = true <;>
    simp [hwf, hhas]
  exact inhabited_of_decl_wf s D D hwf hhas

/-- Validate a selector's range with the layout when it refers to the same block. -/
def blockRangeWf (b : DatatypeBlock) (R : SmtType) : Bool :=
  match R with
  | .Datatype s D =>
    letI : Decidable (D = b.smt) :=
      withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) D b.smt (fun _ => inferInstance)
    if D = b.smt then b.valid.get && b.names.contains s else __smtx_type_wf R
  | _ => __smtx_type_wf R

private theorem blockRangeWf_eq {b : DatatypeBlock} {D : SmtDatatypeDecl} (h : BlockMatches b D)
    (R : SmtType) : blockRangeWf b R = __smtx_type_wf R := by
  unfold blockRangeWf
  split <;> try rfl
  split
  · rename_i s D' heq
    subst D'
    exact block_name_wf h s
  · rfl

theorem datatypeBlockOfSmt_rangeWf (D : SmtDatatypeDecl) (R : SmtType) :
    blockRangeWf (datatypeBlockOfSmt D) R = __smtx_type_wf R :=
  blockRangeWf_eq (smtBlock_matches D) R

theorem smtBlock_rangeWf (d : DtDecl) (R : SmtType) :
    blockRangeWf d.smtLayout R = __smtx_type_wf R :=
  blockRangeWf_eq (dtDecl_layout_matches d) R

theorem datatypeTyping_eq (s : String) (d : DtDecl) :
    SortTyping.datatype (native_string_lit s) d.smtLayout =
      .atomic (__eo_to_smt_type (.DatatypeType (native_string_lit s) d.toEo)) :=
  datatype_matches _ (dtDecl_layout_matches d)

end TypeNode

end Telos
