import Telos.Core.Node.SortTyCache
import Telos.Core.Node.SmtTypeFast

/-!
# Typing shared CPC terms

The translation checks reuse the types of shared terms and the validation
of shared datatype declarations. Each term cache entry gives the same type as
`termTyF`.
-/

open Eo Smtm SmtEval

namespace Telos.Node

private theorem termTyF_un {op : UserOp} {f : SmtType → SmtType}
    (h : unTy op = some f) (a : Term) :
    termTyF (.Apply (.UOp op) a) = f (termTyF a) := by
  cases op <;> simp_all [unTy, termTyF]
  subst h; rfl

private theorem termTyF_idx1 {op : UserOp1} {f : SmtTerm → SmtType → SmtType}
    (h : idx1Ty op = some f) (i a : Term) :
    termTyF (.Apply (.UOp1 op i) a) = f (__eo_to_smt i) (termTyF a) := by
  cases op <;> simp_all [idx1Ty, termTyF]

private theorem termTyF_idx2 {op : UserOp2} {f : SmtTerm → SmtTerm → SmtType → SmtType}
    (h : idx2Ty op = some f) (i j a : Term) :
    termTyF (.Apply (.UOp2 op i j) a) = f (__eo_to_smt i) (__eo_to_smt j) (termTyF a) := by
  cases op <;> simp_all [idx2Ty, termTyF]

private theorem termTyF_bin {op : UserOp} {f : SmtType → SmtType → SmtType}
    (h : binTy op = some f) (a b : Term) :
    termTyF (.Apply (.Apply (.UOp op) a) b) = f (termTyF a) (termTyF b) := by
  cases op <;> simp_all [binTy, termTyF]

private abbrev TypeOf (t : Term) := { T : SmtType // T = termTyF t }
private instance (t : Term) : Inhabited (TypeOf t) := ⟨⟨termTyF t, rfl⟩⟩

private abbrev ElemTypeOf (xs : Term) := { T : SmtType // T = __eo_to_smt_typed_list_elem_type xs }
private instance (xs : Term) : Inhabited (ElemTypeOf xs) := ⟨⟨__eo_to_smt_typed_list_elem_type xs, rfl⟩⟩

structure TermTyCache where
  private terms : TermMemo termTyF := {}
  private sorts : SortTyCache.Cache := {}

instance : Subsingleton TermTyCache :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => by rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩

private def withSortCache (m : StateM SortTyCache.Cache α) : StateM TermTyCache α := do
  let (value, sorts) := m.run (← get).sorts
  modify fun c => { c with sorts }
  return value

/-- Translate a CPC sort using the proof's sort cache. -/
def sortTyM (t : Term) : StateM TermTyCache { ty : SortTyping // ty = SortTyCache.sortOf t } :=
  withSortCache (SortTyCache.readSort t)

private def varType (ty : SortTyping) : SmtType := native_ite ty.wellFormed ty.type .None

private theorem uconstType_eq (i : Nat) (T : Term) :
    varType (SortTyCache.sortOf T) = termTyF (.UConst i T) := by
  rw [termTyF]
  unfold termTy
  rw [show __eo_to_smt (Term.UConst 0 T) = .UConst (native_uconst_id 0) (__eo_to_smt_type T) from rfl,
    __smtx_typeof.eq_def]
  rfl

private def ctorType (s : native_String) (b : DatatypeBlock) (i : Nat) : SmtType :=
  let T := SortTyping.datatype s b
  if T.wellFormed then
    __smtx_typeof_dt_cons_rec T.type (__smtx_dt_resolve (__smtx_dd_lookup s b.smt) b.smt) i
  else .None

private theorem ctorType_eq (s : native_String) (d : DatatypeDecl) (i : Nat) :
    ctorType s (SortTyCache.blockOf d) i = dtConsTy s d i := by
  simp only [ctorType, SortTyCache.blockOf, TypeNode.datatypeBlockOfSmt_smt, TypeNode.datatypeBlockOfSmt_typing, dtConsTy]
  cases __eo_to_smt_reserved_datatype_name s <;>
    simp [native_ite, SortTyping.atomic, __smtx_typeof_guard_wf]
  simp [__smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, native_and]

private def selectorType (s : native_String) (b : DatatypeBlock) (i j : Nat) (X : SmtType) : SmtType :=
  if __eo_to_smt_reserved_datatype_name s then .None
  else
    let R := __smtx_ret_typeof_sel s b.smt i j
    let F := SmtType.FunType (.Datatype s b.smt) R
    if TypeNode.blockRangeWf b R then __smtx_typeof_apply F X else .None

private theorem selectorType_eq (s : native_String) (d : DatatypeDecl) (i j : Nat) (X : SmtType) :
    selectorType s (SortTyCache.blockOf d) i j X = selTy s d i j X := by
  simp only [selectorType, SortTyCache.blockOf, TypeNode.datatypeBlockOfSmt_smt, TypeNode.datatypeBlockOfSmt_rangeWf, selTy]
  cases __eo_to_smt_reserved_datatype_name s <;>
    simp [native_ite, __smtx_typeof_guard_wf, __smtx_typeof_apply]

private def testerType (s : native_String) (b : DatatypeBlock) (i : Nat) (X : SmtType) : SmtType :=
  if __eo_to_smt_reserved_datatype_name s then .None
  else
    let T := SmtType.Datatype s b.smt
    __smtx_typeof_guard (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s b.smt) b.smt) i)
      (__smtx_typeof_apply (.FunType T .Bool) X)

private theorem testerType_eq (s : native_String) (d : DatatypeDecl) (i : Nat) (X : SmtType) :
    testerType s (SortTyCache.blockOf d) i X = testerTy s d i X := by
  simp only [testerType, SortTyCache.blockOf, TypeNode.datatypeBlockOfSmt_smt, testerTy]
  cases __eo_to_smt_reserved_datatype_name s <;> simp [native_ite, __smtx_typeof_apply]

private theorem termTyF_forall {vs F : Term} (h : vs ≠ .__eo_List_nil) :
    termTyF (.Apply (.Apply (.UOp .forall) vs) F) = boolTy1 (existsTy vs (boolTy1 (termTyF F))) := by
  cases vs <;> first | exact absurd rfl h | rfl

private theorem termTyF_exists {vs F : Term} (h : vs ≠ .__eo_List_nil) :
    termTyF (.Apply (.Apply (.UOp .exists) vs) F) = existsTy vs (termTyF F) := by
  cases vs <;> first | exact absurd rfl h | rfl

private def binderType (vs : Term) (B : SmtType) :
    StateM TermTyCache { T : SmtType // T = existsTy vs B } := do
  match h : vs with
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) T)) rest =>
    let ⟨r, hr⟩ ← binderType rest B
    let ⟨ty, ht⟩ ← sortTyM T
    pure ⟨native_ite (native_Teq r .Bool) (native_ite ty.wellFormed .Bool .None) .None, by
      rw [h, existsTy, hr, ht]
      rfl⟩
  | _ => pure ⟨existsTy vs B, rfl⟩
termination_by structural vs

mutual

/-- Infer the SMT type using the shared proof translation cache. -/
partial def termTyM (t : Term) : StateM TermTyCache (TypeOf t) :=
  TermMemo.memoIn (·.terms) (fun s g => { s with terms := g s.terms }) t fun _ => do
    match h : t with
    | .UConst i T => do
      let ⟨ty, ht⟩ ← sortTyM T
      pure ⟨varType ty, by rw [h, ht, uconstType_eq]⟩
    | .Var (.String _) T => do
      let ⟨ty, ht⟩ ← sortTyM T
      pure ⟨varType ty, by rw [h, ht]; rfl⟩
    | .DtCons s d i => do
      let ⟨block, hb⟩ ← withSortCache (SortTyCache.readBlock d)
      pure ⟨ctorType s block i, by rw [h, hb, ctorType_eq]; rfl⟩
    | .Apply (.DtSel s d i j) x => do
      let ⟨X, hX⟩ ← termTyM x
      let ⟨block, hb⟩ ← withSortCache (SortTyCache.readBlock d)
      pure ⟨selectorType s block i j X, by rw [h, hb, hX, selectorType_eq]; rfl⟩
    | .Apply (.UOp1 .is (.DtCons s d i)) x => do
      let ⟨X, hX⟩ ← termTyM x
      let ⟨block, hb⟩ ← withSortCache (SortTyCache.readBlock d)
      pure ⟨testerType s block i X, by rw [h, hb, hX, testerType_eq]; rfl⟩
    | .Apply (.UOp1 op i) a => do
      match hf : idx1Ty op with
      | none => pure ⟨termTyF t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← termTyM a
        pure ⟨f (__eo_to_smt i) A, by rw [h, termTyF_idx1 hf, hA]⟩
    | .Apply (.UOp2 op i j) a => do
      match hf : idx2Ty op with
      | none => pure ⟨termTyF t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← termTyM a
        pure ⟨f (__eo_to_smt i) (__eo_to_smt j) A, by rw [h, termTyF_idx2 hf, hA]⟩
    | .Apply (.Apply (.UOp .forall) vs) F => do
      if hn : vs = .__eo_List_nil then pure ⟨.None, by rw [h, hn]; rfl⟩ else
        let ⟨B, hb⟩ ← termTyM F
        let ⟨R, hr⟩ ← binderType vs (boolTy1 B)
        pure ⟨boolTy1 R, by rw [h, termTyF_forall hn, hr, hb]⟩
    | .Apply (.Apply (.UOp .exists) vs) F => do
      if hn : vs = .__eo_List_nil then pure ⟨.None, by rw [h, hn]; rfl⟩ else
        let ⟨B, hb⟩ ← termTyM F
        let ⟨R, hr⟩ ← binderType vs B
        pure ⟨R, by rw [h, termTyF_exists hn, hr, hb]⟩
    | .Apply (.UOp .distinct) xs => do
      let ⟨T, hT⟩ ← elemTyM xs
      pure ⟨native_ite (native_Teq T .None) .None .Bool, by
        rw [h, termTyF_eq, termTy_distinct, hT]⟩
    | .Apply (.UOp op) a => do
      match hf : unTy op with
      | none => pure ⟨termTyF t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← termTyM a
        pure ⟨f A, by rw [h, termTyF_un hf, hA]⟩
    | .Apply (.Apply (.UOp op) a) b => do
      match hf : binTy op with
      | none => pure ⟨termTyF t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← termTyM a
        let ⟨B, hB⟩ ← termTyM b
        pure ⟨f A B, by rw [h, termTyF_bin hf, hA, hB]⟩
    | .Apply (.Apply (.Apply (.UOp op) a) b) c => do
      match hf : terTy op with
      | none => pure ⟨termTyF t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← termTyM a
        let ⟨B, hB⟩ ← termTyM b
        let ⟨C, hC⟩ ← termTyM c
        pure ⟨f A B C, by rw [h, termTyF, hf, hA, hB, hC]⟩
    | .Apply (.Apply (.Apply (.Apply (.UOp op) a) b) c) d => do
      match hf : quaTy op with
      | none => pure ⟨termTyF t, rfl⟩
      | some f => do
        let ⟨A, hA⟩ ← termTyM a
        let ⟨B, hB⟩ ← termTyM b
        let ⟨C, hC⟩ ← termTyM c
        let ⟨D, hD⟩ ← termTyM d
        pure ⟨f A B C D, by rw [h, termTyF, hf, hA, hB, hC, hD]⟩
    | .Apply f x => do
      if hf : isUHead f = true then
        let ⟨F, hF⟩ ← termTyM f
        let ⟨X, hX⟩ ← termTyM x
        pure ⟨__smtx_typeof_apply F X, by rw [h, hF, hX, termTyF_eq, termTyF_eq, termTyF_eq, typeof_apply_isUHead hf]⟩
      else pure ⟨termTyF t, rfl⟩
    | _ => pure ⟨termTyF t, rfl⟩

/-- Type the list of operands without building the pairwise disequalities. -/
private partial def elemTyM (xs : Term) : StateM TermTyCache (ElemTypeOf xs) := do
  match h : xs with
  | .Apply (.Apply (.UOp ._at__at_TypedList_cons) x) rest =>
    let ⟨X, hX⟩ ← termTyM x
    let ⟨T, hT⟩ ← elemTyM rest
    pure ⟨native_ite (native_Teq X T) X .None, by
      rw [h, __eo_to_smt_typed_list_elem_type.eq_def, hX, termTyF_eq, hT]
      rfl⟩
  | _ => pure ⟨__eo_to_smt_typed_list_elem_type xs, rfl⟩

end

private def checkedTermTy (t : Term) : TypeOf t :=
  let useCache := match t with
    | .Apply .. | .UConst .. | .Var .. | .DtCons .. => true
    | _ => false
  if useCache then (termTyM t).run' {} else ⟨termTyF t, rfl⟩

/-- The SMT type of a CPC term, reusing types of shared built-in applications. -/
def termTyCached (t : Term) : SmtType := (checkedTermTy t).1

theorem termTyCached_eq (t : Term) : termTyCached t = termTy t :=
  (checkedTermTy t).2.trans (termTyF_eq t)

end Telos.Node

namespace Telos.Node

/-- `c` knowing the type of `t`, the translation of `n`, if `n` keeps its type
(`fastTy`): a check that starts from it does not type `t` again. -/
def TermTyCache.seed (c : TermTyCache) (n : Node) (t : Term) (h : t = n.toEo) : TermTyCache :=
  match hf : n.fastTy with
  | some T =>
    have hT : T = termTyF t := by
      have := smtTypeF_eq n
      simp only [smtTypeF, hf, Option.getD_some] at this
      rw [termTyF_eq, h, termTy_toEo, this]
    { c with terms := c.terms.insert t ⟨T, hT⟩ }
  | none => c

end Telos.Node
