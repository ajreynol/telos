import Telos.Core.Node.TermMemo
import Telos.Core.Node.SmtTypeFast

/-!
# Typing shared CPC terms

The translation checks often type an arithmetic or string term whose arguments
share subterms. Reuse the operator typing rules of `termTyF`, caching a type
with its equality to `termTyF` at each visit.
-/

open Eo Smtm SmtEval

namespace Telos.Node

private theorem termTyF_un {op : UserOp} {f : SmtType → SmtType}
    (h : unTy op = some f) (a : Term) :
    termTyF (.Apply (.UOp op) a) = f (termTyF a) := by
  cases op <;> simp_all [unTy, termTyF]

private theorem termTyF_bin {op : UserOp} {f : SmtType → SmtType → SmtType}
    (h : binTy op = some f) (a b : Term) :
    termTyF (.Apply (.Apply (.UOp op) a) b) = f (termTyF a) (termTyF b) := by
  cases op <;> simp_all [binTy, termTyF]

private abbrev TypeOf (t : Term) := { T : SmtType // T = termTyF t }
private instance (t : Term) : Inhabited (TypeOf t) := ⟨⟨termTyF t, rfl⟩⟩

private abbrev ElemTypeOf (xs : Term) := { T : SmtType // T = __eo_to_smt_typed_list_elem_type xs }
private instance (xs : Term) : Inhabited (ElemTypeOf xs) := ⟨⟨__eo_to_smt_typed_list_elem_type xs, rfl⟩⟩

mutual

private partial def termTyM (t : Term) : StateM (TermMemo termTyF) (TypeOf t) := do
  let key := termAddr t
  if let some T := TermMemo.find? (← get) key t then return T
  let ty ← match h : t with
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
    | _ => pure ⟨termTyF t, rfl⟩
  modify (·.insert key ⟨t, ty⟩)
  return ty

/-- Type the list of operands without building the pairwise disequalities. -/
private partial def elemTyM (xs : Term) : StateM (TermMemo termTyF) (ElemTypeOf xs) := do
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
  let app := match t with | .Apply .. => true | _ => false
  if app then (termTyM t).run' {} else ⟨termTyF t, rfl⟩

/-- The SMT type of a CPC term, reusing types of shared built-in applications. -/
def termTyCached (t : Term) : SmtType := (checkedTermTy t).1

theorem termTyCached_eq (t : Term) : termTyCached t = termTy t :=
  (checkedTermTy t).2.trans (termTyF_eq t)

end Telos.Node
