import ReaderCheck.Node.TermMemo
import Telos.Core.Native.SmtGen
import Telos.Core.Node.TypeToEo
import Telos.Core.Profile

/-! Reuse datatype declarations and their validity checks during CPC typing. -/

open Eo Smtm SmtEval

namespace Telos.Node.SortTyCache

def blockOf (d : DatatypeDecl) : DatatypeBlock :=
  TypeNode.datatypeBlockOfSmt (__eo_to_smt_datatype_decl d)

/-- Equality of CPC declarations, immediate for those that are the same in memory. -/
@[inline] def sameDecl (d e : DatatypeDecl) : Decidable (e = d) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) e d fun _ => inferInstance

private abbrev BlockOf (d : DatatypeDecl) := { b : DatatypeBlock // b = blockOf d }
private instance (d : DatatypeDecl) : Inhabited (BlockOf d) := ⟨⟨blockOf d, rfl⟩⟩

def sortOf (T : Term) : SortTyping := .atomic (__eo_to_smt_type T)

structure Cache where
  private decls : PtrMemo blockOf := {}
  private sorts : TermMemo sortOf := {}

instance : Subsingleton Cache :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => by rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩

/-- Get the layout of a declaration, sharing it between the sorts and operators that use it. -/
def readBlock (d : DatatypeDecl) : StateM Cache (BlockOf d) :=
  PtrMemo.memo (·.decls) (fun s g => { s with decls := g s.decls }) d (sameDecl d) fun _ =>
    return Profile.time "types: CPC cache miss" (fun _ => "datatype declaration") fun _ => ⟨blockOf d, rfl⟩

private abbrev SortOf (T : Term) := { ty : SortTyping // ty = sortOf T }
private instance (T : Term) : Inhabited (SortOf T) := ⟨⟨sortOf T, rfl⟩⟩

/-- Translate and check a sort, keeping the result for uses of this sort and its datatype block. -/
partial def readSort (T : Term) : StateM Cache (SortOf T) :=
  TermMemo.memoIn (·.sorts) (fun s g => { s with sorts := g s.sorts }) T fun _ => do
    match h : T with
    | .DatatypeType s d => do
      let ⟨block, hb⟩ ← readBlock d
      pure ⟨SortTyping.datatype s block, by
        rw [hb, h, sortOf, blockOf, TypeNode.datatypeBlockOfSmt_typing, __eo_to_smt_type]⟩
    | .Apply (.Apply .FunType A) R => do
      let ⟨a, ha⟩ ← readSort A
      let ⟨r, hr⟩ ← readSort R
      pure ⟨SortTyping.function a r, by
        rw [ha, hr, h, sortOf, sortOf, sortOf, TypeNode.functionTyping_eq, __eo_to_smt_type]⟩
    | .Apply (.Apply (.UOp .Array) I) E => do
      let ⟨i, hi⟩ ← readSort I
      let ⟨e, he⟩ ← readSort E
      pure ⟨SortTyping.map i e, by
        rw [hi, he, h, sortOf, sortOf, sortOf, TypeNode.mapTyping_eq, __eo_to_smt_type]⟩
    | .Apply (.UOp .Seq) E => do
      let ⟨e, he⟩ ← readSort E
      pure ⟨SortTyping.container .Seq e, by
        rw [he, h, sortOf, sortOf, TypeNode.containerTyping_eq .Seq _ (.inl rfl), __eo_to_smt_type]⟩
    | .Apply (.UOp .Set) E => do
      let ⟨e, he⟩ ← readSort E
      pure ⟨SortTyping.container .Set e, by
        rw [he, h, sortOf, sortOf, TypeNode.containerTyping_eq .Set _ (.inr rfl), __eo_to_smt_type]⟩
    | _ => pure ⟨sortOf T, rfl⟩

end Telos.Node.SortTyCache
