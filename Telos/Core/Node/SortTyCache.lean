import Telos.Core.Node.TermMemo
import Telos.Core.Node.TypeToEo
import Telos.Core.Profile

/-! Reuse datatype declarations and their validity checks during CPC typing. -/

open Eo Smtm SmtEval

namespace Telos.Node.SortTyCache

def blockOf (d : DatatypeDecl) : DatatypeBlock :=
  TypeNode.datatypeBlockOfSmt (__eo_to_smt_datatype_decl d)

private unsafe def declAddrImpl (d : DatatypeDecl) : USize := ptrAddrUnsafe d

/-- The address of a CPC declaration, for caches that retain the declaration. -/
@[implemented_by declAddrImpl] opaque declAddr (d : DatatypeDecl) : USize

private abbrev BlockOf (d : DatatypeDecl) := { b : DatatypeBlock // b = blockOf d }
private instance (d : DatatypeDecl) : Inhabited (BlockOf d) := ⟨⟨blockOf d, rfl⟩⟩

def sortOf (T : Term) : SortTyping := .atomic (__eo_to_smt_type T)

structure Cache where
  private decls : Std.HashMap USize ((d : DatatypeDecl) × BlockOf d) := {}
  private sorts : TermMemo sortOf := {}

/-- Get the layout of a declaration, sharing it between the sorts and operators that use it. -/
def readBlock (d : DatatypeDecl) : StateM Cache (BlockOf d) := do
  let key := declAddr d
  let hit : Option (BlockOf d) := (← get).decls[key]?.bind fun ⟨other, b⟩ =>
    letI : Decidable (other = d) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) other d fun _ => inferInstance
    if h : other = d then some (h ▸ b) else none
  if let some b := hit then return b
  let b : BlockOf d := Profile.time "types: CPC cache miss" (fun _ => "datatype declaration") fun _ =>
    ⟨blockOf d, rfl⟩
  modify fun s => { s with decls := s.decls.insert key ⟨d, b⟩ }
  return b

private abbrev SortOf (T : Term) := { ty : SortTyping // ty = sortOf T }
private instance (T : Term) : Inhabited (SortOf T) := ⟨⟨sortOf T, rfl⟩⟩

/-- Translate and check a sort, keeping the result for uses of this sort and its datatype block. -/
partial def readSort (T : Term) : StateM Cache (SortOf T) := do
  let key := termAddr T
  if let some ty := TermMemo.find? (← get).sorts key T then return ty
  let ty ← match h : T with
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
  modify fun s => { s with sorts := s.sorts.insert key ⟨T, ty⟩ }
  return ty

end Telos.Node.SortTyCache
