import Std.Data.HashMap
import Cpc.LogosTerm

open Eo

namespace Telos.Node

private unsafe def termAddrImpl (t : Term) : USize := ptrAddrUnsafe t

/-- The address of a CPC term, for caches that retain the original term. -/
@[implemented_by termAddrImpl] opaque termAddr (t : Term) : USize

/-- A per-traversal cache of a function of CPC terms. Each entry keeps its
input alive. The address locates a candidate entry, and equality justifies
reusing its result. -/
abbrev TermMemo {α : Type} (f : Term → α) :=
  Std.HashMap USize ((t : Term) × { x : α // x = f t })

def TermMemo.find? {α : Type} {f : Term → α} (memo : TermMemo f) (key : USize) (t : Term) :
    Option { x : α // x = f t } := do
  let ⟨u, x⟩ ← memo.get? key
  letI : Decidable (u = t) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) u t fun _ => inferInstance
  if h : u = t then some (h ▸ x) else none

end Telos.Node
