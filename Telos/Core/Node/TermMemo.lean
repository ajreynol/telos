import Telos.Core.PtrMemo
import Cpc.LogosTerm
import Telos.Core.LogosNative

/-!
# Caches of functions of CPC terms

`PtrMemo` and `PtrPairs` at Logos's terms, which have no stored hash: the
address of a term is the only key that does not walk it.
-/

open Eo

namespace Telos.Node

/-- Equality of CPC terms, immediate for terms that are the same in memory
(`withPtrEqDecEq`, from Lean's core library). -/
@[inline] def sameTerm (t u : Term) : Decidable (u = t) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) u t fun _ => inferInstance

/-- A cache of a function of CPC terms, by address (`PtrMemo`). -/
abbrev TermMemo {α : Type} (f : Term → α) := PtrMemo f

/-- `compute ()`, remembered for `t` in the state's cache `table`. -/
@[inline] def TermMemo.memoIn {α σ : Type} {f : Term → α} [Subsingleton σ] (table : σ → TermMemo f)
    (update : σ → (TermMemo f → TermMemo f) → σ) (t : Term)
    (compute : Unit → StateM σ { x : α // x = f t }) : StateM σ { x : α // x = f t } :=
  PtrMemo.memo table update t (sameTerm t) compute

/-- `TermMemo.memoIn`, where the state is the cache. -/
@[inline] def TermMemo.memo {α : Type} {f : Term → α} (t : Term)
    (compute : Unit → StateM (TermMemo f) { x : α // x = f t }) : StateM (TermMemo f) { x : α // x = f t } :=
  TermMemo.memoIn id (fun m g => g m) t compute

end Telos.Node
