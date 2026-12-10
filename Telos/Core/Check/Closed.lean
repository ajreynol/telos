import Std.Data.HashMap
import Cpc.Logos
import Telos.Core.Node.TermMemo

/-!
# Closed terms

No cvc5 counterpart: the check that a CPC term has no free variables, which
Logos's checker makes of each assumption (`__eo_is_closed`). Logos's program
recurses on the term as a tree; a term that shares its subterms (the terms of
`let`s, the arguments of nested skolems) can be exponentially larger as a tree.
`termClosed` visits each shared subterm once, outside binders.
-/

open Eo

namespace Telos.Closed

private def isBinderHead : Term → Bool
  | .Apply (.UOp .forall) _ | .Apply (.UOp .exists) _ | .Apply (.UOp .lambda) _ => true
  | _ => false

private abbrev closedAtRoot (t : Term) : Term := __eo_is_closed_rec t Term.__eo_List_nil

private theorem closedApply (f x : Term) (h : isBinderHead f = false) :
    closedAtRoot (.Apply f x) = __eo_and (closedAtRoot f) (closedAtRoot x) := by
  unfold closedAtRoot
  rw [__eo_is_closed_rec.eq_def]
  split <;> simp_all [isBinderHead]

private abbrev TermClosed (t : Term) := { r : Term // r = closedAtRoot t }
private abbrev TermClosedCache := Std.HashMap USize ((t : Term) × TermClosed t)
private instance (t : Term) : Inhabited (TermClosed t) := ⟨⟨closedAtRoot t, rfl⟩⟩

private def cachedTermClosed (cache : TermClosedCache) (t : Term) : Option (TermClosed t) := do
  let ⟨t', r⟩ ← cache.get? (Node.termAddr t)
  letI : Decidable (t' = t) := withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t' t fun _ => inferInstance
  if h : t' = t then some (h ▸ r) else none

/-- Evaluate closedness on the shared CPC term in the empty environment.
Binders use Logos's contextual traversal. Cache hits check term equality. -/
private partial def termClosedM (t : Term) : StateM TermClosedCache (TermClosed t) := do
  if let some result := cachedTermClosed (← get) t then return result
  let result ← match h : t with
    | .Apply f x =>
      if hf : isBinderHead f = false then do
        let ⟨cf, hcf⟩ ← termClosedM f
        let ⟨cx, hcx⟩ ← termClosedM x
        pure ⟨__eo_and cf cx, by rw [h, closedApply f x hf, hcf, hcx]⟩
      else pure ⟨closedAtRoot t, rfl⟩
    | .UOp1 _ x => do
      let ⟨cx, hcx⟩ ← termClosedM x
      pure ⟨cx, by rw [h, hcx]; unfold closedAtRoot; symm; rw [__eo_is_closed_rec.eq_def]⟩
    | .UOp2 _ x y => do
      let ⟨cx, hcx⟩ ← termClosedM x
      let ⟨cy, hcy⟩ ← termClosedM y
      pure ⟨__eo_and cx cy, by rw [h, hcx, hcy]; unfold closedAtRoot; symm; rw [__eo_is_closed_rec.eq_def]⟩
    | .UOp3 _ x y z => do
      let ⟨cx, hcx⟩ ← termClosedM x
      let ⟨cy, hcy⟩ ← termClosedM y
      let ⟨cz, hcz⟩ ← termClosedM z
      pure ⟨__eo_and (__eo_and cx cy) cz, by
        rw [h, hcx, hcy, hcz]; unfold closedAtRoot; symm; rw [__eo_is_closed_rec.eq_def]⟩
    | _ => pure ⟨closedAtRoot t, rfl⟩
  modify (·.insert (Node.termAddr t) ⟨t, result⟩)
  return result

/-- `__eo_is_closed t`, visiting each shared subterm outside binders once. -/
def termClosed (t : Term) : { r : Term // r = __eo_is_closed t } :=
  let ⟨r, hr⟩ := (termClosedM t).run' {}
  ⟨r, by rw [hr]; cases t <;> first | rfl | simp [closedAtRoot, __eo_is_closed, __eo_is_closed_rec]⟩

end Telos.Closed
