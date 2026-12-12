import Std.Data.HashMap
import Telos.Core.Native.Arithmetic
import Telos.Core.Node.TermMemo

/-!
# Closed terms

No cvc5 counterpart: the check that a CPC term has no free variables, which
Logos's checker makes of each assumption (`__eo_is_closed`). Logos's program
recurses on the term as a tree; a term that shares its subterms (the terms of
`let`s, the arguments of nested skolems) can be exponentially larger as a tree.
`termClosed` visits each shared subterm once, outside binders, with telos's
copies of Logos's programs (`NativeArithmetic`), equal to Logos's.
-/

open Eo (Term UserOp)

namespace Telos.Closed

open NativeArithmetic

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
private abbrev TermClosedCache := Node.TermMemo closedAtRoot
private instance (t : Term) : Inhabited (TermClosed t) := ⟨⟨closedAtRoot t, rfl⟩⟩

/-- Evaluate closedness on the shared CPC term in the empty environment.
Binders use Logos's contextual traversal. -/
private partial def termClosedM (t : Term) : StateM TermClosedCache (TermClosed t) :=
  Node.TermMemo.memo t fun _ => do
    match h : t with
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

/-- `__eo_is_closed t`, visiting each shared subterm outside binders once. -/
def termClosed (t : Term) : { r : Term // r = Eo.__eo_is_closed t } :=
  let ⟨r, hr⟩ := (termClosedM t).run' {}
  ⟨r, by
    rw [hr, ← __eo_is_closed_same]
    cases t <;> first | rfl | simp [closedAtRoot, __eo_is_closed, __eo_is_closed_rec]⟩

/-- Whether `t` is closed: `__eo_is_closed t` is true. -/
def isClosed (t : Term) : Bool :=
  (termClosed t).1 matches .Boolean true

theorem isClosed_eq (t : Term) : isClosed t = (Eo.__eo_is_closed t == .Boolean true) := by
  have h := (termClosed t).2
  unfold isClosed
  generalize (termClosed t).1 = r at h ⊢
  subst h
  split <;> simp_all

end Telos.Closed
