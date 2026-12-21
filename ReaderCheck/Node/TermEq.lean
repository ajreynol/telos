import ReaderCheck.Node.TermMemo

open Eo

namespace Telos.Node

private def decEqPtr (t s : Term) : Decidable (t = s) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t s fun _ => inferInstance

/-- The applications found equal, by address (`PtrPairs`). -/
private abbrev EqMemo := PtrPairs (α := Term) (· = ·)

private partial def decEqM (t s : Term) : StateM EqMemo (Decidable (t = s)) := do
  match ht : t, hs : s with
  | .Apply f x, .Apply g y =>
    PtrPairs.memo id (fun m g => g m) t s (sameTerm t) (sameTerm s) (fun _ => decEqPtr t s) isTrue
      (fun _ => do
        match ← decEqM f g with
        | isFalse hfg => return isFalse fun h => hfg (Term.Apply.inj (ht ▸ hs ▸ h)).1
        | isTrue hfg =>
          match ← decEqM x y with
          | isFalse hxy => return isFalse fun h => hxy (Term.Apply.inj (ht ▸ hs ▸ h)).2
          | isTrue hxy => return isTrue (by rw [ht, hs, hfg, hxy]))
      (fun | isTrue h => some ⟨h⟩ | isFalse _ => none)
  | _, _ => return decEqPtr t s

/-- Compare CPC terms, reusing comparisons of shared applications. -/
def decTermEq (t s : Term) : Decidable (t = s) := (decEqM t s).run' {}

end Telos.Node
