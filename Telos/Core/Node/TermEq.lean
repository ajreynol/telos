import Telos.Core.Node.OfEo

open Eo

namespace Telos.Node

private def decEqPtr (t s : Term) : Decidable (t = s) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) t s fun _ => inferInstance

private abbrev EqMemo := Std.HashMap (USize × USize) ((t : Term) × { s : Term // t = s })

private def matched (memo : EqMemo) (key : USize × USize) (t s : Term) : Option (PLift (t = s)) := do
  let ⟨u, v, huv⟩ ← memo.get? key
  letI := decEqPtr u t
  if hut : u = t then
    letI := decEqPtr v s
    if hvs : v = s then some ⟨hut.symm.trans (huv.trans hvs)⟩ else none
  else none

private partial def decEqM (t s : Term) : StateM EqMemo (Decidable (t = s)) := do
  match ht : t, hs : s with
  | .Apply f x, .Apply g y =>
    let key := (termAddr t, termAddr s)
    if key.1 == key.2 then return decEqPtr t s
    if let some h := matched (← get) key t s then return isTrue h.down
    match ← decEqM f g with
    | isFalse hfg => return isFalse fun h => hfg (Term.Apply.inj (ht ▸ hs ▸ h)).1
    | isTrue hfg =>
      match ← decEqM x y with
      | isFalse hxy => return isFalse fun h => hxy (Term.Apply.inj (ht ▸ hs ▸ h)).2
      | isTrue hxy =>
        have h : t = s := by rw [ht, hs, hfg, hxy]
        modify (·.insert key ⟨t, s, h⟩)
        return isTrue h
  | _, _ => return decEqPtr t s

/-- Compare CPC terms, reusing comparisons of shared applications. -/
def decTermEq (t s : Term) : Decidable (t = s) := (decEqM t s).run' {}

end Telos.Node
