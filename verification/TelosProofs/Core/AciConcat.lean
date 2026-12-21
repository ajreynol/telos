import TelosProofs.Core.Template
import TelosProofs.Core.Node.CheckedTypeSound

/-!
# Concatenations of strings as Eunoia lists

The translation of a concatenation of strings is the Eunoia list of its
components, ending in `""` (`toEo_concat`).
-/

open Eo Smtm SmtEval

-- (the proofs are about Logos's own list constructors)
set_option linter.internalConstructors false

namespace Telos

namespace AciConcatProof

open Node (termTy termTy_toEo)

abbrev f : Term := .UOp .str_concat
abbrev nil : Term := .String []

/-- The Eunoia list `(str.++ x₁ (str.++ x₂ … ""))`. -/
def chain (l : List Term) : Term := eoRightAssocNil .str_concat nil l

theorem chain_cons (x : Term) (l : List Term) : chain (x :: l) = .Apply (.Apply f x) (chain l) := rfl

def IsConcat (cs : Array Node) : Prop :=
  2 ≤ cs.size ∧ ∃ a, cs[0]? = some a ∧ a.smtType = .Seq .Char

theorem isConcat_sound {cs : Array Node} (h : AciConcat.isConcat cs = true) : IsConcat cs := by
  simp only [AciConcat.isConcat, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨hs, a, ha, ht⟩ := h
  exact ⟨hs, a, ha, Node.checkedType_sound ht⟩

theorem toEo_concat {cs : Array Node} (h : IsConcat cs) :
    (Node.app (.kind .STRING_CONCAT) cs).toEo = chain (cs.toList.map Node.toEo) := by
  obtain ⟨hs, hc⟩ := h
  obtain ⟨l⟩ := cs
  match l, hs, hc with
  | a :: b :: l, _, hc =>
    have ha : a.smtType = .Seq .Char := by
      simpa using hc
    rw [Node.toEo_app]
    show eoRightAssocNil .str_concat (typedNil .str_concat a.toEo) _ = _
    rw [Node.typedNil_eq, termTy_toEo, ha]
    rfl

end AciConcatProof

end Telos
