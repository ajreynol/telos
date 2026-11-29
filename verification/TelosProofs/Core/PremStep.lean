import TelosProofs.Core.Template
import TelosProofs.Core.Congruence

/-!
# Steps by a rule from premises

A rule with premises (`TRule.premPats`) takes, in `Certified.prem`, certified
rewrites that prove its premises. `TRule.premOk_equiv`: under `TRule.PremOk`,
equivalent premises make the step an equivalence, by Logos's soundness of the
rule's step from valid premises (`LogosFacts.step_sound`) and the generated
equation of its program (`TRule.prog_eq`).
-/

open Eo Smtm

namespace Telos

/-- **A step by a rule from equivalent premises is an equivalence**: Logos's
soundness of the step (`LogosFacts.step_sound`). -/
theorem TRule.premOk_equiv [LogosFacts] {r : TRule} {args : List Node} {ps : List (Node × Node)}
    {n m : Node} (h : r.PremOk args ps n m) (hps : ∀ p ∈ ps, p.1.Equiv p.2) : n.Equiv m := by
  obtain ⟨hS, hp, -⟩ := h
  obtain ⟨hT, hstep⟩ := TRule.sides_step hS
  have hP : r.premTerms (args.map Node.toEo) = ps.map fun p => eqFormula p.1 p.2 := by
    unfold TRule.prems at hp
    split at hp
    · exact TRule.premTerms_of hp
    · exact absurd hp (by simp)
  have hvalid : ∀ P ∈ r.premTerms (args.map Node.toEo), Valid P := by
    rw [hP]
    simp only [List.mem_map]
    rintro _ ⟨p, hm, rfl⟩
    exact (Node.equiv_iff_termEquiv _ _).1 (hps p hm)
  have hB : HasBoolType (__eo_cmd_step_proven (provenState (r.premTerms (args.map Node.toEo))) r.rule
      (TRule.argList args) (idxList r.premPats.length)) := by
    rw [hstep]
    have := hS.2.2.1
    rw [Node.smtTypeF_eq] at this
    rw [← Template.toEo_eq]; exact this
  have := LogosFacts.step_sound _ _ _ _ hvalid hT hB
  rw [hstep] at this
  exact (Node.equiv_iff_termEquiv _ _).2 this

end Telos
