import TelosProofs.Core.LogosFacts
import Cpc.Proofs.RuleLemmas
import Cpc.Proofs.RuleSupport.SubstituteTypeSupport

/-!
# A step from valid premises

`LogosFacts.step_sound`, from Logos's `cmd_step_proven_facts_of_invariants`: the
checker's invariants hold of a state of valid proven facts (`provenState`), so a
step from it has a conclusion true in every well-formed model.
-/

open Eo
open Smtm
open SmtEval

namespace Telos

/-- Logos's `eo_interprets M t true`, unfolded. -/
theorem eo_interprets_true_iff (M : SmtModel) (t : Term) :
    eo_interprets M t true ↔ HasBoolType t ∧ TrueIn M t := by
  constructor
  · intro h
    cases h with
    | intro_true hTy hEval => exact ⟨hTy, hEval⟩
  · intro ⟨hTy, hEval⟩
    exact smt_interprets.intro_true M _ hTy hEval

/-- `Valid` is Logos's notion of a valid formula. -/
theorem valid_iff (t : Term) :
    Valid t ↔ RuleProofs.eo_has_bool_type t ∧ ∀ M, model_wf M → eo_interprets M t true := by
  constructor
  · intro ⟨hTy, hTrue⟩
    exact ⟨hTy, fun M hM => (eo_interprets_true_iff M t).2 ⟨hTy, hTrue M hM⟩⟩
  · intro ⟨hTy, hInt⟩
    exact ⟨hTy, fun M hM => ((eo_interprets_true_iff M t).1 (hInt M hM)).2⟩

theorem stateAssumes_provenState : ∀ Ps : List Term, stateAssumes (provenState Ps) = Term.Boolean true
  | [] => rfl
  | _ :: Ps => by simp only [provenState, stateAssumes]; exact stateAssumes_provenState Ps

theorem statePushes_provenState : ∀ Ps : List Term, statePushes (provenState Ps) = Term.Boolean true
  | [] => rfl
  | _ :: Ps => by simp only [provenState, statePushes]; exact statePushes_provenState Ps

theorem typeof_bool_of {P : Term} (h : HasBoolType P) : __eo_typeof P = Term.Bool := by
  apply SubstituteSupport.eo_typeof_eq_of_smt_type_eq _ _
  · show __smtx_typeof (__eo_to_smt P) ≠ SmtType.None
    rw [h]; simp
  · simp [__eo_to_smt_type, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
      SmtEval.native_and]
  · rw [h]; rfl

theorem ne_stuck_of_valid {P : Term} (h : Valid P) : P ≠ Term.Stuck := by
  intro he
  have := h.1
  rw [he] at this
  unfold HasBoolType at this
  rw [show __eo_to_smt Term.Stuck = SmtTerm.None from rfl, __smtx_typeof.eq_def] at this
  cases this

theorem interprets_of_valid {P : Term} (h : Valid P) (M : SmtModel) (hM : model_wf M) :
    eo_interprets M P true :=
  ((valid_iff P).1 h).2 M hM

theorem provenState_invariants (M : SmtModel) (hM : model_wf M) :
    ∀ Ps : List Term, (∀ P ∈ Ps, Valid P) →
      checkerLocalTruthInvariant M (provenState Ps) ∧
      checkerAssumptionStabilityInvariant M (provenState Ps) ∧
      checkerTypeInvariant (provenState Ps) ∧ checkerTranslationInvariant (provenState Ps)
  | [], _ => ⟨trivial, trivial, trivial, trivial⟩
  | P :: Ps, h => by
    obtain ⟨ih₁, ih₂, ih₃, ih₄⟩ := provenState_invariants M hM Ps fun Q hQ => h Q (by simp [hQ])
    have hP := h P (by simp)
    refine ⟨⟨⟨fun _ _ => interprets_of_valid hP M hM, fun N hN _ _ _ => interprets_of_valid hP N hN⟩, ih₁⟩, ih₂,
      ⟨ne_stuck_of_valid hP, typeof_bool_of hP.1, ih₃⟩, ⟨?_, ih₄⟩⟩
    show __smtx_typeof (__eo_to_smt P) ≠ SmtType.None
    rw [hP.1]; simp

theorem provenState_ne_stuck : ∀ Ps : List Term, provenState Ps ≠ CState.Stuck
  | [] => by simp [provenState]
  | _ :: _ => by simp [provenState]

/-- **A step from valid premises has a valid conclusion.** -/
theorem step_sound_of_logos (Ps : List Term) (r : CRule) (args : CArgList) (idx : CIndexList)
    (hPs : ∀ P ∈ Ps, Valid P) (hT : cmdTranslationOk (CCmd.step r args idx))
    (hB : HasBoolType (__eo_cmd_step_proven (provenState Ps) r args idx)) :
    Valid (__eo_cmd_step_proven (provenState Ps) r args idx) := by
  refine ⟨hB, fun M hM => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := provenState_invariants M hM Ps hPs
  have hF := cmd_step_proven_facts_of_invariants M hM (provenState Ps) (provenState_ne_stuck Ps)
    r args idx h₁ h₂ h₃ h₄ hT (typeof_bool_of hB)
  have := hF.true_of_context
    (by rw [stateAssumes_provenState]; exact RuleProofs.eo_interprets_true M)
    (by rw [statePushes_provenState]; exact RuleProofs.eo_interprets_true M)
  exact ((eo_interprets_true_iff M _).1 this).2

end Telos
