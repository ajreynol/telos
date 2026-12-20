import Cpc.Api
import Telos.Core.Check.FastCheck
import Telos.Core.Check.FastTranslation

/-!
# Checking printed CPC proofs

Parse the printed text again, then check the parsed assumptions and commands
with the cached CPC checker. The verdict
includes both translation side conditions, even for a valid refutation.
-/

namespace Telos.Frontend.ProofCheck

open Eo

/-- The parser gives assumptions in file order, so the last goes on top.
Input assumptions are distinct from the scoped assumptions of a step. -/
private def pushInput (s : CState) (a : Term) : CState :=
  let b := (CheckType.isBool a).run' {}
  match __eo_and b.val (Closed.termClosed a).val with
  | .Boolean true => .cons (.assume a) s
  | _ => .Stuck

private theorem pushInput_eq : pushInput = logos_invoke_input_assume := by
  funext s a
  unfold pushInput logos_invoke_input_assume
  simp only [((CheckType.isBool a).run' {}).property, (Closed.termClosed a).property]
  rw [__eo_push_input_assume_check.eq_def]
  split <;> simp_all

private def initial (assums : List Term) : FastCheck.St :=
  let s := assums.foldl pushInput CState.nil
  ⟨s, (FastCheck.terms s).reverse.toArray, by simp [FastCheck.Mirror]⟩

private def refutation (assums : List Term) (cmds : CCmdList) : Bool :=
  let result := (FastCheck.run (initial assums) cmds).run' {}
  __eo_state_is_closed (__eo_invoke_cmd_check_proven result.val.state (.Boolean false))

private theorem refutation_eq (assums : List Term) (cmds : CCmdList) :
    refutation assums cmds = logos_check_refutation assums cmds := by
  unfold logos_check_refutation __eo_state_is_refutation
  rw [← pushInput_eq]
  exact congrArg (fun out => __eo_state_is_closed (__eo_invoke_cmd_check_proven out (.Boolean false)))
    ((FastCheck.run (initial assums) cmds).run' {}).property

def verdict (assums : List Term) (cmds : CCmdList) : Verdict :=
  if !refutation assums cmds then .incorrect
  else if !(assums.all fun a => decide (eoHasSmtTranslation a)) then .incomplete
  else if !decide (CmdListTranslationOk cmds) then .incomplete
  else .correct

theorem verdict_eq (assums : List Term) (cmds : CCmdList) :
    verdict assums cmds = logos_verdict assums cmds := by
  unfold verdict logos_verdict logos_check_translatableAssumptionList logos_check_cmdListTranslationOk
  rw [refutation_eq]
  congr
  all_goals first | apply Subsingleton.elim | funext a; congr

def check (text : String) : Except String Verdict :=
  match parseProof text with
  | .ok (assums, cmds) => .ok (verdict assums cmds)
  | .error e => .error e

theorem check_eq (text : String) : check text = logos_check_proof text := by
  unfold check logos_check_proof
  cases parseProof text with
  | error => rfl
  | ok p => cases p; simp only [verdict_eq]

/-- Check the artifact that will actually be returned to the caller. -/
def validate (text : String) : Except String Unit :=
  match check text with
  | .ok .correct => pure ()
  | .ok _ => throw "internal error: Logos does not accept the printed proof"
  | .error e => throw s!"internal error: Logos cannot parse the printed proof: {e}"

end Telos.Frontend.ProofCheck
