import Telos.Core.CheckType

/-! Run Logos's commands with one cache for their Eunoia type checks. -/

open Eo

namespace Telos.FastCheck

private def pushProven (t : Term) (s : CState) :
    StateM CheckType.Cache { st : CState // st = __eo_push_proven t s } := do
  let ⟨b, hb⟩ ← CheckType.isBool t
  return ⟨__eo_push_proven_check b t s, by rw [hb]; rfl⟩

private def stepPop (s cursor : CState) (r : CRule) (args : CArgList) (ps : CIndexList) :
    StateM CheckType.Cache { st : CState // st = __eo_invoke_cmd_step_pop s cursor r args ps } := do
  match hc : cursor with
  | .cons (.assume_push a) rest =>
    let ⟨st, h⟩ ← pushProven (__eo_cmd_step_pop_proven s r args a ps) rest
    return ⟨st, by rw [hc]; exact h⟩
  | .cons (.assume _) rest | .cons (.proven _) rest =>
    have h : __eo_invoke_cmd_step_pop s rest r args ps = __eo_invoke_cmd_step_pop s cursor r args ps := by
      rw [hc]; rfl
    cast (congrArg (fun v => StateM CheckType.Cache { st : CState // st = v }) h) (stepPop s rest r args ps)
  | .nil | .Stuck => return ⟨.Stuck, by rw [hc]; rfl⟩

/-- Invoke one command, reusing the types computed by earlier commands. -/
def invoke (s : CState) (cmd : CCmd) :
    StateM CheckType.Cache { st : CState // st = __eo_invoke_cmd s cmd } := do
  if h : (s matches .Stuck) then
    return ⟨.Stuck, by cases s <;> simp_all [__eo_invoke_cmd]⟩
  else
    match c : cmd with
    | .step r args ps =>
      let ⟨st, hs⟩ ← pushProven (__eo_cmd_step_proven s r args ps) s
      return ⟨st, by rw [c, hs]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .step_pop r args ps =>
      let ⟨st, hs⟩ ← stepPop s s r args ps
      return ⟨st, by rw [c, hs]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .assume_push t =>
      let ⟨b, hb⟩ ← CheckType.isBool t
      return ⟨__eo_push_assume_check (__eo_and b (__eo_is_closed t)) t s, by
        rw [c, hb]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .check_proven _ => return ⟨__eo_invoke_cmd s cmd, rfl⟩

private def run (s : CState) (cmds : CCmdList) :
    StateM CheckType.Cache { st : CState // st = __eo_invoke_cmd_list s cmds } := do
  match hCmds : cmds with
  | .nil => return ⟨s, by rw [hCmds]; rfl⟩
  | .cons cmd rest =>
    let ⟨st, h⟩ ← invoke s cmd
    have hRun : __eo_invoke_cmd_list st rest = __eo_invoke_cmd_list s cmds := by
      rw [hCmds, __eo_invoke_cmd_list, h]
    cast (congrArg (fun v => StateM CheckType.Cache { out : CState // out = v }) hRun) (run st rest)

def runFromEmpty (cmds : CCmdList) : CState := ((run .nil cmds).run' {}).1

theorem runFromEmpty_eq (cmds : CCmdList) :
    runFromEmpty cmds = __eo_invoke_cmd_list .nil cmds := ((run .nil cmds).run' {}).2

end Telos.FastCheck
