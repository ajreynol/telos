import Telos.Core.Check.CheckType
import Telos.Core.Check.Closed
import Telos.Core.Check.BvPolyNorm
import Telos.Core.Native.BvRules
import Telos.Core.Native.AndElim
import Telos.Core.Native.Rules

/-! Run Logos's commands with shared caches for types and conjunction views,
and the closedness of assumptions checked on shared terms (`Closed.termClosed`). -/

open Eo

namespace Telos.FastCheck

structure Cache where
  types : CheckType.Cache := {}
  conjuncts : NativeAndElim.Cache := {}

private def isBool (t : Term) : StateM Cache { b : Term // b = __eo_is_bool_type t } :=
  fun ⟨types, conjuncts⟩ =>
    let (b, types) := (CheckType.isBool t).run types
    (b, ⟨types, conjuncts⟩)

private def step (s : CState) (r : CRule) (args : CArgList) (ps : CIndexList) :
    StateM Cache { result : Term // result = __eo_cmd_step_proven s r args ps } :=
  match r, args, ps with
  | .and_elim, .cons (.Numeral (.ofNat i)) .nil, .cons j .nil =>
    fun ⟨types, conjuncts⟩ =>
      let (⟨result, h⟩, conjuncts) := (NativeAndElim.get (NativeRules.factAt s j) i).run conjuncts
      (⟨result, by rw [h, NativeRules.factAt_eq]; rfl⟩, ⟨types, conjuncts⟩)
  | .bv_poly_norm, .cons t .nil, .nil =>
    fun ⟨types, conjuncts⟩ =>
      let (⟨result, h⟩, types) := (BvPolyNorm.prog t).run types
      (⟨result, by rw [h]; rfl⟩, ⟨types, conjuncts⟩)
  | r, args, ps =>
    match NativeStrings.bvStep s r args ps with
    | some result => pure result
    | none => pure (NativeRules.step s r args ps)

private def closed : CState → Bool
  | .cons (.assume_push _) _ => false
  | .cons _ rest => closed rest
  | .nil => true
  | .Stuck => false

private theorem closed_eq (s : CState) : closed s = __eo_state_is_closed s := by
  induction s with
  | cons obj rest ih => cases obj <;> first | exact ih | rfl
  | nil | Stuck => rfl

@[csimp] theorem closed_csimp : @__eo_state_is_closed = @closed :=
  funext fun s => (closed_eq s).symm

private def pushFact : Term → Term → CState → CState
  | .Boolean true, t, s => .cons (.proven t) s
  | _, _, _ => .Stuck

private theorem pushFact_eq (b t : Term) (s : CState) :
    pushFact b t s = __eo_push_proven_check b t s := rfl

private def pushProven (t : Term) (s : CState) :
    StateM Cache { st : CState // st = __eo_push_proven t s } := do
  let ⟨b, hb⟩ ← isBool t
  return ⟨pushFact b t s, by rw [hb, pushFact_eq]; rfl⟩

private def stepPop (s cursor : CState) (r : CRule) (args : CArgList) (ps : CIndexList) :
    StateM Cache { st : CState // st = __eo_invoke_cmd_step_pop s cursor r args ps } := do
  match hc : cursor with
  | .cons (.assume_push a) rest =>
    let ⟨f, hf⟩ := NativeRules.stepPop s r args a ps
    let ⟨st, h⟩ ← pushProven f rest
    return ⟨st, by rw [hc, h, hf]; rfl⟩
  | .cons (.assume _) rest | .cons (.proven _) rest =>
    have h : __eo_invoke_cmd_step_pop s rest r args ps = __eo_invoke_cmd_step_pop s cursor r args ps := by
      rw [hc]; rfl
    cast (congrArg (fun v => StateM Cache { st : CState // st = v }) h) (stepPop s rest r args ps)
  | .nil | .Stuck => return ⟨.Stuck, by rw [hc]; rfl⟩

/-- Invoke one command, reusing types and conjunction views from earlier commands. -/
def invoke (s : CState) (cmd : CCmd) :
    StateM Cache { st : CState // st = __eo_invoke_cmd s cmd } := do
  if h : (s matches .Stuck) then
    return ⟨.Stuck, by cases s <;> simp_all [__eo_invoke_cmd]⟩
  else
    match c : cmd with
    | .step r args ps =>
      let ⟨f, hf⟩ ← step s r args ps
      let ⟨st, hs⟩ ← pushProven f s
      return ⟨st, by rw [c, hs, hf]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .step_pop r args ps =>
      let ⟨st, hs⟩ ← stepPop s s r args ps
      return ⟨st, by rw [c, hs]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .assume_push t =>
      let ⟨b, hb⟩ ← isBool t
      let ⟨k, hk⟩ := Closed.termClosed t
      return ⟨__eo_push_assume_check (__eo_and b k) t s, by
        rw [c, hb, hk]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .check_proven _ => return ⟨__eo_invoke_cmd s cmd, rfl⟩

private def run (s : CState) (cmds : CCmdList) :
    StateM Cache { st : CState // st = __eo_invoke_cmd_list s cmds } := do
  match hCmds : cmds with
  | .nil => return ⟨s, by rw [hCmds]; rfl⟩
  | .cons cmd rest =>
    let ⟨st, h⟩ ← invoke s cmd
    have hRun : __eo_invoke_cmd_list st rest = __eo_invoke_cmd_list s cmds := by
      rw [hCmds, __eo_invoke_cmd_list, h]
    cast (congrArg (fun v => StateM Cache { out : CState // out = v }) hRun) (run st rest)

def runFromEmpty (cmds : CCmdList) : CState := ((run .nil cmds).run' {}).1

theorem runFromEmpty_eq (cmds : CCmdList) :
    runFromEmpty cmds = __eo_invoke_cmd_list .nil cmds := ((run .nil cmds).run' {}).2

end Telos.FastCheck
