import Telos.Core.Check.CheckType
import Telos.Core.Check.Closed
import Telos.Core.Check.BvPolyNorm
import Telos.Core.Native.BvRules
import Telos.Core.Native.AndElim
import Telos.Core.Native.Rules

/-! Run Logos's commands with shared caches for types and conjunction views,
the closedness of assumptions checked on shared terms (`Closed.termClosed`),
and the facts of the state kept in an array too (`St`), so that a premise is
read in constant time instead of by walking the state from its top. -/

open Eo

namespace Telos.FastCheck

structure Cache where
  types : CheckType.Cache := {}
  conjuncts : NativeAndElim.Cache := {}

private def isBool (t : Term) : StateM Cache { b : Term // b = __eo_is_bool_type t } :=
  fun ⟨types, conjuncts⟩ =>
    let (b, types) := (CheckType.isBool t).run types
    (b, ⟨types, conjuncts⟩)

/-- The facts of a state, from the top. -/
def terms : CState → List Term
  | .cons obj rest => __eo_StateObj_proven obj :: terms rest
  | .nil | .Stuck => []

/-- `arr` holds the facts of `s`, from the bottom. -/
def Mirror (s : CState) (arr : Array Term) : Prop := terms s = arr.toList.reverse

/-- The `i`-th fact from the top of the state that `arr` mirrors. -/
def lookup (arr : Array Term) (i : Int) : Term :=
  if h : 0 ≤ i ∧ i.toNat < arr.size then arr[arr.size - 1 - i.toNat] else .Boolean true

private theorem factAt_terms (s : CState) (i : Int) :
    NativeRules.factAt s i =
      if i < 0 then .Boolean true else (terms s).getD i.toNat (.Boolean true) := by
  induction s generalizing i with
  | cons obj rest ih =>
    by_cases h0 : i = 0
    · subst h0; cases obj <;> simp [NativeRules.factAt, terms, __eo_StateObj_proven]
    · simp only [NativeRules.factAt, beq_iff_eq, h0, ↓reduceIte, ih, terms]
      by_cases hn : i < 0
      · simp [hn, show i - 1 < 0 by omega]
      · have : i.toNat = (i - 1).toNat + 1 := by omega
        simp only [hn, show ¬ (i - 1 < 0) by omega, ↓reduceIte]
        rw [this, List.getD_cons_succ]
  | nil | Stuck => simp [NativeRules.factAt, terms]

private theorem lookup_eq (arr : Array Term) (i : Int) :
    lookup arr i = if i < 0 then .Boolean true else arr.toList.reverse.getD i.toNat (.Boolean true) := by
  unfold lookup
  split
  · rename_i h
    have hi : ¬ i < 0 := by omega
    have hl : i.toNat < arr.toList.length := by simp; omega
    simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_reverse hl]
    simp [Array.getElem?_eq_getElem (show arr.size - 1 - i.toNat < arr.size by omega)]
  · rename_i h
    split
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl

theorem lookup_mirror {s : CState} {arr : Array Term} (h : Mirror s arr) (i : Int) :
    lookup arr i = __eo_state_proven_nth s i := by
  have h' : terms s = arr.toList.reverse := h
  rw [← NativeRules.factAt_eq, factAt_terms, lookup_eq, h']

private theorem mirror_push {s : CState} {arr : Array Term} (h : Mirror s arr) (obj : CStateObj) :
    Mirror (.cons obj s) (arr.push (__eo_StateObj_proven obj)) := by
  have h' : terms s = arr.toList.reverse := h
  simp [Mirror, terms, h']

private theorem mirror_rebuild (s : CState) : Mirror s (terms s).reverse.toArray := by
  simp [Mirror]

/-- The array of a state after pushing `t` if `b` holds. -/
private def pushArr : Term → Term → Array Term → Array Term
  | .Boolean true, t, arr => arr.push t
  | _, _, _ => #[]

/-- `n` facts popped. -/
private def popN (arr : Array Term) : Nat → Array Term
  | 0 => arr
  | n + 1 => popN arr.pop n

private theorem popN_rev (arr : Array Term) (n : Nat) :
    (popN arr n).toList.reverse = arr.toList.reverse.drop n := by
  induction n generalizing arr with
  | zero => rfl
  | succ n ih => rw [popN, ih, Array.toList_pop, ← List.tail_reverse, List.drop_tail]

/-- A checker state, with its facts in an array. -/
structure St where
  state : CState
  facts : Array Term
  mirror : Mirror state facts

def St.empty : St := ⟨.nil, #[], rfl⟩

private def step (s : CState) (arr : Array Term) (hm : Mirror s arr) (r : CRule) (args : CArgList)
    (ps : CIndexList) :
    StateM Cache { result : Term // result = __eo_cmd_step_proven s r args ps } :=
  match r, args, ps with
  | .and_elim, .cons (.Numeral (.ofNat i)) .nil, .cons j .nil =>
    fun ⟨types, conjuncts⟩ =>
      let (⟨result, h⟩, conjuncts) := (NativeAndElim.get (lookup arr j) i).run conjuncts
      (⟨result, by rw [h, lookup_mirror hm]; rfl⟩, ⟨types, conjuncts⟩)
  | .bv_poly_norm, .cons t .nil, .nil =>
    fun ⟨types, conjuncts⟩ =>
      let (⟨result, h⟩, types) := (BvPolyNorm.prog t).run types
      (⟨result, by rw [h]; rfl⟩, ⟨types, conjuncts⟩)
  | r, args, ps =>
    match NativeStrings.bvStep s (lookup arr) (lookup_mirror hm) r args ps with
    | some result => pure result
    | none => pure (NativeRules.step s (lookup arr) (lookup_mirror hm) r args ps)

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

@[csimp] private theorem pushFact_csimp : @__eo_push_proven_check = @pushFact :=
  funext fun b => funext fun t => funext fun s => (pushFact_eq b t s).symm

private def pushAssume : Term → Term → CState → CState
  | .Boolean true, t, s => .cons (.assume_push t) s
  | _, _, _ => .Stuck

@[csimp] private theorem pushAssume_csimp : @__eo_push_assume_check = @pushAssume := rfl

/-- `check_proven`: the top fact is `t`. -/
private def checkProven : CState → Term → CState
  | .cons (.proven f) s, t => pushFact (__eo_eq f t) f s
  | _, _ => .Stuck

@[csimp] private theorem checkProven_csimp : @__eo_invoke_cmd_check_proven = @checkProven := rfl

private theorem mirror_pushFact {s : CState} {arr : Array Term} (h : Mirror s arr) (b t : Term) :
    Mirror (pushFact b t s) (pushArr b t arr) := by
  unfold pushFact pushArr
  split
  · exact mirror_push h (.proven _)
  · split
    · simp_all
    · rfl

private theorem mirror_pushAssume {s : CState} {arr : Array Term} (h : Mirror s arr) (b t : Term) :
    Mirror (__eo_push_assume_check b t s) (pushArr b t arr) := by
  unfold __eo_push_assume_check pushArr
  split
  · exact mirror_push h (.assume_push _)
  · split
    · simp_all
    · rfl

private def pushProven (t : Term) (s : CState) (arr : Array Term) (h : Mirror s arr) :
    StateM Cache { p : CState × Array Term // p.1 = __eo_push_proven t s ∧ Mirror p.1 p.2 } := do
  let ⟨b, hb⟩ ← isBool t
  return ⟨(pushFact b t s, pushArr b t arr), by show pushFact b t s = _; rw [hb, pushFact_eq]; rfl,
    mirror_pushFact h b t⟩

/-- `step_pop`: walk `cursor` down from `s` to the last pushed assumption, `n`
facts below the top, then replace the facts down to it by the step's. -/
private def stepPop (s : CState) (arr : Array Term) (hm : Mirror s arr) (cursor : CState) (n : Nat)
    (hn : terms cursor = (terms s).drop n) (r : CRule) (args : CArgList) (ps : CIndexList) :
    StateM Cache { p : CState × Array Term //
      p.1 = __eo_invoke_cmd_step_pop s cursor r args ps ∧ Mirror p.1 p.2 } := do
  match hc : cursor with
  | .cons (.assume_push a) rest =>
    let ⟨f, hf⟩ := NativeRules.stepPop s (lookup arr) (lookup_mirror hm) r args a ps
    have hr : Mirror rest (popN arr (n + 1)) := by
      have hm' : terms s = arr.toList.reverse := hm
      have := congrArg List.tail hn
      rw [hc] at this
      simp only [terms, List.tail_cons, List.tail_drop] at this
      rw [Mirror, popN_rev, ← hm', this]
    let ⟨p, hp, hpm⟩ ← pushProven f rest (popN arr (n + 1)) hr
    return ⟨p, by rw [hc, hp, hf]; rfl, hpm⟩
  | .cons (.assume _) rest | .cons (.proven _) rest =>
    have h : __eo_invoke_cmd_step_pop s rest r args ps = __eo_invoke_cmd_step_pop s cursor r args ps := by
      rw [hc]; rfl
    have hn' : terms rest = (terms s).drop (n + 1) := by
      have := congrArg List.tail hn
      rw [hc] at this
      simpa only [terms, List.tail_cons, List.tail_drop] using this
    cast (congrArg (fun v => StateM Cache { p : CState × Array Term //
        p.1 = v ∧ Mirror p.1 p.2 }) h)
      (stepPop s arr hm rest (n + 1) hn' r args ps)
  | .nil | .Stuck => return ⟨(.Stuck, #[]), by rw [hc]; rfl, rfl⟩

/-- Invoke one command, reusing types and conjunction views from earlier commands. -/
def invoke (s : CState) (arr : Array Term) (hm : Mirror s arr) (cmd : CCmd) :
    StateM Cache { st : St // st.state = __eo_invoke_cmd s cmd } := do
  if h : (s matches .Stuck) then
    return ⟨⟨.Stuck, #[], rfl⟩, by cases s <;> simp_all [__eo_invoke_cmd]⟩
  else
    match c : cmd with
    | .step r args ps =>
      let ⟨f, hf⟩ ← step s arr hm r args ps
      let ⟨p, hp, hpm⟩ ← pushProven f s arr hm
      return ⟨⟨p.1, p.2, hpm⟩, by
        show p.1 = _
        rw [c, hp, hf]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .step_pop r args ps =>
      let ⟨p, hp, hpm⟩ ← stepPop s arr hm s 0 rfl r args ps
      return ⟨⟨p.1, p.2, hpm⟩, by
        show p.1 = _
        rw [c, hp]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .assume_push t =>
      let ⟨b, hb⟩ ← isBool t
      let ⟨k, hk⟩ := Closed.termClosed t
      return ⟨⟨__eo_push_assume_check (__eo_and b k) t s, pushArr (__eo_and b k) t arr,
          mirror_pushAssume hm _ _⟩, by
        show __eo_push_assume_check _ t s = _
        rw [c, hb, hk]; cases s <;> simp_all [__eo_invoke_cmd]⟩
    | .check_proven t =>
      -- once per proof: the array is rebuilt
      have hst : __eo_invoke_cmd_check_proven s t = __eo_invoke_cmd s cmd := by
        rw [c]; cases s <;> simp_all [__eo_invoke_cmd]
      let st := __eo_invoke_cmd_check_proven s t
      return ⟨⟨st, (terms st).reverse.toArray, mirror_rebuild st⟩, hst⟩

private def run (st : St) (cmds : CCmdList) :
    StateM Cache { out : St // out.state = __eo_invoke_cmd_list st.state cmds } := do
  match hCmds : cmds with
  | .nil => return ⟨st, by rw [hCmds]; rfl⟩
  | .cons cmd rest =>
    let ⟨st', h⟩ ← invoke st.state st.facts st.mirror cmd
    have hRun : __eo_invoke_cmd_list st'.state rest = __eo_invoke_cmd_list st.state cmds := by
      rw [hCmds, __eo_invoke_cmd_list, h]
    cast (congrArg (fun v => StateM Cache { out : St // out.state = v }) hRun) (run st' rest)

def runFromEmpty (cmds : CCmdList) : CState := ((run St.empty cmds).run' {}).1.state

theorem runFromEmpty_eq (cmds : CCmdList) :
    runFromEmpty cmds = __eo_invoke_cmd_list .nil cmds := ((run St.empty cmds).run' {}).2

end Telos.FastCheck
