import Lean
import ReaderCheck.Node.TermEq
import ReaderCheck.Native.Arithmetic
import TelosTests.Native.Eval
import TelosTests.Native.ReplayGen
import TelosTests.Native.AciNormFast
import Cpc.Logos

/-!
Native replay of CPC rules. The Logos programs in the proofs specify the
results, including rejection of malformed commands.
-/

open Eo SmtEval

namespace Telos.NativeRules

private def dagEq (a b : Term) : Bool := @decide (a = b) (Node.decTermEq a b)

private theorem dagEq_eq (a b : Term) : dagEq a b = native_teq a b := by
  unfold dagEq native_teq
  congr 1

private def same (a b : Term) : Bool :=
  match a, b with
  | .Stuck, _ | _, .Stuck => false
  | a, b => dagEq a b

private def whenEqual (a b t : Term) : Term := if same a b then t else .Stuck

private theorem whenEqual_ite (a b t : Term) :
    whenEqual a b t = __eo_ite (__eo_eq a b) t .Stuck := by
  by_cases ha : a = .Stuck
  · subst a; rfl
  by_cases hb : b = .Stuck
  · subst b; rw [whenEqual, same.eq_2 _ ha, __eo_eq.eq_2 _ ha]; rfl
  rw [whenEqual, same.eq_3 _ _ ha hb, __eo_eq.eq_3 _ _ ha hb, dagEq_eq]
  by_cases h : a = b
  · subst b; simp [__eo_ite, native_ite, native_teq]
  · simp [__eo_ite, native_ite, native_teq, h, Ne.symm h]

private theorem whenEqual_requires (a b t : Term) :
    whenEqual a b t = __eo_requires a b t := by
  unfold whenEqual same __eo_requires
  split <;> simp_all [dagEq_eq, native_ite, native_teq, native_not]

private theorem equal_is_true (a b : Term) : same a b = true ↔ __eo_eq a b = .Boolean true := by
  by_cases ha : a = .Stuck
  · subst a; simp [same, __eo_eq]
  by_cases hb : b = .Stuck
  · subst b; rw [same.eq_2 _ ha, __eo_eq.eq_2 _ ha]; simp
  rw [same.eq_3 _ _ ha hb, __eo_eq.eq_3 _ _ ha hb, dagEq_eq]
  simp [native_teq, eq_comm]

private theorem requires_true (a t : Term) :
    __eo_requires a (.Boolean true) t = if a = .Boolean true then t else .Stuck := by
  by_cases h : a = .Boolean true <;> simp [__eo_requires, native_teq, native_ite, native_not, h]

private theorem and_is_true (a b : Term) :
    __eo_and a b = .Boolean true ↔ a = .Boolean true ∧ b = .Boolean true := by
  unfold __eo_and
  split
  · simp [native_and]
  · simp [__eo_requires, native_ite, native_teq, native_not]
    split <;> simp
  · simp_all

private def apply (f x : Term) : Term :=
  match f, x with
  | .Stuck, _ | _, .Stuck => .Stuck
  | f, x => .Apply f x

private theorem apply_eq (f x : Term) : apply f x = __eo_mk_apply f x := rfl

private def eqLeft (t : Term) : Term := .Apply (.UOp .eq) t

@[match_pattern] private def app2 (op : UserOp) (a b : Term) : Term := .Apply (.Apply (.UOp op) a) b

/-- Read a relative premise index using the checker state's stack. -/
def factAt (s : CState) (i : Int) : Term :=
  match s with
  | .cons obj rest =>
    if i == 0 then
      match obj with
      | .assume t | .assume_push t | .proven t => t
    else factAt rest (i - 1)
  | .nil | .Stuck => .Boolean true

theorem factAt_eq (s : CState) (i : Int) : factAt s i = __eo_state_proven_nth s i := by
  induction s generalizing i with
  | cons obj rest ih =>
    by_cases hi : i = 0
    · subst i; cases obj <;> rfl
    · simp [factAt, hi, __eo_state_proven_nth.eq_2 i obj rest hi, ih,
        native_zplus, native_zneg, Int.sub_eq_add_neg]
  | nil | Stuck => rfl

@[csimp] theorem factAt_csimp : @__eo_state_proven_nth = @factAt :=
  funext fun s => funext fun i => (factAt_eq s i).symm

/-- The premises at `ps`, read through `look` (`factAt` of a state, or an
array that mirrors it). -/
private def facts (look : Int → Term) : CIndexList → List Term
  | .nil => []
  | .cons i rest => look i :: facts look rest

private def conjunction : List Term → Term
  | [] => .Boolean true
  | t :: ts => .Apply (.Apply (.UOp .and) t) (conjunction ts)

private theorem conjunction_ne_stuck (ts : List Term) : conjunction ts ≠ .Stuck := by
  cases ts <;> simp [conjunction]

private theorem nil_of_conjunction (ts : List Term) :
    __eo_get_nil_rec (.UOp .and) (conjunction ts) = .Boolean true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [conjunction, __eo_get_nil_rec.eq_3, ih] <;> first | rfl | decide

private theorem facts_eq {s : CState} {look : Int → Term}
    (hl : ∀ i, look i = __eo_state_proven_nth s i) (ps : CIndexList) :
    conjunction (facts look ps) = __eo_mk_premise_list (.UOp .and) ps s := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    rw [facts, conjunction, hl, __eo_mk_premise_list, ← ih, __eo_cons]
    have h : __eo_is_list (.UOp .and) (conjunction (facts look ps)) = .Boolean true := by
      rw [__eo_is_list.eq_3 _ _ (by decide) (conjunction_ne_stuck _), nil_of_conjunction]
      rfl
    rw [h]; rfl

private theorem reverse_conjunction_aux (ts acc : List Term) :
    __eo_list_rev_rec (conjunction ts) (conjunction acc) = conjunction (ts.reverse ++ acc) := by
  induction ts generalizing acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    cases acc <;> rfl
  | cons t ts ih =>
    rw [conjunction, __eo_list_rev_rec.eq_3 _ _ _ _ (conjunction_ne_stuck acc)]
    exact (ih (t :: acc)).trans (by simp)

private theorem reverse_conjunction (ts : List Term) :
    __eo_list_rev (.UOp .and) (conjunction ts) = conjunction ts.reverse := by
  rw [__eo_list_rev, __eo_is_list.eq_3 _ _ (by decide) (conjunction_ne_stuck _), nil_of_conjunction]
  change __eo_list_rev_rec (conjunction ts) (conjunction []) = _
  simpa using reverse_conjunction_aux ts []

private def transTail : Term → Term → Term → Term
  | .Stuck, _, _ | _, .Stuck, _ => .Stuck
  | left, right, .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail =>
    whenEqual right a (transTail left b tail)
  | left, right, .Boolean true => .Apply (eqLeft left) right
  | _, _, _ => .Stuck

private theorem transTail_eq (left right ps : Term) :
    transTail left right ps = __mk_trans left right ps := by
  fun_induction transTail left right ps <;> rw [__mk_trans.eq_def] <;> split <;>
    simp_all [whenEqual_requires, eqLeft]

private def trans (ps : Term) : Term :=
  match Proof.pf ps with
  | .pf (.Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail) => transTail a b tail
  | _ => .Stuck

private theorem trans_eq (ps : Term) : trans ps = __eo_prog_trans (.pf ps) := by
  have tailEq : transTail = __mk_trans := funext fun l => funext fun r => funext (transTail_eq l r)
  unfold trans __eo_prog_trans
  rw [tailEq] <;> rfl

private def congRhs : Term → Term → Term
  | .Stuck, _ | _, .Stuck => .Stuck
  | .Apply f x, .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail =>
    whenEqual x a (apply (congRhs f tail) b)
  | f, .Boolean true => f
  | _, _ => .Stuck

private theorem congRhs_eq (t ps : Term) : congRhs t ps = __mk_cong_rhs t ps := by
  fun_induction congRhs t ps <;> rw [__mk_cong_rhs.eq_def] <;> split <;>
    simp_all [whenEqual_ite, apply_eq, __eo_l_1___mk_cong_rhs]
  rename_i h
  exact (h _ _ _ _ _ rfl rfl rfl rfl rfl).elim

private def naryRhs : Term → Term → Term
  | .Stuck, _ | _, .Stuck => .Stuck
  | .Apply (.Apply f x) rest, .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail =>
    whenEqual x a (apply (.Apply f b) (naryRhs rest tail))
  | f, .Boolean true => f
  | _, _ => .Stuck

private theorem naryRhs_eq (t ps : Term) : naryRhs t ps = __mk_nary_cong_rhs t ps := by
  fun_induction naryRhs t ps <;> rw [__mk_nary_cong_rhs.eq_def] <;> split <;>
    simp_all [whenEqual_ite, apply_eq, __eo_l_1___mk_nary_cong_rhs]
  rename_i h
  exact (h _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).elim

private def cong (t : Term) (ps : List Term) : Term :=
  apply (eqLeft t) (congRhs t (conjunction ps.reverse))

private theorem cong_eq (t : Term) (ps : List Term) : cong t ps = __eo_prog_cong t (.pf (conjunction ps)) := by
  by_cases ht : t = .Stuck
  · subst t; rfl
  · rw [cong, apply_eq, congRhs_eq, ← reverse_conjunction, __eo_prog_cong.eq_2 _ _ ht]
    rfl

private def nary (t : Term) (ps : Term) : Term := apply (eqLeft t) (naryRhs t ps)

private theorem nary_eq (t ps : Term) : nary t ps = __eo_prog_nary_cong t (.pf ps) := by
  by_cases ht : t = .Stuck
  · subst t; rfl
  · rw [nary, apply_eq, naryRhs_eq, __eo_prog_nary_cong.eq_2 _ _ ht]
    rfl

private def pairwise (t ps : Term) : Term :=
  match t, Proof.pf ps with
  | .Apply f xs, .pf p => apply (eqLeft (.Apply f xs)) (apply f (naryRhs xs p))
  | _, _ => .Stuck

private theorem pairwise_eq (t ps : Term) : pairwise t ps = __eo_prog_pairwise_cong t (.pf ps) := by
  have rhsEq : naryRhs = __mk_nary_cong_rhs := funext fun a => funext (naryRhs_eq a)
  have applyEq : apply = __eo_mk_apply := rfl
  unfold pairwise __eo_prog_pairwise_cong eqLeft
  rw [rhsEq, applyEq] <;> rfl

private def substr (s n m : Term) : Term := .Apply (app2 .str_substr s n) m

private def substrCombine₂ : Term → Term → Term → Term → Term → Term → Term → Term → Term
  | .Stuck, _, _, _, _, _, _, _ | _, .Stuck, _, _, _, _, _, _ | _, _, .Stuck, _, _, _, _, _
  | _, _, _, .Stuck, _, _, _, _ | _, _, _, _, .Stuck, _, _, _ => .Stuck
  | s, n₁, m₁, n₂, m₂,
      app2 .eq (app2 .geq n₁' (.Numeral 0)) (.Boolean true),
      app2 .eq (app2 .geq n₂' (.Numeral 0)) (.Boolean true),
      app2 .eq (app2 .geq (app2 .neg (app2 .neg m₁' n₂'') m₂') (.Numeral 0)) (.Boolean true) =>
    if same n₁ n₁' && same n₂ n₂' && same m₁ m₁' && same n₂ n₂'' && same m₂ m₂' then
      app2 .eq (substr (substr s n₁ m₁) n₂ m₂) (substr s (app2 .plus n₁ (app2 .plus n₂ (.Numeral 0))) m₂)
    else .Stuck
  | _, _, _, _, _, _, _, _ => .Stuck

private theorem substrCombine₂_eq (s n₁ m₁ n₂ m₂ a b c : Term) :
    substrCombine₂ s n₁ m₁ n₂ m₂ a b c = __eo_prog_str_substr_combine2 s n₁ m₁ n₂ m₂ (.pf a) (.pf b) (.pf c) := by
  unfold substrCombine₂ __eo_prog_str_substr_combine2
  split <;> split <;> simp_all [requires_true, and_is_true, ← equal_is_true, Bool.and_eq_true, app2, substr]

/-! The array rules, which compare indices: Logos compares them as trees. -/

private theorem requires_same (a b t : Term) :
    __eo_requires (__eo_eq a b) (.Boolean true) t = if same a b then t else .Stuck := by
  rw [requires_true]; simp only [equal_is_true]

private theorem requires_same₂ (a b c d t : Term) :
    __eo_requires (__eo_and (__eo_eq a b) (__eo_eq c d)) (.Boolean true) t =
      if same a b && same c d then t else .Stuck := by
  rw [requires_true]; simp only [and_is_true, Bool.and_eq_true, equal_is_true]

private def selectT (a i : Term) : Term := .Apply (.Apply (.UOp .select) a) i
private def storeT (a i e : Term) : Term := .Apply (.Apply (.Apply (.UOp .store) a) i) e

private def readWrite₁ : Term → Term
  | .Apply (.Apply (.UOp .select) (.Apply (.Apply (.Apply (.UOp .store) a) i) e)) j =>
    if same i j then .Apply (eqLeft (selectT (storeT a i e) i)) e else .Stuck
  | _ => .Stuck

private theorem readWrite₁_eq (t : Term) : readWrite₁ t = __eo_prog_arrays_read_over_write_1 t := by
  unfold readWrite₁ __eo_prog_arrays_read_over_write_1
  split
  · dsimp only; rw [requires_same]; rfl
  · split <;> simp_all
    rename_i h; exact (h _ _ _ _ rfl rfl rfl rfl).elim

private def readWrite : Term → Term → Term
  | .Apply (.Apply (.UOp .select) (.Apply (.Apply (.Apply (.UOp .store) a) i) e)) j,
      .Apply (.UOp .not) (.Apply (.Apply (.UOp .eq) i') j') =>
    if same i i' && same j j' then .Apply (eqLeft (selectT (storeT a i e) j)) (selectT a j) else .Stuck
  | _, _ => .Stuck

private theorem readWrite_eq (t p : Term) : readWrite t p = __eo_prog_arrays_read_over_write t (.pf p) := by
  unfold readWrite __eo_prog_arrays_read_over_write
  split
  · dsimp only; rw [requires_same₂]; rfl
  · split <;> simp_all
    rename_i h; exact (h _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).elim

private def readWrite₂ : Term → Term → Term → Term → Term → Term
  | .Stuck, _, _, _, _ => .Stuck
  | _, .Stuck, _, _, _ => .Stuck
  | _, _, .Stuck, _, _ => .Stuck
  | _, _, _, .Stuck, _ => .Stuck
  | a, i, j, e, .Apply (.Apply (.UOp .eq) (.Apply (.Apply (.UOp .eq) i') j')) (.Boolean false) =>
    if same i i' && same j j' then .Apply (eqLeft (selectT (storeT a i e) j)) (selectT a j) else .Stuck
  | _, _, _, _, _ => .Stuck

private theorem readWrite₂_eq (a i j e p : Term) :
    readWrite₂ a i j e p = __eo_prog_array_read_over_write2 a i j e (.pf p) := by
  unfold readWrite₂ __eo_prog_array_read_over_write2
  split
  · rfl
  · split <;> simp_all
  · split <;> simp_all
  · split <;> simp_all
  · split <;> simp_all [requires_same₂, eqLeft, selectT, storeT]
  · split <;> simp_all

@[local csimp] private theorem transTail_csimp : @Eo.__mk_trans = @transTail := by
  funext a b ps; exact (transTail_eq a b ps).symm

@[local csimp] private theorem congRhs_csimp : @Eo.__mk_cong_rhs = @congRhs := by
  funext t ps; exact (congRhs_eq t ps).symm

@[local csimp] private theorem naryRhs_csimp : @Eo.__mk_nary_cong_rhs = @naryRhs := by
  funext t ps; exact (naryRhs_eq t ps).symm

/- Specialization gives each rule a separate compiled function taking its
arguments directly. Keep those functions out of the dispatcher so the C
compiler need not optimize hundreds of rule bodies in one function. -/
@[noinline, specialize] private def runRule (k : Unit → Term) : Term := k ()

/- Compile the complete CPC step match, including its rejection cases. Abstract
the two ways of reading the state so even the less common rules use the array
of facts. Inline each rule body unless it has a proven compiler replacement.
The generated helpers in `ReplayGen` handle the calls inside those bodies. -/
open Lean Meta Elab Term in
local elab "inline_cpc_step%" : term => do
  let .defnInfo step ← getConstInfo ``Eo.__eo_cmd_step_proven
    | throwError "expected a definition of the CPC step dispatcher"
  lambdaTelescope step.value fun xs body => do
    let #[s, r, args, ps] := xs | throwError "unexpected CPC step signature"
    let nth := mkApp (mkConst ``Eo.__eo_state_proven_nth) s
    let premiseType ← mkArrow (mkConst ``CIndexList) (mkConst ``Eo.Term)
    withLocalDeclD `look (← inferType nth) fun look =>
      withLocalDeclD `premises premiseType fun premises => do
        let body := body.replace fun e =>
          if e == nth then some look
          else if e.isAppOfArity ``Eo.__eo_mk_premise_list 3 then
            some (mkApp premises e.getAppArgs[1]!)
          else none
        let replacements := (Compiler.CSimp.ext.getState (← getEnv)).map
        let inlineRule (n : Name) : _root_.Bool :=
          match n with
          | .str `Eo name => name.startsWith "__eo_prog_" && !replacements.contains n
          | _ => false
        let body := body.replace fun e => do
          let .const n _ := e.getAppFn | none
          guard (inlineRule n)
          -- Introduce the Unit binder under the match alternative's binders.
          return mkApp (mkConst ``runRule) (.lam `_ (mkConst ``Unit) (e.liftLooseBVars 0 1) .default)
        let body ← deltaExpand body inlineRule
        mkLambdaFVars #[look, premises, r, args, ps] body

set_option maxHeartbeats 10000000 in
private def replay : (Int → Term) → (CIndexList → Term) → CRule → CArgList → CIndexList → Term :=
  inline_cpc_step%

set_option maxHeartbeats 10000000 in
private theorem replay_eq (s : CState) :
    replay (__eo_state_proven_nth s) (fun ps => __eo_mk_premise_list (.UOp .and) ps s) =
      __eo_cmd_step_proven s := rfl

/-- Use the specialized algorithms where available and the native dispatcher
for every other command. Both read premises through `look`. -/
def step (s : CState) (look : Int → Term) (hl : ∀ i, look i = __eo_state_proven_nth s i)
    (r : CRule) (args : CArgList) (ps : CIndexList) :
    { result : Term // result = __eo_cmd_step_proven s r args ps } :=
  match r, args, ps with
  | .trans, .nil, ps => ⟨trans (conjunction (facts look ps)), by rw [trans_eq, facts_eq hl]; rfl⟩
  | .cong, .cons t .nil, ps => ⟨cong t (facts look ps), by rw [cong_eq, facts_eq hl]; rfl⟩
  | .nary_cong, .cons t .nil, ps => ⟨nary t (conjunction (facts look ps)), by rw [nary_eq, facts_eq hl]; rfl⟩
  | .pairwise_cong, .cons t .nil, ps => ⟨pairwise t (conjunction (facts look ps)), by rw [pairwise_eq, facts_eq hl]; rfl⟩
  | .evaluate, .cons t .nil, .nil =>
    let ⟨v, hv⟩ := NativeEval.step t
    ⟨v, by rw [hv]; rfl⟩
  | .quant_unused_vars, .cons t .nil, .nil => NativeQuantifiers.unusedVars t
  | .quant_miniscope_or, .cons t .nil, .nil => NativeQuantifiers.miniscopeOr t
  | .str_substr_combine2, .cons t (.cons n₁ (.cons m₁ (.cons n₂ (.cons m₂ .nil)))),
      .cons i (.cons j (.cons k .nil)) =>
    ⟨substrCombine₂ t n₁ m₁ n₂ m₂ (look i) (look j) (look k), by
      rw [substrCombine₂_eq, hl, hl, hl]; rfl⟩
  | .arrays_read_over_write_1, .cons t .nil, .nil => ⟨readWrite₁ t, readWrite₁_eq t⟩
  | .arrays_read_over_write, .cons t .nil, .cons i .nil =>
    ⟨readWrite t (look i), by rw [readWrite_eq, hl]; rfl⟩
  | .array_read_over_write2, .cons a (.cons i (.cons j (.cons e .nil))), .cons k .nil =>
    ⟨readWrite₂ a i j e (look k), by rw [readWrite₂_eq, hl]; rfl⟩
  | r, args, ps =>
    ⟨replay look (fun is => conjunction (facts look is)) r args ps, by
      have h := funext (facts_eq hl)
      rw [h, funext hl, replay_eq]⟩

private def scopeStep (look : Int → Term) : CRule → CArgList → Term → CIndexList → Term
  | .scope, .nil, a, .cons i .nil =>
    match a, Proof.pf (look i) with
    | .Stuck, _ => .Stuck
    | f, .pf g => app2 .imp f g
    | _, _ => .Stuck
  | _, _, _, _ => .Stuck

private theorem scopeStep_eq {s : CState} {look : Int → Term}
    (hl : ∀ i, look i = __eo_state_proven_nth s i) (a : Term) (r : CRule) (args : CArgList)
    (ps : CIndexList) : scopeStep look r args a ps = __eo_cmd_step_pop_proven s r args a ps := by
  rw [show look = __eo_state_proven_nth s from funext hl]
  rfl

/-- Compute the fact that discharges a pushed assumption, reading premises
through `look`. -/
def stepPop (s : CState) (look : Int → Term) (hl : ∀ i, look i = __eo_state_proven_nth s i)
    (r : CRule) (args : CArgList) (a : Term) (ps : CIndexList) :
    { result : Term // result = __eo_cmd_step_pop_proven s r args a ps } :=
  ⟨scopeStep look r args a ps, scopeStep_eq hl a r args ps⟩

end Telos.NativeRules
