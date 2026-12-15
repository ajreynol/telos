import Lean
import Telos.Core.Node.TermEq
import Telos.Core.Native.Arithmetic
import Telos.Core.Native.Eval
import Telos.Core.Native.Quantifiers
import Telos.Core.Native.CoreRules
import Telos.Core.Native.AciNormFast
import Cpc.Logos

/-!
Native implementations of common CPC rules. The Logos programs in the
proofs specify the results, including rejection of malformed commands.
-/

open Eo SmtEval

namespace Telos.NativeRules

/- Unfold one CPC rule call while elaborating a replay branch. Helpers in the
body use their existing compiler replacements, checked by the runtime inventory. -/
open Lean Meta Elab Term in
local elab "inline_cpc_rule% " "(" program:term ")" : term => do
  let call ← elabTermEnsuringType program (mkConst ``Eo.Term)
  let .const (.str ns name) _ := call.getAppFn
    | throwErrorAt program "expected a CPC rule program call"
  unless ns == `Eo && name.startsWith "__eo_prog_" do
    throwErrorAt program "expected a CPC rule program call"
  let some body ← unfoldDefinition? call
    | throwErrorAt program "could not unfold the CPC rule program"
  return body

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

private def refl : Term → Term
  | .Stuck => .Stuck
  | t => app2 .eq t t

private theorem refl_eq (t : Term) : refl t = __eo_prog_refl t := rfl

private def symm : Term → Term
  | app2 .eq a b => app2 .eq b a
  | .Apply (.UOp .not) (app2 .eq a b) => .Apply (.UOp .not) (app2 .eq b a)
  | _ => .Stuck

private theorem symm_eq (t : Term) : symm t = __eo_prog_symm (.pf t) := by
  unfold symm __eo_prog_symm __mk_symm app2
  rfl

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

/-- Evaluate ported rules directly and delegate the remaining rules to the
reference checker. Premises are read through `look`, which agrees with the
state `s`. -/
def step (s : CState) (look : Int → Term) (hl : ∀ i, look i = __eo_state_proven_nth s i)
    (r : CRule) (args : CArgList) (ps : CIndexList) :
    { result : Term // result = __eo_cmd_step_proven s r args ps } :=
  let complementaryPair (op : UserOp) (result : Bool) (before literal between after : Term) : Term :=
    match before, literal, between, after with
    | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ | _, _, _, .Stuck => .Stuck
    | before, literal, between, after =>
      let tail := __eo_list_concat (.UOp op) between (app2 op literal after)
      let rest := __eo_mk_apply (.Apply (.UOp op) (.Apply (.UOp .not) literal)) tail
      let lhs := __eo_list_concat (.UOp op) before rest
      __eo_mk_apply (__eo_mk_apply (.UOp .eq) lhs) (.Boolean result)
  let reInBinary (reOp boolOp : UserOp) (identity : Bool) (t a b bs : Term) : Term :=
    match t, a, b, bs with
    | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ | _, _, _, .Stuck => .Stuck
    | t, a, b, bs =>
      let tail := app2 reOp b bs
      let member := .Apply (.UOp .str_in_re) t
      let lhs := .Apply member (app2 reOp a tail)
      let rest := __eo_list_singleton_elim (.UOp reOp) tail
      let restMember := __eo_mk_apply member rest
      let rhsTail := __eo_mk_apply (__eo_mk_apply (.UOp boolOp) restMember) (.Boolean identity)
      let rhs := __eo_mk_apply (.Apply (.UOp boolOp) (.Apply member a)) rhsTail
      __eo_mk_apply (eqLeft lhs) rhs
  match r, args, ps with
  | .refl, .cons t .nil, .nil => ⟨refl t, refl_eq t⟩
  | .symm, .nil, .cons i .nil => ⟨symm (look i), by rw [symm_eq, hl]; rfl⟩
  | .eq_refl, .cons a .nil, .nil =>
    ⟨(match a with
      | .Stuck => .Stuck
      | a => app2 .eq (app2 .eq a a) (.Boolean true)), by
      show _ = __eo_prog_eq_refl a
      unfold __eo_prog_eq_refl app2
      rfl⟩
  | .eq_symm, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b => app2 .eq (app2 .eq a b) (app2 .eq b a)), by
      show _ = __eo_prog_eq_symm a b
      unfold __eo_prog_eq_symm app2
      rfl⟩
  | .true_intro, .nil, .cons i .nil =>
    ⟨app2 .eq (look i) (.Boolean true), by rw [hl]; rfl⟩
  | .true_elim, .nil, .cons i .nil =>
    ⟨(match Proof.pf (look i) with | .pf (app2 .eq f (.Boolean true)) => f | _ => .Stuck), by
      show _ = __eo_prog_true_elim (.pf _)
      rw [hl]
      unfold __eo_prog_true_elim
      rfl⟩
  | .false_intro, .nil, .cons i .nil =>
    ⟨(match Proof.pf (look i) with
      | .pf (.Apply (.UOp .not) f) => app2 .eq f (.Boolean false)
      | _ => .Stuck), by
      show _ = __eo_prog_false_intro (.pf _)
      rw [hl]
      unfold __eo_prog_false_intro
      rfl⟩
  | .false_elim, .nil, .cons i .nil =>
    ⟨(match Proof.pf (look i) with
      | .pf (app2 .eq f (.Boolean false)) => .Apply (.UOp .not) f
      | _ => .Stuck), by
      show _ = __eo_prog_false_elim (.pf _)
      rw [hl]
      unfold __eo_prog_false_elim
      rfl⟩
  | .bool_double_not_elim, .cons t .nil, .nil =>
    ⟨(match t with
      | .Stuck => .Stuck
      | t => app2 .eq (.Apply (.UOp .not) (.Apply (.UOp .not) t)) t), by
      show _ = __eo_prog_bool_double_not_elim t
      unfold __eo_prog_bool_double_not_elim app2
      rfl⟩
  | .bool_eq_true, .cons t .nil, .nil =>
    ⟨(match t with
      | .Stuck => .Stuck
      | t => app2 .eq (app2 .eq t (.Boolean true)) t), by
      show _ = __eo_prog_bool_eq_true t
      unfold __eo_prog_bool_eq_true app2
      rfl⟩
  | .bool_eq_false, .cons t .nil, .nil =>
    ⟨(match t with
      | .Stuck => .Stuck
      | t => app2 .eq (app2 .eq t (.Boolean false)) (.Apply (.UOp .not) t)), by
      show _ = __eo_prog_bool_eq_false t
      unfold __eo_prog_bool_eq_false app2
      rfl⟩
  | .bool_impl_true2, .cons t .nil, .nil =>
    ⟨(match t with
      | .Stuck => .Stuck
      | t => app2 .eq (app2 .imp (.Boolean true) t) t), by
      show _ = __eo_prog_bool_impl_true2 t
      unfold __eo_prog_bool_impl_true2 app2
      rfl⟩
  | .bool_dual_impl_eq, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b =>
        let lhs := app2 .and (app2 .imp a b) (app2 .and (app2 .imp b a) (.Boolean true))
        app2 .eq lhs (app2 .eq a b)), by
      show _ = __eo_prog_bool_dual_impl_eq a b
      unfold __eo_prog_bool_dual_impl_eq app2
      rfl⟩
  | .bool_and_conf2, .cons before (.cons literal (.cons between (.cons after .nil))), .nil =>
    ⟨complementaryPair .and false before literal between after, by
      show _ = __eo_prog_bool_and_conf2 before literal between after
      unfold __eo_prog_bool_and_conf2 complementaryPair app2
      rfl⟩
  | .bool_or_taut2, .cons before (.cons literal (.cons between (.cons after .nil))), .nil =>
    ⟨complementaryPair .or true before literal between after, by
      show _ = __eo_prog_bool_or_taut2 before literal between after
      unfold __eo_prog_bool_or_taut2 complementaryPair app2
      rfl⟩
  | .bool_or_and_distrib, .cons a (.cons b (.cons bs (.cons c (.cons cs .nil)))), .nil =>
    ⟨(match a, b, bs, c, cs with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _
      | _, _, _, .Stuck, _ | _, _, _, _, .Stuck => .Stuck
      | a, b, bs, c, cs =>
        let disjunction := app2 .or c cs
        let andTail := app2 .and b bs
        let lhs := app2 .or (app2 .and a andTail) disjunction
        let rest := __eo_list_singleton_elim (.UOp .and) andTail
        let distributed := __eo_mk_apply (__eo_mk_apply (.UOp .or) rest) disjunction
        let rhsTail := __eo_mk_apply (__eo_mk_apply (.UOp .and) distributed) (.Boolean true)
        let rhs := __eo_mk_apply (.Apply (.UOp .and) (app2 .or a disjunction)) rhsTail
        __eo_mk_apply (eqLeft lhs) rhs), by
      show _ = __eo_prog_bool_or_and_distrib a b bs c cs
      unfold __eo_prog_bool_or_and_distrib app2 eqLeft
      rfl⟩
  | .trans, .nil, ps => ⟨trans (conjunction (facts look ps)), by rw [trans_eq, facts_eq hl]; rfl⟩
  | .cong, .cons t .nil, ps => ⟨cong t (facts look ps), by rw [cong_eq, facts_eq hl]; rfl⟩
  | .nary_cong, .cons t .nil, ps => ⟨nary t (conjunction (facts look ps)), by rw [nary_eq, facts_eq hl]; rfl⟩
  | .pairwise_cong, .cons t .nil, ps => ⟨pairwise t (conjunction (facts look ps)), by rw [pairwise_eq, facts_eq hl]; rfl⟩
  | .resolution, .cons pol (.cons pivot .nil), .cons i (.cons j .nil) =>
    ⟨NativeStrings.__eo_prog_resolution pol pivot (.pf (look i)) (.pf (look j)), by
      rw [NativeStrings.resolution_eq, hl, hl]; rfl⟩
  | .factoring, .nil, .cons i .nil =>
    ⟨NativeStrings.__eo_prog_factoring (.pf (look i)), by
      rw [NativeStrings.factoring_eq, hl]; rfl⟩
  | .evaluate, .cons t .nil, .nil =>
    let ⟨v, hv⟩ := NativeEval.step t
    ⟨v, by rw [hv]; rfl⟩
  | .arith_poly_norm, .cons t .nil, .nil =>
    ⟨NativeArithmetic.__eo_prog_arith_poly_norm t, NativeArithmetic.polyNorm_eq t⟩
  | .arith_poly_norm_rel, .cons t .nil, .cons i .nil =>
    ⟨NativeArithmetic.__eo_prog_arith_poly_norm_rel t (.pf (look i)), by
      rw [NativeArithmetic.polyNormRel_eq, hl]; rfl⟩
  | .arith_string_pred_safe_approx, .cons t .nil, .nil =>
    ⟨NativeArithmetic.__eo_prog_arith_string_pred_safe_approx t, NativeArithmetic.safeApprox_eq t⟩
  | .arith_string_pred_entail, .cons t .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_string_pred_entail t), rfl⟩
  | .arith_elim_lt, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b => app2 .eq (app2 .lt a b) (.Apply (.UOp .not) (app2 .geq a b))), by
      show _ = __eo_prog_arith_elim_lt a b
      unfold __eo_prog_arith_elim_lt app2
      rfl⟩
  | .arith_elim_gt, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b => app2 .eq (app2 .gt a b) (.Apply (.UOp .not) (app2 .geq b a))), by
      show _ = __eo_prog_arith_elim_gt a b
      unfold __eo_prog_arith_elim_gt app2
      rfl⟩
  | .arith_elim_leq, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b => app2 .eq (app2 .leq a b) (app2 .geq b a)), by
      show _ = __eo_prog_arith_elim_leq a b
      unfold __eo_prog_arith_elim_leq app2
      rfl⟩
  | .arith_elim_int_lt, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b =>
        let succA := app2 .plus a (app2 .plus (.Numeral 1) (.Numeral 0))
        app2 .eq (app2 .lt a b) (app2 .geq b succA)), by
      show _ = __eo_prog_arith_elim_int_lt a b
      unfold __eo_prog_arith_elim_int_lt app2
      rfl⟩
  | .arith_elim_int_gt, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b =>
        let succB := app2 .plus b (app2 .plus (.Numeral 1) (.Numeral 0))
        app2 .eq (app2 .gt a b) (app2 .geq a succB)), by
      show _ = __eo_prog_arith_elim_int_gt a b
      unfold __eo_prog_arith_elim_int_gt app2
      rfl⟩
  | .arith_eq_elim_int, .cons a (.cons b .nil), .nil
  | .arith_eq_elim_real, .cons a (.cons b .nil), .nil =>
    ⟨(match a, b with
      | .Stuck, _ | _, .Stuck => .Stuck
      | a, b =>
        app2 .eq (app2 .eq a b) (app2 .and (app2 .geq a b) (app2 .and (app2 .leq a b) (.Boolean true)))), by
      show _ = __eo_prog_arith_eq_elim_int a b
      unfold __eo_prog_arith_eq_elim_int app2
      rfl⟩
  | .arith_abs_int_gt, .cons a (.cons b .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_abs_int_gt a b), rfl⟩
  | .arith_leq_norm, .cons a (.cons b .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_leq_norm a b), rfl⟩
  | .arith_min_lt1, .cons a (.cons b .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_min_lt1 a b), rfl⟩
  | .arith_min_lt2, .cons a (.cons b .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_min_lt2 a b), rfl⟩
  | .arith_int_geq_tighten, .cons a (.cons b (.cons c .nil)), .cons i (.cons j .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_arith_int_geq_tighten a b c (.pf (look i)) (.pf (look j))), by
      rw [hl, hl]; rfl⟩
  | .quant_unused_vars, .cons t .nil, .nil => NativeQuantifiers.unusedVars t
  | .quant_miniscope_or, .cons t .nil, .nil => NativeQuantifiers.miniscopeOr t
  | .alpha_equiv, .cons t (.cons xs (.cons ys .nil)), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_alpha_equiv t xs ys), rfl⟩
  | .str_ctn_multiset_subset, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_ctn_multiset_subset t, NativeStrings.ctnMultisetSubset_eq t⟩
  | .str_overlap_endpoints_ctn, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_overlap_endpoints_ctn t, NativeStrings.overlapEndpointsCtn_eq t⟩
  | .str_overlap_endpoints_replace, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_overlap_endpoints_replace t, NativeStrings.overlapEndpointsReplace_eq t⟩
  | .str_overlap_split_ctn, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_overlap_split_ctn t, NativeStrings.overlapSplitCtn_eq t⟩
  | .absorb, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_absorb t, NativeStrings.__eo_prog_absorb_same t⟩
  | .aci_norm, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_aci_norm t, NativeStrings.aciNorm_eq t⟩
  | .str_in_re_consume, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_in_re_consume t, NativeStrings.strInReConsume_eq t⟩
  | .str_in_re_concat_star_char, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_in_re_concat_star_char t, NativeStrings.strInReConcatStarChar_eq t⟩
  | .re_concat_star_repeat, .cons a (.cons b (.cons c .nil)), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_concat_star_repeat a b c), rfl⟩
  | .re_in_sigma_star, .cons t .nil, .nil =>
    ⟨(match t with
      | .Stuck => .Stuck
      | t =>
        let sigmaStar := .Apply (.UOp .re_mult) (.UOp .re_allchar)
        app2 .eq (app2 .str_in_re t sigmaStar) (.Boolean true)), by
      show _ = __eo_prog_re_in_sigma_star t
      unfold __eo_prog_re_in_sigma_star app2
      rfl⟩
  | .re_in_cstring, .cons t (.cons value .nil), .nil =>
    ⟨(match t, value with
      | .Stuck, _ | _, .Stuck => .Stuck
      | t, value => app2 .eq (app2 .str_in_re t (.Apply (.UOp .str_to_re) value)) (app2 .eq t value)), by
      show _ = __eo_prog_re_in_cstring t value
      unfold __eo_prog_re_in_cstring app2
      rfl⟩
  | .re_inter_const_elim, .cons regex (.cons tail (.cons value .nil)), .cons i .nil =>
    ⟨(match regex, tail, value, Proof.pf (look i) with
      | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ => .Stuck
      | regex, tail, value, .pf (app2 .eq (app2 .str_in_re value' regex') (.Boolean true)) =>
        let head := .Apply (.UOp .re_inter) (.Apply (.UOp .str_to_re) value)
        let lhs := .Apply head (app2 .re_inter regex tail)
        let rhs := __eo_list_singleton_elim (.UOp .re_inter) (.Apply head tail)
        __eo_requires (__eo_and (__eo_eq value value') (__eo_eq regex regex')) (.Boolean true)
          (__eo_mk_apply (eqLeft lhs) rhs)
      | _, _, _, _ => .Stuck), by
      show _ = __eo_prog_re_inter_const_elim regex tail value (.pf _)
      rw [hl]
      unfold __eo_prog_re_inter_const_elim app2 eqLeft
      rfl⟩
  | .re_in_comp, .cons t (.cons regex .nil), .nil =>
    ⟨(match t, regex with
      | .Stuck, _ | _, .Stuck => .Stuck
      | t, regex =>
        let member := .Apply (.UOp .str_in_re) t
        app2 .eq (.Apply member (.Apply (.UOp .re_comp) regex)) (.Apply (.UOp .not) (.Apply member regex))), by
      show _ = __eo_prog_re_in_comp t regex
      unfold __eo_prog_re_in_comp app2
      rfl⟩
  | .str_in_re_union_elim, .cons t (.cons a (.cons b (.cons bs .nil))), .nil =>
    ⟨reInBinary .re_union .or false t a b bs, by
      show _ = __eo_prog_str_in_re_union_elim t a b bs
      unfold __eo_prog_str_in_re_union_elim reInBinary app2 eqLeft
      rfl⟩
  | .str_in_re_inter_elim, .cons t (.cons a (.cons b (.cons bs .nil))), .nil =>
    ⟨reInBinary .re_inter .and true t a b bs, by
      show _ = __eo_prog_str_in_re_inter_elim t a b bs
      unfold __eo_prog_str_in_re_inter_elim reInBinary app2 eqLeft
      rfl⟩
  | .seq_eval_op, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_seq_eval_op t, NativeStrings.seqEvalOp_eq t⟩
  -- rules whose side conditions compare large shared terms (`CoreRules.lean`)
  | .eq_resolve, .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_eq_resolve (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_eq_resolve_same, hl, hl]; rfl⟩
  | .and_intro, .nil, premises =>
    ⟨NativeStrings.__eo_prog_and_intro (.pf (conjunction (facts look premises))), by
      rw [NativeStrings.__eo_prog_and_intro_same, facts_eq hl]; rfl⟩
  | .arith_sum_ub, .nil, premises =>
    ⟨NativeStrings.__eo_prog_arith_sum_ub (.pf (conjunction (facts look premises))), by
      rw [NativeStrings.__eo_prog_arith_sum_ub_same, facts_eq hl]; rfl⟩
  | .instantiate, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_instantiate a1 (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_instantiate_same, hl]; rfl⟩
  | .skolemize, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_skolemize (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_skolemize_same, hl]; rfl⟩
  | .skolem_intro, .cons k .nil, .nil =>
    ⟨(match k with
      | .Apply (.UOp ._at_purify) t => app2 .eq (.Apply (.UOp ._at_purify) t) t
      | _ => .Stuck), by
      show _ = __eo_prog_skolem_intro k
      unfold __eo_prog_skolem_intro app2
      rfl⟩
  | .dt_cons_eq, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_dt_cons_eq a1, by
      rw [NativeStrings.__eo_prog_dt_cons_eq_same]; rfl⟩
  | .dt_collapse_selector, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_dt_collapse_selector a1, by
      rw [NativeStrings.__eo_prog_dt_collapse_selector_same]; rfl⟩
  | .dt_inst, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_dt_inst a1, by
      rw [NativeStrings.__eo_prog_dt_inst_same]; rfl⟩
  | .bv_sub_eliminate, .cons a1 (.cons a2 .nil), .nil =>
    ⟨NativeStrings.__eo_prog_bv_sub_eliminate a1 a2, by
      rw [NativeStrings.__eo_prog_bv_sub_eliminate_same]; rfl⟩
  | .bv_poly_norm_eq, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_bv_poly_norm_eq a1 (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_bv_poly_norm_eq_same, hl]; rfl⟩
  -- bit-vector rules computed by programs (`BvPrograms.lean`)
  | .bv_bitwise_slicing, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_bitwise_slicing a1, by
      rw [NativeStrings.__eo_prog_bv_bitwise_slicing_same]; rfl⟩
  | .bv_repeat_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_repeat_elim a1, by
      rw [NativeStrings.__eo_prog_bv_repeat_elim_same]; rfl⟩
  | .bv_comp_eliminate, .cons a (.cons b .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_comp_eliminate a b), rfl⟩
  | .bv_lshr_by_const_0, .cons a (.cons b .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_lshr_by_const_0 a b), rfl⟩
  | .bv_smulo_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_smulo_elim a1, by
      rw [NativeStrings.__eo_prog_bv_smulo_elim_same]; rfl⟩
  | .bv_umulo_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_umulo_elim a1, by
      rw [NativeStrings.__eo_prog_bv_umulo_elim_same]; rfl⟩
  -- the core rules of the strings solver (`StringsCore.lean`)
  | .string_length_pos, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_string_length_pos a1, by
      rw [NativeStrings.__eo_prog_string_length_pos_same]; rfl⟩
  | .string_length_non_empty, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_string_length_non_empty (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_string_length_non_empty_same, hl]; rfl⟩
  | .concat_eq, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_concat_eq a1 (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_concat_eq_same, hl]; rfl⟩
  | .concat_unify, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_unify a1 (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_concat_unify_same, hl, hl]; rfl⟩
  | .concat_csplit, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_csplit a1 (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_concat_csplit_same, hl, hl]; rfl⟩
  | .concat_split, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_split a1 (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_concat_split_same, hl, hl]; rfl⟩
  | .concat_lprop, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_lprop a1 (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_concat_lprop_same, hl, hl]; rfl⟩
  | .concat_cprop, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_cprop a1 (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_concat_cprop_same, hl, hl]; rfl⟩
  | .string_decompose, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_string_decompose a1 (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_string_decompose_same, hl, hl]; rfl⟩
  | .string_code_inj, .cons a1 (.cons a2 .nil), .nil =>
    ⟨NativeStrings.__eo_prog_string_code_inj a1 a2, by
      rw [NativeStrings.__eo_prog_string_code_inj_same]; rfl⟩
  | .string_seq_unit_inj, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_string_seq_unit_inj (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_string_seq_unit_inj_same, hl]; rfl⟩
  | .re_inter, .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_re_inter (.pf (look n1)) (.pf (look n2)), by
      rw [NativeStrings.__eo_prog_re_inter_same, hl, hl]; rfl⟩
  | .re_unfold_pos, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_re_unfold_pos (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_re_unfold_pos_same, hl]; rfl⟩
  | .re_unfold_neg_concat_fixed, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_re_unfold_neg_concat_fixed a1 (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_re_unfold_neg_concat_fixed_same, hl]; rfl⟩
  | .re_unfold_neg, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_re_unfold_neg (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_re_unfold_neg_same, hl]; rfl⟩
  | .string_ext, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_string_ext (.pf (look n1)), by
      rw [NativeStrings.__eo_prog_string_ext_same, hl]; rfl⟩
  | .string_eager_reduction, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_string_eager_reduction a1, by
      rw [NativeStrings.__eo_prog_string_eager_reduction_same]; rfl⟩
  | .string_reduction, .cons t .nil, .nil =>
    ⟨(match t with
      | .Stuck => .Stuck
      | t =>
        let link := app2 .eq t (.Apply (.UOp ._at_purify) t)
        let predicate := NativeStrings.__str_reduction_pred t
        NativeStrings.__eo_requires (NativeStrings.__is_closed_rec t .__eo_List_nil) (.Boolean true)
          (__eo_mk_apply (__eo_mk_apply (.UOp .and) predicate) (app2 .and link (.Boolean true)))), by
      show _ = __eo_prog_string_reduction t
      have closedEq : NativeStrings.__is_closed_rec = __is_closed_rec :=
        funext fun t => funext (NativeStrings.__is_closed_rec_same t)
      unfold __eo_prog_string_reduction app2
      rw [closedEq, NativeStrings.strReductionPred_eq] <;> rfl⟩
  | .str_in_re_eval, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_in_re_eval a1, by
      rw [NativeStrings.__eo_prog_str_in_re_eval_same]; rfl⟩
  | .re_loop_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_loop_elim a1, by
      rw [NativeStrings.__eo_prog_re_loop_elim_same]; rfl⟩
  | .re_eq_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_eq_elim a1, by
      rw [NativeStrings.__eo_prog_re_eq_elim_same]; rfl⟩
  | .re_inter_inclusion, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_inter_inclusion a1, by
      rw [NativeStrings.__eo_prog_re_inter_inclusion_same]; rfl⟩
  | .re_union_inclusion, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_union_inclusion a1, by
      rw [NativeStrings.__eo_prog_re_union_inclusion_same]; rfl⟩
  | .str_indexof_contains_concat_pre, .cons a (.cons b (.cons c (.cons d .nil))), .nil =>
    ⟨NativeStrings.__eo_prog_str_indexof_contains_concat_pre a b c d,
      NativeStrings.indexofContainsConcatPre_eq a b c d⟩
  | .str_indexof_strip_char_pre, .cons a (.cons b (.cons c (.cons d .nil))), .cons i (.cons j (.cons k .nil)) =>
    ⟨inline_cpc_rule% (__eo_prog_str_indexof_strip_char_pre a b c d (.pf (look i)) (.pf (look j)) (.pf (look k))), by
      rw [hl, hl, hl]; rfl⟩
  | .str_contains_concat_find, .cons a (.cons b (.cons c (.cons d .nil))), .cons i .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_contains_concat_find a b c d (.pf (look i))), by
      rw [hl]; rfl⟩
  | .str_replace_find_first_concat,
      .cons t (.cons ts (.cons needle (.cons replacement (.cons pre (.cons post .nil))))),
      .cons i (.cons j (.cons k .nil)) =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_find_first_concat t ts needle replacement pre post
      (.pf (look i)) (.pf (look j)) (.pf (look k))), by
      rw [hl, hl, hl]
      rfl⟩
  | .str_replace_empty, .cons t (.cons replacement (.cons needle .nil)), .cons i .nil =>
    ⟨(match t, replacement, needle, Proof.pf (look i) with
      | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ => .Stuck
      | t, replacement, needle, .pf (app2 .eq (.Apply (.UOp .str_len) needle') (.Numeral 0)) =>
        let concat := .UOp .str_concat
        let lhs := .Apply (app2 .str_replace t needle) replacement
        let tail := __eo_mk_apply (.Apply concat t) (__eo_nil concat (__eo_typeof replacement))
        let rhs := __eo_mk_apply (.Apply concat replacement) tail
        __eo_requires (__eo_eq needle needle') (.Boolean true) (__eo_mk_apply (eqLeft lhs) rhs)
      | _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_replace_empty t replacement needle (.pf _)
      rw [hl]
      unfold __eo_prog_str_replace_empty app2 eqLeft
      rfl⟩
  | .str_replace_find_pre, .cons needle (.cons replacement (.cons pre (.cons suffix .nil))), .nil =>
    ⟨(match needle, replacement, pre, suffix with
      | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ | _, _, _, .Stuck => .Stuck
      | needle, replacement, pre, suffix =>
        let concat := .UOp .str_concat
        let needleCons := .Apply concat needle
        let whole := __eo_list_concat concat pre (.Apply needleCons suffix)
        let replace sought := __eo_mk_apply
          (__eo_mk_apply (__eo_mk_apply (.UOp .str_replace) sought) needle) replacement
        let nil := __eo_nil concat (__eo_typeof pre)
        let throughNeedle := __eo_list_singleton_elim concat
          (__eo_list_concat concat pre (__eo_mk_apply needleCons nil))
        let rhs := __eo_list_singleton_elim concat
          (__eo_mk_apply (__eo_mk_apply concat (replace throughNeedle)) suffix)
        __eo_mk_apply (__eo_mk_apply (.UOp .eq) (replace whole)) rhs), by
      show _ = __eo_prog_str_replace_find_pre needle replacement pre suffix
      unfold __eo_prog_str_replace_find_pre
      rfl⟩
  | .str_replace_dual_ctn_false, .cons s (.cons t (.cons needle (.cons replacement .nil))),
      .cons i (.cons j .nil) =>
    ⟨(match s, t, needle, replacement, Proof.pf (look i), Proof.pf (look j) with
      | .Stuck, _, _, _, _, _ | _, .Stuck, _, _, _, _
      | _, _, .Stuck, _, _, _ | _, _, _, .Stuck, _, _ => .Stuck
      | s, t, needle, replacement,
          .pf (app2 .eq (app2 .str_contains s₁ t') (.Boolean false)),
          .pf (app2 .eq (app2 .str_contains s₂ replacement') (.Boolean false)) =>
        let guard := __eo_and (__eo_and (__eo_and (__eo_eq s s₁) (__eo_eq t t')) (__eo_eq s s₂))
          (__eo_eq replacement replacement')
        let replaced := .Apply (app2 .str_replace t needle) replacement
        __eo_requires guard (.Boolean true) (app2 .eq (app2 .str_contains s replaced) (.Boolean false))
      | _, _, _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_replace_dual_ctn_false s t needle replacement (.pf _) (.pf _)
      rw [hl, hl]
      unfold __eo_prog_str_replace_dual_ctn_false app2
      rfl⟩
  | .str_replace_all_no_contains, .cons a (.cons b (.cons c .nil)), .cons i .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_all_no_contains a b c (.pf (look i))), by
      rw [hl]; rfl⟩
  | .str_substr_len_include, .cons a (.cons b (.cons c (.cons d .nil))), .cons i .nil =>
    ⟨NativeStrings.__eo_prog_str_substr_len_include a b c d (.pf (look i)), by
      rw [NativeStrings.substrLenInclude_eq, hl]; rfl⟩
  | .seq_len_unit, .cons t .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_seq_len_unit t), rfl⟩
  | .seq_rev_concat, .cons a (.cons b (.cons c .nil)), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_seq_rev_concat a b c), rfl⟩
  | .str_substr_eq_empty, .cons a (.cons b (.cons c (.cons d .nil))), .cons i (.cons j (.cons k .nil)) =>
    ⟨inline_cpc_rule% (__eo_prog_str_substr_eq_empty a b c d (.pf (look i)) (.pf (look j)) (.pf (look k))), by
      rw [hl, hl, hl]; rfl⟩
  | .str_substr_len_include_pre, .cons a (.cons b (.cons tail (.cons count .nil))), .cons i .nil =>
    ⟨(match a, b, tail, count, Proof.pf (look i) with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _ | _, _, _, .Stuck, _ => .Stuck
      | a, b, tail, count, .pf (app2 .eq (app2 .geq count' (.Apply (.UOp .str_len) a')) (.Boolean true)) =>
        let concat := .UOp .str_concat
        let head := .Apply concat a
        let rest := app2 .str_concat b tail
        let lhs := substr (.Apply head rest) (.Numeral 0) count
        let extra := app2 .neg count (.Apply (.UOp .str_len) a)
        let rest' := __eo_list_singleton_elim concat rest
        let part := __eo_mk_apply (__eo_mk_apply (__eo_mk_apply (.UOp .str_substr) rest') (.Numeral 0)) extra
        let rhs := __eo_mk_apply head
          (__eo_mk_apply (__eo_mk_apply concat part) (__eo_nil concat (__eo_typeof a)))
        __eo_requires (__eo_and (__eo_eq count count') (__eo_eq a a')) (.Boolean true)
          (__eo_mk_apply (eqLeft lhs) rhs)
      | _, _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_substr_len_include_pre a b tail count (.pf _)
      rw [hl]
      unfold __eo_prog_str_substr_len_include_pre substr app2 eqLeft
      rfl⟩
  | .str_substr_empty_range, .cons t (.cons start (.cons count (.cons ty .nil))), .cons i .nil =>
    ⟨(match t, start, count, ty, Proof.pf (look i) with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _ => .Stuck
      | t, start, count, .Apply (.UOp .Seq) elemTy,
          .pf (app2 .eq (app2 .geq (.Numeral 0) count') (.Boolean true)) =>
        let empty := __seq_empty (.Apply (.UOp .Seq) elemTy)
        let result := __eo_mk_apply (eqLeft (substr t start count)) empty
        __eo_requires (__eo_eq count count') (.Boolean true) result
      | _, _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_substr_empty_range t start count ty (.pf _)
      rw [hl]
      unfold __eo_prog_str_substr_empty_range substr eqLeft app2
      rfl⟩
  | .str_substr_empty_start, .cons t (.cons start (.cons count (.cons ty .nil))), .cons i .nil =>
    ⟨(match t, start, count, ty, Proof.pf (look i) with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _ => .Stuck
      | t, start, count, .Apply (.UOp .Seq) elemTy,
          .pf (app2 .eq (app2 .geq start' (.Apply (.UOp .str_len) t')) (.Boolean true)) =>
        let empty := __seq_empty (.Apply (.UOp .Seq) elemTy)
        let result := __eo_mk_apply (eqLeft (substr t start count)) empty
        __eo_requires (__eo_and (__eo_eq start start') (__eo_eq t t')) (.Boolean true) result
      | _, _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_substr_empty_start t start count ty (.pf _)
      rw [hl]
      unfold __eo_prog_str_substr_empty_start substr eqLeft app2
      rfl⟩
  | .str_eq_ctn_full_false1, .cons a (.cons b .nil), .cons i .nil =>
    ⟨(match a, b, Proof.pf (look i) with
      | .Stuck, _, _ | _, .Stuck, _ => .Stuck
      | a, b, .pf (app2 .eq (app2 .str_contains b' a') (.Boolean false)) =>
        __eo_requires (__eo_and (__eo_eq b b') (__eo_eq a a')) (.Boolean true)
          (app2 .eq (app2 .eq a b) (.Boolean false))
      | _, _, _ => .Stuck), by
      show _ = __eo_prog_str_eq_ctn_full_false1 a b (.pf _)
      rw [hl]
      unfold __eo_prog_str_eq_ctn_full_false1 app2
      rfl⟩
  | .str_eq_ctn_full_false2, .cons a (.cons b .nil), .cons i .nil =>
    ⟨(match a, b, Proof.pf (look i) with
      | .Stuck, _, _ | _, .Stuck, _ => .Stuck
      | a, b, .pf (app2 .eq (app2 .str_contains a' b') (.Boolean false)) =>
        __eo_requires (__eo_and (__eo_eq a a') (__eo_eq b b')) (.Boolean true)
          (app2 .eq (app2 .eq a b) (.Boolean false))
      | _, _, _ => .Stuck), by
      show _ = __eo_prog_str_eq_ctn_full_false2 a b (.pf _)
      rw [hl]
      unfold __eo_prog_str_eq_ctn_full_false2 app2
      rfl⟩
  | .str_eq_len_false, .cons a (.cons b .nil), .cons i .nil =>
    ⟨(match a, b, Proof.pf (look i) with
      | .Stuck, _, _ | _, .Stuck, _ => .Stuck
      | a, b, .pf (app2 .eq (app2 .eq (.Apply (.UOp .str_len) a') (.Apply (.UOp .str_len) b')) (.Boolean false)) =>
        __eo_requires (__eo_and (__eo_eq a a') (__eo_eq b b')) (.Boolean true)
          (app2 .eq (app2 .eq a b) (.Boolean false))
      | _, _, _ => .Stuck), by
      show _ = __eo_prog_str_eq_len_false a b (.pf _)
      rw [hl]
      unfold __eo_prog_str_eq_len_false app2
      rfl⟩
  | .str_contains_leq_len_eq, .cons a (.cons b .nil), .cons i .nil =>
    ⟨(match a, b, Proof.pf (look i) with
      | .Stuck, _, _ | _, .Stuck, _ => .Stuck
      | a, b, .pf (app2 .eq (app2 .geq (.Apply (.UOp .str_len) b') (.Apply (.UOp .str_len) a')) (.Boolean true)) =>
        __eo_requires (__eo_and (__eo_eq b b') (__eo_eq a a')) (.Boolean true)
          (app2 .eq (app2 .str_contains a b) (app2 .eq a b))
      | _, _, _ => .Stuck), by
      show _ = __eo_prog_str_contains_leq_len_eq a b (.pf _)
      rw [hl]
      unfold __eo_prog_str_contains_leq_len_eq app2
      rfl⟩
  | .str_substr_combine2, .cons t (.cons n₁ (.cons m₁ (.cons n₂ (.cons m₂ .nil)))),
      .cons i (.cons j (.cons k .nil)) =>
    ⟨substrCombine₂ t n₁ m₁ n₂ m₂ (look i) (look j) (look k), by
      rw [substrCombine₂_eq, hl, hl, hl]; rfl⟩
  | .str_len_concat_rec, .cons a (.cons b (.cons cs .nil)), .nil =>
    ⟨(match a, b, cs with
      | .Stuck, _, _ | _, .Stuck, _ | _, _, .Stuck => .Stuck
      | a, b, cs =>
        let rest := app2 .str_concat b cs
        let lenA := .Apply (.UOp .str_len) a
        let lenCat := .Apply (.UOp .str_len) (app2 .str_concat a rest)
        let lenRest := __eo_mk_apply (.UOp .str_len) (__eo_list_singleton_elim (.UOp .str_concat) rest)
        __eo_mk_apply (eqLeft lenCat) (__eo_mk_apply (.Apply (.UOp .plus) lenA)
          (__eo_mk_apply (__eo_mk_apply (.UOp .plus) lenRest) (.Numeral 0)))), by
      show _ = __eo_prog_str_len_concat_rec a b cs
      unfold __eo_prog_str_len_concat_rec app2 eqLeft
      rfl⟩
  | .str_concat_unify, .cons head (.cons a (.cons aTail (.cons b (.cons bTail .nil)))), .nil =>
    ⟨(match head, a, aTail, b, bTail with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _
      | _, _, _, .Stuck, _ | _, _, _, _, .Stuck => .Stuck
      | head, a, aTail, b, bTail =>
        let left := app2 .str_concat a aTail
        let right := app2 .str_concat b bTail
        let lhs := app2 .eq (app2 .str_concat head left) (app2 .str_concat head right)
        let left' := __eo_list_singleton_elim (.UOp .str_concat) left
        let right' := __eo_list_singleton_elim (.UOp .str_concat) right
        let rhs := __eo_mk_apply (__eo_mk_apply (.UOp .eq) left') right'
        __eo_mk_apply (eqLeft lhs) rhs), by
      show _ = __eo_prog_str_concat_unify head a aTail b bTail
      unfold __eo_prog_str_concat_unify app2 eqLeft
      rfl⟩
  | .str_concat_unify_rev, .cons last (.cons a (.cons aTail (.cons b (.cons bTail .nil)))), .nil =>
    ⟨(match last, a, aTail, b, bTail with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _
      | _, _, _, .Stuck, _ | _, _, _, _, .Stuck => .Stuck
      | last, a, aTail, b, bTail =>
        let op := .UOp .str_concat
        let leftEnd := __eo_mk_apply (.Apply op last) (__eo_nil op (__eo_typeof a))
        let rightEnd := __eo_mk_apply (.Apply op last) (__eo_nil op (__eo_typeof b))
        let left := __eo_mk_apply (.Apply op a) (__eo_list_concat op aTail leftEnd)
        let right := __eo_mk_apply (.Apply op b) (__eo_list_concat op bTail rightEnd)
        let lhs := __eo_mk_apply (__eo_mk_apply (.UOp .eq) left) right
        let left' := __eo_list_singleton_elim op (app2 .str_concat a aTail)
        let right' := __eo_list_singleton_elim op (app2 .str_concat b bTail)
        let rhs := __eo_mk_apply (__eo_mk_apply (.UOp .eq) left') right'
        __eo_mk_apply (__eo_mk_apply (.UOp .eq) lhs) rhs), by
      show _ = __eo_prog_str_concat_unify_rev last a aTail b bTail
      unfold __eo_prog_str_concat_unify_rev app2
      rfl⟩
  | .str_concat_unify_base, .cons head (.cons b (.cons bTail (.cons ty .nil))), .nil =>
    ⟨(match head, b, bTail, ty with
      | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ => .Stuck
      | head, b, bTail, .Apply (.UOp .Seq) elemTy =>
        let rest := app2 .str_concat b bTail
        let lhs := app2 .eq head (app2 .str_concat head rest)
        let empty := __seq_empty (.Apply (.UOp .Seq) elemTy)
        let rest' := __eo_list_singleton_elim (.UOp .str_concat) rest
        let rhs := __eo_mk_apply (__eo_mk_apply (.UOp .eq) empty) rest'
        __eo_mk_apply (eqLeft lhs) rhs
      | _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_concat_unify_base head b bTail ty
      unfold __eo_prog_str_concat_unify_base app2 eqLeft
      rfl⟩
  | .str_concat_unify_base_rev, .cons last (.cons b (.cons bTail (.cons ty .nil))), .nil =>
    ⟨(match last, b, bTail, ty with
      | .Stuck, _, _, _ | _, .Stuck, _, _ | _, _, .Stuck, _ => .Stuck
      | last, b, bTail, .Apply (.UOp .Seq) elemTy =>
        let op := .UOp .str_concat
        let rightEnd := __eo_mk_apply (.Apply op last) (__eo_nil op (__eo_typeof b))
        let right := __eo_mk_apply (.Apply op b) (__eo_list_concat op bTail rightEnd)
        let lhs := __eo_mk_apply (eqLeft last) right
        let empty := __seq_empty (.Apply (.UOp .Seq) elemTy)
        let rest' := __eo_list_singleton_elim op (app2 .str_concat b bTail)
        let rhs := __eo_mk_apply (__eo_mk_apply (.UOp .eq) empty) rest'
        __eo_mk_apply (__eo_mk_apply (.UOp .eq) lhs) rhs
      | _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_concat_unify_base_rev last b bTail ty
      unfold __eo_prog_str_concat_unify_base_rev app2 eqLeft
      rfl⟩
  | .str_contains_split_char, .cons a (.cons b (.cons cs (.cons w .nil))), .cons i .nil =>
    ⟨(match a, b, cs, w, Proof.pf (look i) with
      | .Stuck, _, _, _, _ | _, .Stuck, _, _, _ | _, _, .Stuck, _, _ | _, _, _, .Stuck, _ => .Stuck
      | a, b, cs, w, .pf (app2 .eq (.Apply (.UOp .str_len) w') (.Numeral 1)) =>
        let rest := app2 .str_concat b cs
        let whole := app2 .str_contains (app2 .str_concat a rest) w
        let first := app2 .str_contains a w
        let rest' := __eo_list_singleton_elim (.UOp .str_concat) rest
        let second := __eo_mk_apply (__eo_mk_apply (.UOp .str_contains) rest') w
        __eo_requires (__eo_eq w w') (.Boolean true)
          (__eo_mk_apply (eqLeft whole) (__eo_mk_apply (.Apply (.UOp .or) first)
            (__eo_mk_apply (__eo_mk_apply (.UOp .or) second) (.Boolean false))))
      | _, _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_contains_split_char a b cs w (.pf _)
      rw [hl]
      unfold __eo_prog_str_contains_split_char app2 eqLeft
      rfl⟩
  | .str_substr_concat2, .cons a (.cons b (.cons cs (.cons start (.cons count .nil)))), .cons i .nil =>
    ⟨(match a, b, cs, start, count, Proof.pf (look i) with
      | .Stuck, _, _, _, _, _ | _, .Stuck, _, _, _, _ | _, _, .Stuck, _, _, _
      | _, _, _, .Stuck, _, _ | _, _, _, _, .Stuck, _ => .Stuck
      | a, b, cs, start, count, .pf (app2 .eq (app2 .geq start' (.Apply (.UOp .str_len) a')) (.Boolean true)) =>
        let rest := app2 .str_concat b cs
        let whole := substr (app2 .str_concat a rest) start count
        let offset := app2 .neg start (.Apply (.UOp .str_len) a)
        let rest' := __eo_list_singleton_elim (.UOp .str_concat) rest
        let part := __eo_mk_apply (__eo_mk_apply (__eo_mk_apply (.UOp .str_substr) rest') offset) count
        __eo_requires (__eo_and (__eo_eq start start') (__eo_eq a a')) (.Boolean true)
          (__eo_mk_apply (eqLeft whole) part)
      | _, _, _, _, _, _ => .Stuck), by
      show _ = __eo_prog_str_substr_concat2 a b cs start count (.pf _)
      rw [hl]
      unfold __eo_prog_str_substr_concat2 substr app2 eqLeft
      rfl⟩
  | .arrays_read_over_write_1, .cons t .nil, .nil => ⟨readWrite₁ t, readWrite₁_eq t⟩
  | .arrays_read_over_write, .cons t .nil, .cons i .nil =>
    ⟨readWrite t (look i), by rw [readWrite_eq, hl]; rfl⟩
  | .array_read_over_write2, .cons a (.cons i (.cons j (.cons e .nil))), .cons k .nil =>
    ⟨readWrite₂ a i j e (look k), by rw [readWrite₂_eq, hl]; rfl⟩
  -- Additional CPC rules whose helpers already compile natively.
  | .arith_int_eq_conflict, .cons a1 (.cons a2 .nil), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_int_eq_conflict a1 a2 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .arith_max_geq1, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_max_geq1 a1 a2), rfl⟩
  | .arith_max_geq2, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_max_geq2 a1 a2), rfl⟩
  | .arith_mod_over_mod, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_arith_mod_over_mod a1 a2 a3 a4 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .array_store_swap, .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_array_store_swap a1 a2 a3 a4 a5 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .bv_ite_const_cond_1, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_ite_const_cond_1 a1 a2), rfl⟩
  | .bv_ite_const_cond_2, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_ite_const_cond_2 a1 a2), rfl⟩
  | .bv_ite_width_one, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_ite_width_one a1), rfl⟩
  | .bv_ite_width_one_not, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_ite_width_one_not a1), rfl⟩
  | .bv_nand_eliminate, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_nand_eliminate a1 a2), rfl⟩
  | .bv_shl_by_const_0, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_shl_by_const_0 a1 a2), rfl⟩
  | .bv_udiv_one, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_udiv_one a1 a2), rfl⟩
  | .bv_udiv_zero, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_udiv_zero a1 a2), rfl⟩
  | .bv_ule_eliminate, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_ule_eliminate a1 a2), rfl⟩
  | .bv_ult_zero_2, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_ult_zero_2 a1 a2), rfl⟩
  | .bv_urem_one, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_urem_one a1 a2), rfl⟩
  | .bv_xnor_eliminate, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_xnor_eliminate a1 a2), rfl⟩
  | .bv_zero_extend_eliminate_0, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_bv_zero_extend_eliminate_0 a1), rfl⟩
  | .cnf_equiv_neg1, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_cnf_equiv_neg1 a1), rfl⟩
  | .cnf_equiv_neg2, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_cnf_equiv_neg2 a1), rfl⟩
  | .distinct_values, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_distinct_values a1 a2), rfl⟩
  | .implies_elim, .nil, .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_implies_elim (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .ite_elim1, .nil, .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_ite_elim1 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .ite_not_cond, .cons a1 (.cons a2 (.cons a3 .nil)), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_ite_not_cond a1 a2 a3), rfl⟩
  | .not_or_elim, .cons a1 .nil, .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_not_or_elim a1 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .quant_var_reordering, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_quant_var_reordering a1), rfl⟩
  | .re_all_elim, .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_all_elim), rfl⟩
  | .re_concat_merge, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_concat_merge a1 a2 a3 a4), rfl⟩
  | .re_in_empty, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_in_empty a1), rfl⟩
  | .re_inter_all, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_inter_all a1 a2), rfl⟩
  | .re_inter_const_const_conflict, .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_inter_const_const_conflict a1 a2 a3 a4 a5 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .re_loop_neg, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_loop_neg a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .re_loop_star, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_re_loop_star a1 a2 a3 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .re_range_emp, .cons a1 (.cons a2 .nil), .cons n1 (.cons n2 (.cons n3 .nil)) =>
    ⟨inline_cpc_rule% (__eo_prog_re_range_emp a1 a2 (.pf (look n1)) (.pf (look n2)) (.pf (look n3))), by
      rw [hl, hl, hl]; rfl⟩
  | .re_repeat_elim, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_repeat_elim a1 a2), rfl⟩
  | .re_star_emp, .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_star_emp), rfl⟩
  | .re_star_none, .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_star_none), rfl⟩
  | .re_star_union_char, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_star_union_char a1 a2), rfl⟩
  | .re_star_union_drop_emp, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_star_union_drop_emp a1 a2), rfl⟩
  | .re_union_all, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_union_all a1 a2), rfl⟩
  | .re_union_const_elim, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_re_union_const_elim a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .seq_nth_concat_unit, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_seq_nth_concat_unit a1 a2), rfl⟩
  | .seq_nth_concat_unit_gen, .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_seq_nth_concat_unit_gen a1 a2 a3 a4 a5 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_eq_singleton_emp, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_eq_singleton_emp a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_ext, .nil, .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_ext (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_inter_emp1, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_inter_emp1 a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_is_empty_elim, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_is_empty_elim a1 a2), rfl⟩
  | .sets_member_emp, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_member_emp a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_minus_emp2, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_minus_emp2 a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_minus_self, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_minus_self a1 a2), rfl⟩
  | .sets_union_emp2, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_union_emp2 a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .sets_union_member, .cons a1 (.cons a2 (.cons a3 .nil)), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_sets_union_member a1 a2 a3), rfl⟩
  | .str_concat_clash, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_concat_clash a1 a2 a3 a4 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_concat_clash_rev, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_concat_clash_rev a1 a2 a3 a4 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_contains_cnst_split_leq_one, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_contains_cnst_split_leq_one a1 a2 a3 a4 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_contains_concat_find_contra, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_contains_concat_find_contra a1 a2 a3 a4 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_contains_refl, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_contains_refl a1), rfl⟩
  | .str_contains_strip_from_int_post, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_contains_strip_from_int_post a1 a2 a3 a4 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_in_re_from_int_nemp_dig_range, .cons a1 .nil, .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_in_re_from_int_nemp_dig_range a1 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_indexof_contains_pre, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_indexof_contains_pre a1 a2 a3 a4 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_indexof_find_emp, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 (.cons n2 (.cons n3 .nil)) =>
    ⟨inline_cpc_rule% (__eo_prog_str_indexof_find_emp a1 a2 a3 (.pf (look n1)) (.pf (look n2))
      (.pf (look n3))), by
      rw [hl, hl, hl]; rfl⟩
  | .str_indexof_no_contains, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_indexof_no_contains a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_indexof_strip_prefix_len, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_indexof_strip_prefix_len a1 a2 a3 a4 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_is_digit_elim, .cons a1 .nil, .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_is_digit_elim a1), rfl⟩
  | .str_leq_concat_false, .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_leq_concat_false a1 a2 a3 a4 a5 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_leq_concat_true,
      .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 (.cons n2 (.cons n3 .nil)) =>
    ⟨inline_cpc_rule% (__eo_prog_str_leq_concat_true a1 a2 a3 a4 a5 (.pf (look n1)) (.pf (look n2))
      (.pf (look n3))), by
      rw [hl, hl, hl]; rfl⟩
  | .str_prefixof_elim, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_prefixof_elim a1 a2), rfl⟩
  | .str_replace_all_find,
      .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 (.cons n2 (.cons n3 (.cons n4 .nil))) =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_all_find a1 a2 a3 a4 a5 (.pf (look n1)) (.pf (look n2))
      (.pf (look n3)) (.pf (look n4))), by
      rw [hl, hl, hl, hl]; rfl⟩
  | .str_replace_id, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_id a1 a2), rfl⟩
  | .str_replace_no_contains, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_no_contains a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_replace_one_pre, .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_one_pre a1 a2 a3 a4 a5 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_replace_prefix, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_prefix a1 a2 a3 a4), rfl⟩
  | .str_replace_prefix_concat, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_replace_prefix_concat a1 a2 a3 a4), rfl⟩
  | .str_substr_ctn_contra, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_substr_ctn_contra a1 a2 a3 a4 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .str_to_int_concat_neg_one, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_to_int_concat_neg_one a1 a2 a3 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_to_lower_concat, .cons a1 (.cons a2 (.cons a3 .nil)), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_to_lower_concat a1 a2 a3), rfl⟩
  | .str_update_concat_fit0, .cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_update_concat_fit0 a1 a2 a3 a4 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_update_fit, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_str_update_fit a1 a2 a3 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .str_update_oob, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_str_update_oob a1 a2 a3 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .uf_bv2nat_int2bv, .cons a1 (.cons a2 .nil), .cons n1 .nil =>
    ⟨inline_cpc_rule% (__eo_prog_uf_bv2nat_int2bv a1 a2 (.pf (look n1))), by
      rw [hl]; rfl⟩
  | .uf_bv2nat_int2bv_extend, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_uf_bv2nat_int2bv_extend a1 a2 a3 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .uf_bv2nat_int2bv_extract, .cons a1 (.cons a2 (.cons a3 .nil)), .cons n1 (.cons n2 .nil) =>
    ⟨inline_cpc_rule% (__eo_prog_uf_bv2nat_int2bv_extract a1 a2 a3 (.pf (look n1)) (.pf (look n2))), by
      rw [hl, hl]; rfl⟩
  | .uf_int2bv_bv2nat, .cons a1 (.cons a2 .nil), .nil =>
    ⟨inline_cpc_rule% (__eo_prog_uf_int2bv_bv2nat a1 a2), rfl⟩
  | r, args, ps => ⟨__eo_cmd_step_proven s r args ps, rfl⟩

private def scopeStep (look : Int → Term) : CRule → CArgList → Term → CIndexList → Term
  | .scope, .nil, a, .cons i .nil => inline_cpc_rule% (__eo_prog_scope a (.pf (look i)))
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
