import Telos.Core.Node.TermTyCache
import Telos.Core.Check.TranslatableGen
import Cpc.TranslationChecks

/-!
# Deciding the translation side conditions fast

Logos's checker requires of each argument of a rule that its translation to an
SMT term is well typed (`CmdListTranslationOk`, `eoHasSmtTranslation t`:
`__smtx_typeof (__eo_to_smt t) ≠ None`). Cpc decides it by translating and
typing. The translation of a component skolem of a membership's unfolding,
`(@re_unfold_pos_component s r i)`, is the `i`-th component of `s` written with
`str.substr` and `str.indexof_re_split`: `s` occurs three times at each of the
`i` levels, so the term, shared in memory, is exponential as a tree, and so is
its typing, which does not share. Unfoldings nest these skolems in one another.

`termTyF t` is the type of `t`'s translation (`termTyF_eq`), computed without
translating the skolems: the type of a component is that of the string and the
regular expression's components (`compTy_eq`); a term with such a skolem is
typed from its children's types by the typing rules of the operators above
the skolems (`termTy_*`), and a term without one by Logos, as before.

The instances below decide the side conditions with `termTyCached` for the typing
of a term; their priority makes the checks of the rewriter and of the proofs
use them. A step's side condition is Logos's generated check, compiled with
`termTyCached` (`@[csimp]`).
-/

open Eo Smtm SmtEval

namespace Telos

/-- The side condition of a step of a rule that asks of its arguments only that
they translate (the default of Logos's generated check, `hr` by `rfl`). -/
theorem cmdTranslationOk_of_args {r : CRule} {args : CArgList} {premises : CIndexList}
    (h : cArgListTranslationOk args)
    (hr : __eo_translatable_rule_args r args = __eo_translatable_args args := by rfl) :
    cmdTranslationOk (CCmd.step r args premises) := by
  show __eo_translatable_rule_args r args = true
  rw [hr, cArgListTranslationOk_iff]; exact h

end Telos

namespace Telos.FastTr

open Telos.Node (termTy termTyCached termTyCached_eq)

/-- `__eo_translatable_smt_type`, compiled here (`@[csimp]`). -/
def smtTypeOk : SmtType → native_Bool
  | .None => false
  | _ => true

@[csimp] theorem smtTypeOk_csimp : @__eo_translatable_smt_type = @smtTypeOk := by
  funext T; cases T <;> rfl

/-- `__eo_translatable_type`, compiled here (`@[csimp]`) on telos's copies of
the typing (`Telos/Core/Native/SmtGen.lean`). -/
def translatableTypeF (t : Term) : native_Bool := __smtx_type_wf (__eo_to_smt_type t)

@[csimp] theorem translatableType_csimp : @__eo_translatable_type = @translatableTypeF := rfl

/-! ## The side conditions, decided with `termTyCached` -/

instance (priority := high) decEoHasSmtTranslationF (t : Term) : Decidable (eoHasSmtTranslation t) :=
  decidable_of_iff (termTyCached t ≠ SmtType.None) (by rw [termTyCached_eq]; rfl)

/-- `eoListAllHaveSmtTranslationB`, with `termTyCached`. -/
def listOkF : Term → Bool
  | Term.__eo_List_nil => true
  | Term.Apply (Term.Apply Term.__eo_List_cons t) ts => decide (termTyCached t ≠ .None) && listOkF ts
  | _ => false

theorem listOkF_iff : ∀ t : Term, listOkF t = true ↔ EoListAllHaveSmtTranslation t := by
  intro t
  fun_induction listOkF t <;>
    simp_all [EoListAllHaveSmtTranslation, eoHasSmtTranslation, termTyCached_eq, Node.termTy]

instance (priority := high) decEoListAllF (t : Term) : Decidable (EoListAllHaveSmtTranslation t) :=
  decidable_of_iff _ (listOkF_iff t)

instance (priority := high) decCArgListF : (args : CArgList) → Decidable (cArgListTranslationOk args)
  | CArgList.nil => isTrue trivial
  | CArgList.cons a args =>
    have := decCArgListF args
    inferInstanceAs (Decidable (eoHasSmtTranslation a ∧ cArgListTranslationOk args))

/-! ## The generated checks, with `termTyCached`

A step's side condition is Logos's generated check `__eo_translatable_cmd`,
which types its arguments through `__eo_translatable_term`,
`__eo_translatable_wf_term` and `__eo_translatable_wf_elem`. The compiler
replaces those three by their versions with `termTyCached` (`@[csimp]`), so the
check, and every check built on it, types fast. -/

/-- `__eo_translatable_term`, with `termTyCached`. -/
def translatableTermF (t : Term) : native_Bool := __eo_translatable_smt_type (termTyCached t)

@[csimp] theorem translatableTerm_csimp : @__eo_translatable_term = @translatableTermF := by
  funext t; rw [translatableTermF, termTyCached_eq]; rfl

/-- `__eo_translatable_wf_term`, with `termTyCached`. -/
def translatableWfTermF (t : Term) : native_Bool :=
  let T := termTyCached t
  native_and (__eo_translatable_smt_type T) (__smtx_type_wf T)

@[csimp] theorem translatableWfTerm_csimp : @__eo_translatable_wf_term = @translatableWfTermF := by
  funext t; rw [translatableWfTermF, termTyCached_eq]; rfl

/-- `__eo_translatable_wf_elem`, with `termTyCached`. -/
def translatableWfElemF (t : Term) : native_Bool := __smtx_type_wf_component (termTyCached t)

@[csimp] theorem translatableWfElem_csimp : @__eo_translatable_wf_elem = @translatableWfElemF := by
  funext t; rw [translatableWfElemF, termTyCached_eq]; rfl

/-! ## A step's side condition, with `termTyCached`

Logos compiles `__eo_translatable_cmd` against its own checks, which the
`@[csimp]` lemmas above do not reach. `cmdF` is it with the fast checks, through
the generated copy of the match on the rule (`ruleArgsWith`,
`Telos/Core/Check/TranslatableGen.lean`). -/

/-- `__eo_translatable_list_from`, with `termTyCached`. -/
def listFromF (b : native_Bool) : Term → native_Bool
  | Term.__eo_List_nil => b
  | Term.Apply (Term.Apply Term.__eo_List_cons x) xs => listFromF (native_ite b (translatableTermF x) false) xs
  | _ => false

theorem listFromF_eq : ∀ (b : native_Bool) (t : Term), listFromF b t = __eo_translatable_list_from b t := by
  intro b t
  fun_induction listFromF b t <;>
    simp_all [__eo_translatable_list_from, ← translatableTerm_csimp]

/-- `__eo_translatable_args_from`, with `termTyCached`. -/
def argsFromF (b : native_Bool) : CArgList → native_Bool
  | CArgList.nil => b
  | CArgList.cons a as => argsFromF (native_ite b (translatableTermF a) false) as

theorem argsFromF_eq : ∀ (b : native_Bool) (as : CArgList), argsFromF b as = __eo_translatable_args_from b as := by
  intro b as
  induction as generalizing b with
  | nil => rfl
  | cons a as ih => simp only [argsFromF, __eo_translatable_args_from, ih, ← translatableTerm_csimp]

/-- `__eo_translatable_rule_args`, with `termTyCached`. -/
def ruleArgsF : CRule → CArgList → native_Bool :=
  ruleArgsWith native_and false translatableTermF (listFromF true) __eo_translatable_type translatableWfTermF
    translatableWfElemF (argsFromF true)

theorem ruleArgsF_eq : ruleArgsF = __eo_translatable_rule_args := by
  have hl : listFromF true = __eo_translatable_list := by
    funext t; rw [listFromF_eq]; rfl
  have ha : argsFromF true = __eo_translatable_args := by
    funext as; rw [argsFromF_eq]; rfl
  rw [ruleArgs_eq_with, ruleArgsF, hl, ha, ← translatableTerm_csimp, ← translatableWfTerm_csimp,
    ← translatableWfElem_csimp]

/-- `__eo_translatable_cmd`, with `termTyCached`. -/
def cmdF : CCmd → native_Bool
  | CCmd.assume_push F => translatableTermF F
  | CCmd.step r args _ => ruleArgsF r args
  | _ => true

theorem cmdF_eq (c : CCmd) : cmdF c = __eo_translatable_cmd c := by
  cases c <;> simp [cmdF, __eo_translatable_cmd, ruleArgsF_eq, ← translatableTerm_csimp]

instance (priority := high) decCmdF (c : CCmd) : Decidable (cmdTranslationOk c) :=
  decidable_of_iff (cmdF c = true) (by rw [cmdF_eq]; rfl)

/-! ## A translation cache shared by the commands in one proof -/

private abbrev Check := StateM Node.TermTyCache Bool

private def Runs (m : Check) (b : Bool) : Prop := ∀ s, (m.run s).1 = b

private def both (a b : Check) : Check := fun s =>
  let result := a.run s
  if result.1 then b.run result.2 else (false, result.2)

private theorem both_runs {a b : Check} {x y : Bool} (ha : Runs a x) (hb : Runs b y) :
    Runs (both a b) (native_and x y) := by
  intro s
  change (if (a.run s).1 then b.run (a.run s).2 else (false, (a.run s).2)).1 = native_and x y
  rw [ha s]
  cases x
  · rfl
  · exact hb (a.run s).2

private def testTerm (test : SmtType → Bool) (t : Term) : Check := do
  let ty ← Node.termTyM t
  pure (test ty.1)

private theorem testTerm_runs (test : SmtType → Bool) (t : Term) :
    Runs (testTerm test t) (test (termTy t)) := by
  intro s
  let ty := ((Node.termTyM t).run s).1
  exact congrArg test (ty.2.trans (Node.termTyF_eq t))

private def termCheck (t : Term) : Check := testTerm __eo_translatable_smt_type t

private theorem termCheck_runs (t : Term) : Runs (termCheck t) (__eo_translatable_term t) :=
  testTerm_runs _ t

private def listCheck : Term → Check
  | Term.__eo_List_nil => pure true
  | Term.Apply (Term.Apply Term.__eo_List_cons x) xs => both (termCheck x) (listCheck xs)
  | _ => pure false

private theorem listCheck_runs (ts : Term) : Runs (listCheck ts) (__eo_translatable_list ts) := by
  change Runs (listCheck ts) (__eo_translatable_list_from true ts)
  fun_induction listCheck ts with
  | case1 => intro s; rfl
  | case2 x xs ih =>
    have h := both_runs (termCheck_runs x) ih
    intro s
    rw [h s, __eo_translatable_list_from]
    have eqFalse : ∀ ys, __eo_translatable_list_from false ys = false := by
      intro ys
      fun_induction listCheck ys <;> simp_all [__eo_translatable_list_from, native_ite]
    cases __eo_translatable_term x
    · exact (eqFalse xs).symm
    · rfl
  | case3 ts h₁ h₂ => simp_all [__eo_translatable_list_from, Runs] <;> intros <;> rfl

private def argsCheck : CArgList → Check
  | .nil => pure true
  | .cons x xs => both (termCheck x) (argsCheck xs)

private theorem argsCheck_runs (args : CArgList) : Runs (argsCheck args) (__eo_translatable_args args) := by
  have eqFalse : ∀ xs, __eo_translatable_args_from false xs = false := by
    intro xs
    induction xs <;> simp_all [__eo_translatable_args_from, native_ite]
  change Runs (argsCheck args) (__eo_translatable_args_from true args)
  induction args with
  | nil => intro s; rfl
  | cons x xs ih =>
    have h := both_runs (termCheck_runs x) ih
    intro s
    change ((both (termCheck x) (argsCheck xs)).run s).1 = _
    rw [h s, __eo_translatable_args_from]
    cases __eo_translatable_term x
    · exact (eqFalse xs).symm
    · rfl

private def sortCheck (t : Term) : Check := do
  let ty ← Node.sortTyM t
  return ty.1.wellFormed

private theorem sortCheck_runs (t : Term) : Runs (sortCheck t) (__eo_translatable_type t) := by
  intro s
  exact congrArg SortTyping.wellFormed ((Node.sortTyM t).run s).1.2

private def cmdCheck : CCmd → Check
  | .assume_push F => termCheck F
  | .step r args _ => ruleArgsWith both (pure false) termCheck listCheck sortCheck
      (testTerm fun T => native_and (__eo_translatable_smt_type T) (__smtx_type_wf T))
      (testTerm __smtx_type_wf_component) argsCheck r args
  | _ => pure true

private theorem cmdCheck_runs (cmd : CCmd) : Runs (cmdCheck cmd) (__eo_translatable_cmd cmd) := by
  cases cmd with
  | assume_push t => exact termCheck_runs t
  | step r args ps =>
    change Runs (cmdCheck (.step r args ps)) (__eo_translatable_rule_args r args)
    rw [ruleArgs_eq_with]
    exact ruleArgsWith_rel Runs both_runs (fun _ => rfl) termCheck_runs listCheck_runs
      sortCheck_runs (testTerm_runs _) (testTerm_runs _) argsCheck_runs r args
  | _ => intro s; rfl

private def decideCmdList (cmds : CCmdList) : StateM Node.TermTyCache (Decidable (CmdListTranslationOk cmds)) :=
  match cmds with
  | .nil => pure (isTrue CmdListTranslationOk.nil)
  | .cons c cmds => fun s =>
    let result := (cmdCheck c).run s
    if h : result.1 = true then
      have hc : cmdTranslationOk c := (cmdCheck_runs c s).symm.trans h
      match (decideCmdList cmds).run result.2 with
      | (isTrue hcs, cache) => (isTrue (CmdListTranslationOk.cons c cmds hc hcs), cache)
      | (isFalse hcs, cache) => (isFalse fun h => hcs (by cases h; assumption), cache)
    else
      have hc : ¬cmdTranslationOk c := fun hc => h ((cmdCheck_runs c s).trans hc)
      (isFalse fun h => hc (by cases h; assumption), result.2)

instance (priority := high) decCmdListF (cmds : CCmdList) : Decidable (CmdListTranslationOk cmds) :=
  (decideCmdList cmds).run' {}

/-- The side conditions of `cmds`, starting from the types that `types` knows. -/
def decCmdListWith (types : Node.TermTyCache) (cmds : CCmdList) :
    Decidable (CmdListTranslationOk cmds) :=
  (decideCmdList cmds).run' types

end Telos.FastTr
