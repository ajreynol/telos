import Telos.Core.Node.TermTyCache
import Telos.Core.TranslatableGen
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
`Telos/Core/TranslatableGen.lean`). -/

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
  ruleArgsWith translatableTermF (listFromF true) __eo_translatable_type translatableWfTermF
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

instance (priority := high) decCmdListF : (cmds : CCmdList) → Decidable (CmdListTranslationOk cmds)
  | CCmdList.nil => isTrue CmdListTranslationOk.nil
  | CCmdList.cons c cmds =>
    if hc : cmdTranslationOk c then
      match decCmdListF cmds with
      | isTrue hcs => isTrue (CmdListTranslationOk.cons c cmds hc hcs)
      | isFalse hcs => isFalse fun h => hcs (by cases h; assumption)
    else isFalse fun h => hc (by cases h; assumption)

end Telos.FastTr
