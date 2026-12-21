import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReAtom
import TelosProofs.Core.Theory.Strings.WordChain
import TelosProofs.Core.Theory.Arith.ArithRed

/-! CPC membership for regex atoms and the universal language. -/

open Eo Smtm SmtEval

namespace Telos.ReAtom

open Node Template AciProof WordChain ArithRedProof QuantBinderProof

namespace Call

def eo (a : Call) : Term := a.node.toEo

private def symbolHead : Term → Prop
  | .Apply f _ => symbolHead f
  | .UConst .. | .Var .. => True
  | _ => False

private def applied : Term → Prop
  | .Apply f _ => symbolHead f
  | _ => False

private theorem spine {f : Term} (hf : symbolHead f) {xs : List Term} (hs : 1 ≤ xs.length) :
    applied ((AppShape.spine f (.atLeast 1)).toEo xs) := by
  rw [AppShape.toEo, Arity.accepts, ite_eq_left (decide_eq_true hs)]
  cases xs with
  | nil => cases hs
  | cons x xs =>
    simp only [List.foldl_cons]
    clear hs
    induction xs generalizing f x with
    | nil => exact hf
    | cons y ys ih => exact ih (f := .Apply f x) hf y

private theorem shape (a : Call) : applied a.eo := by
  obtain ⟨n, h⟩ := a
  change applied n.toEo
  unfold isCall at h
  split at h <;> try contradiction
  all_goals
    rw [toEo_app, Op.eoShape, toEo, nodeEoShape]
    simp only [isFnSkolemTerm, Bool.false_eq_true, ite_false]
    apply spine
    · trivial
    · simpa using h

/-- A nonempty application headed by a symbol is distinct from every
built-in operator tested by flattening, consumption and inclusion. -/
private theorem excludes (a : Call) {t : Term} (h : ¬ applied t) : a.eo ≠ t :=
  fun e => h (e ▸ a.shape)

@[simp] theorem neStuck (a : Call) : a.eo ≠ .Stuck := a.excludes id

@[simp] theorem neConst (a : Call) (i t) : a.eo ≠ .UConst i t := a.excludes id

@[simp] theorem neVar (a : Call) (x t) : a.eo ≠ .Var x t := a.excludes id

@[simp] theorem neOp (a : Call) (op) : a.eo ≠ .UOp op := a.excludes id

@[simp] theorem neOp1 (a : Call) (op x) : a.eo ≠ .Apply (.UOp op) x := a.excludes id

@[simp] theorem neOp2 (a : Call) (op x y) : a.eo ≠ .Apply (.Apply (.UOp op) x) y := a.excludes id

@[simp] theorem neIte (a : Call) (c x y) : a.eo ≠ .Apply (.Apply (.Apply (.UOp .ite) c) x) y := a.excludes id

theorem nullable (a : Call) : __re_nullable a.eo = .Stuck := by
  apply __re_nullable.eq_11 <;> simp

theorem derivative (a : Call) (c : Nat) : __derivative (.String [c]) a.eo = .Stuck := by
  apply __derivative.eq_13 <;> simp

end Call

private abbrev allChar : Term := .UOp .re_allchar
private abbrev noneRe : Term := .UOp .re_none
private abbrev eps : Term := .Apply (.UOp .str_to_re) (.String [])

private def encoded : Form → Term
  | .all => .UOp .re_all
  | .allStar => .Apply (.UOp .re_mult) allChar
  | .char => allChar
  | .range lo hi => eoApp2 .re_range (.String [lo]) (.String [hi])

private theorem formEo {r : Node} {f : Form} (h : form? r = some f) : r.toEo = encoded f := by
  unfold form? at h
  split at h
  · cases h
    simp [toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, encoded]
  · cases h
    simp [toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, encoded]
  · cases h
    simp [toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, encoded]
  · rename_i lo hi
    cases h
    change (mkNode .REGEXP_RANGE #[.const (.string [lo]), .const (.string [hi])]).toEo = _
    rw [toEo_k2 (op := .re_range) rfl, toEo, Const.toEo, toEo, Const.toEo]
    rfl
  · cases h

theorem asCode (c : Nat) : __eo_to_z (.String [c]) = .Numeral (code c) := by
  change Term.Numeral (native_str_to_code [c]) = _
  have h : (c ≤ native_z_max_code_point) ↔ c < 196608 := by
    change (c : Int) ≤ 196607 ↔ c < 196608
    omega
  simp [native_str_to_code, native_char_valid, code, h]

theorem leCode (lo hi : Int) :
    __eo_ite (__eo_eq (.Numeral hi) (.Numeral lo)) (.Boolean true) (__eo_gt (.Numeral hi) (.Numeral lo)) =
      .Boolean (decide (lo ≤ hi)) := by
  by_cases he : lo = hi
  · subst hi
    rw [eo_eq_self (by simp), eo_ite_true]
    simp
  · rw [eo_eq (by simp) (by simp), decide_eq_false (fun hh => he (Term.Numeral.inj hh)), eo_ite_false]
    change Term.Boolean (decide (lo < hi)) = Term.Boolean (decide (lo ≤ hi))
    by_cases hlt : lo < hi
    · rw [decide_eq_true hlt, decide_eq_true (Int.le_of_lt hlt)]
    · rw [decide_eq_false hlt, decide_eq_false (show ¬ lo ≤ hi by omega)]

theorem derivativeRange (lo hi c : Nat) :
    __derivative (.String [c]) (eoApp2 .re_range (.String [lo]) (.String [hi])) =
      if inside lo c hi then eps else noneRe := by
  rw [eoApp2, __derivative.eq_9 _ _ _ (by simp), asCode, asCode, asCode, leCode, leCode]
  cases h : inside lo c hi with
  | false =>
    change (decide (code lo ≤ code c) && decide (code c ≤ code hi)) = false at h
    change __eo_ite (.Boolean (decide (code lo ≤ code c) && decide (code c ≤ code hi))) _ _ = _
    rw [h, eo_ite_false]
    rfl
  | true =>
    change (decide (code lo ≤ code c) && decide (code c ≤ code hi)) = true at h
    change __eo_ite (.Boolean (decide (code lo ≤ code c) && decide (code c ≤ code hi))) _ _ = _
    rw [h, eo_ite_true]
    rfl

private theorem step (c : Nat) (w : List Nat) (r : Term) (hr : r ≠ .Stuck) (hn : r ≠ noneRe) :
    __str_eval_str_in_re_rec (ofWord (c :: w)) r = __str_eval_str_in_re_rec (ofWord w) (__derivative (.String [c]) r) :=
  __str_eval_str_in_re_rec.eq_5 _ _ _ hr hn

private theorem evalNone (w : List Nat) : __str_eval_str_in_re_rec (ofWord w) noneRe = .Boolean false := by
  cases w <;> rfl

private theorem evalEps (w : List Nat) : __str_eval_str_in_re_rec (ofWord w) eps = .Boolean w.isEmpty := by
  cases w with
  | nil => rfl
  | cons c w =>
    rw [step c w eps (by simp) (by simp), __derivative.eq_7 _ (by simp), evalNone]
    rfl

private theorem evalAll (w : List Nat) : __str_eval_str_in_re_rec (ofWord w) (encoded .all) = .Boolean true := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [step c w _ (by simp [encoded]) (by simp [encoded])]
    exact ih

private theorem evalAllStar (w : List Nat) :
    __str_eval_str_in_re_rec (ofWord w) (encoded .allStar) = .Boolean true := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [step c w _ (by simp [encoded]) (by simp [encoded]), encoded,
      __derivative.eq_6 _ _ (by simp), __derivative.eq_12 _ (by simp)]
    exact ih

private theorem evalWord (w : List Nat) (f : Form) :
    __str_eval_str_in_re_rec (ofWord w) (encoded f) = .Boolean (accepts f w) := by
  cases f with
  | all => exact evalAll w
  | allStar => exact evalAllStar w
  | char =>
    cases w with
    | nil => rfl
    | cons c w =>
      rw [step c w _ (by simp [encoded]) (by simp [encoded]), encoded, __derivative.eq_12 _ (by simp), evalEps]
      cases w <;> rfl
  | range lo hi =>
    cases w with
    | nil => rfl
    | cons c w =>
      rw [step c w _ (by simp [encoded, eoApp2]) (by simp [encoded, eoApp2]), encoded, derivativeRange]
      cases h : inside lo c hi
      · rw [ite_eq_right Bool.false_ne_true, evalNone]
        cases w <;> simp [accepts, h]
      · rw [ite_eq_left rfl, evalEps]
        cases w <;> simp [accepts, h]

theorem rangeMembership (lo hi c : Nat) :
    __str_eval_str_in_re_rec (ofWord [c]) (eoApp2 .re_range (.String [lo]) (.String [hi])) =
      .Boolean (inside lo c hi) := by
  exact evalWord [c] (.range lo hi)

private theorem eval {n m : Node} (h : rhs? n = some m) :
    __eo_prog_str_in_re_eval (eqFormula n m) = eqFormula n m := by
  unfold rhs? at h
  split at h
  · rename_i w r
    split at h
    next hl =>
      cases hf : form? r with
      | none => simp [hf] at h
      | some f =>
        have he : mkBool (accepts f w) = m := by simpa [hf] using h
        subst m
        let n := mkNode .STRING_IN_REGEXP #[.const (.string w), r]
        let m := mkBool (accepts f w)
        have hn : n.toEo = eoApp2 .str_in_re (.String w) r.toEo := by
          rw [show n.toEo = _ from toEo_k2 (op := .str_in_re) rfl _ _, toEo, Const.toEo]
          rfl
        have hm : m.toEo = .Boolean (accepts f w) := by
          change (Node.const (.boolean (accepts f w))).toEo = _
          rw [toEo, Const.toEo]
        change __eo_prog_str_in_re_eval (eqFormula n m) = eqFormula n m
        simp only [eqFormula, hn, hm, eoApp2]
        rw [__eo_prog_str_in_re_eval.eq_1, show __eo_is_str (.String w) = .Boolean true from rfl,
          requires_self (by simp), flatten w hl, formEo hf, evalWord, requires_self (by simp)]
    next => cases h
  · cases h

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (cmds n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval (beq_iff_eq.mp hs)) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReAtom
