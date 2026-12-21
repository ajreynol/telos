import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReEvalBoundary
import TelosProofs.Core.Theory.Strings.ReNullable

/-! CPC search and replacement at the end of a string. -/

open Eo Smtm SmtEval

namespace Telos.ReEvalBoundary

open Node Template AciProof ArithRedProof QuantBinderProof

private abbrev emp : Term := .String []
private abbrev zero : Term := .Numeral 0
private abbrev minusOne : Term := .Numeral (-1)
private abbrev epsilon : Term := .Apply (.UOp .str_to_re) emp

private def pair (p q : Term) : Term := eoApp2 ._at__at_pair p q

private def search (r : Term) : Term := eoApp2 .re_concat r (eoApp2 .re_concat (.UOp .re_all) epsilon)

private theorem flatEmpty : __str_flatten (__eo_list_singleton_intro (.UOp .str_concat) emp) = emp := rfl

private theorem firstEmpty {r : Term} {b : Bool} (h : __re_nullable r = .Boolean b) :
    __str_first_match_rec emp r (search r) zero = if b then pair zero zero else pair minusOne minusOne := by
  have hr : r ≠ .Stuck := by intro hr; subst r; cases h
  rw [__str_first_match_rec.eq_5 _ _ _ hr (by simp [search, eoApp2]) (by simp)]
  have hn : __str_eval_str_in_re_rec emp (search r) = .Boolean b := by
    change __eo_and (__re_nullable r) (.Boolean true) = _
    rw [h]
    cases b <;> rfl
  rw [hn]
  cases b
  · rw [eo_ite_false]; rfl
  · rw [eo_ite_true, __str_first_match_rec_smallest.eq_4 _ _ hr (by simp), h, requires_self (by simp)]
    rfl

private theorem wordEo (w : List Nat) : (Node.const (.string w)).toEo = .String w := by
  rw [toEo, Const.toEo]

private theorem replacementEo (t : Node) : (replacement t).toEo =
    eoApp2 .str_concat emp (eoApp2 .str_concat t.toEo (eoApp2 .str_concat emp emp)) := by
  have hEmpty : empty.smtType = .Seq .Char := by
    change termTy empty.toEo = _
    rw [show empty.toEo = emp from wordEo [], termTy_string]
    rfl
  have h := LenConcat.toEo_concat (a := empty) (b := t) (cs := [empty]) hEmpty
  change (replacement t).toEo = _
  rw [show (replacement t).toEo = _ from h]
  simp only [LenConcat.tail, typedNilOfType, List.map_cons, List.map_nil,
    show empty.toEo = emp from wordEo [], eoRightAssocNil]

theorem oobEq (w : List Nat) (i : Int) :
    __eo_or (__eo_gt (.Numeral i) (__eo_len (.String w))) (__eo_is_neg (.Numeral i)) =
      .Boolean (decide (i < 0 ∨ (w.length : Int) < i)) := by
  change Term.Boolean (decide ((w.length : Int) < i) || decide (i < 0)) = _
  by_cases hi : i < 0 <;> by_cases hw : (w.length : Int) < i <;> simp [hi, hw]

private theorem evalIndex (w : List Nat) (r : Node) (i : Int) {m : Node}
    (h : indexValue? w.length i r = some m) :
    let n := mkNode .STRING_INDEXOF_RE #[.const (.string w), r, .const (.integer i)]
    __eo_prog_str_indexof_re_eval (eqFormula n m) = eqFormula n m := by
  intro n
  unfold indexValue? at h
  have hn : n.toEo = .Apply (.Apply (.Apply (.UOp .str_indexof_re) (.String w)) r.toEo) (.Numeral i) := by
    rw [show n.toEo = _ from toEo_k3 (op := .str_indexof_re) rfl _ _ _, wordEo,
      show (Node.const (.integer i)).toEo = _ from toEo_intC i]
  rw [eqFormula, hn, eoApp2, __eo_prog_str_indexof_re_eval.eq_1, oobEq]
  split at h
  next ho =>
    cases h
    have ho' : i < 0 ∨ (w.length : Int) < i := by simpa using ho
    rw [decide_eq_true ho', eo_ite_true, show (Node.const (.integer (-1))).toEo = _ from toEo_intC (-1),
      requires_self (by simp)]
  next ho =>
    have ho' : ¬ (i < 0 ∨ (w.length : Int) < i) := by simpa using ho
    rw [decide_eq_false ho', eo_ite_false]
    split at h
    next hi =>
      have hi := beq_iff_eq.mp hi
      have hExtract : __eo_extract (.String w) (.Numeral i) (__eo_len (.String w)) = emp := by
        subst i
        change Term.String (native_str_substr w w.length _) = emp
        simp [native_str_substr, native_str_len]
      rw [hExtract, flatEmpty, show __eo_is_str emp = .Boolean true from rfl, requires_self (by simp)]
      cases hb : ReNullable.nullable? r with
      | none => simp [hb] at h
      | some b =>
        have he : (Node.const (.integer (if b then i else -1))) = m := by simpa [hb] using h
        subst m
        have hfirst := firstEmpty (ReNullable.nullable_sound _ _ hb)
        simp only [search, eoApp2] at hfirst
        rw [hfirst, show (Node.const (.integer (if b then i else -1))).toEo = _ from toEo_intC _]
        cases b
        · change __eo_requires (__eo_ite (__eo_eq minusOne minusOne) minusOne _) minusOne _ = _
          rw [eo_eq_self (by simp), eo_ite_true, requires_self (by simp)]
        · change __eo_requires (__eo_ite (__eo_eq zero minusOne) minusOne (__eo_add (.Numeral i) zero))
            (.Numeral i) _ = _
          rw [show __eo_eq zero minusOne = .Boolean false from rfl, eo_ite_false,
            show __eo_add (.Numeral i) zero = .Numeral i from congrArg Term.Numeral (Int.add_zero i),
            requires_self (by simp)]
    next => cases h

private theorem replacementArgs (all : Bool) (r t : Node)
    (h : termTy (.Apply (.Apply (.Apply (.UOp (if all then .str_replace_re_all else .str_replace_re)) emp)
      r.toEo) t.toEo) ≠ .None) : r.toEo ≠ .Stuck ∧ t.toEo ≠ .Stuck := by
  have he : termTy (.Apply (.Apply (.Apply (.UOp (if all then .str_replace_re_all else .str_replace_re)) emp)
      r.toEo) t.toEo) = termTy (.Apply (.Apply (.Apply (.UOp .str_replace_re) emp) r.toEo) t.toEo) := by
    cases all
    · rfl
    · exact (termTy_str_replace_re_all emp _ _).trans (termTy_str_replace_re emp _ _).symm
  rw [he, termTy_str_replace_re] at h
  constructor <;> intro hs <;> rw [hs, termTy_stuck] at h <;>
    exact h (by simp [termTy_string, native_ite, native_Teq])

private theorem evalReplace (r t : Node) (b : Bool) (hb : ReNullable.nullable? r = some b)
    (hn : (mkNode .STRING_REPLACE_RE #[empty, r, t]).smtType ≠ .None) :
    let m := if b then replacement t else empty
    let n := mkNode .STRING_REPLACE_RE #[empty, r, t]
    __eo_prog_str_replace_re_eval (eqFormula n m) = eqFormula n m := by
  intro m n
  have hE : n.toEo = .Apply (.Apply (.Apply (.UOp .str_replace_re) emp) r.toEo) t.toEo := by
    rw [show n.toEo = _ from toEo_k3 (op := .str_replace_re) rfl _ _ _, show empty.toEo = emp from wordEo []]
  change termTy n.toEo ≠ .None at hn
  rw [hE] at hn
  obtain ⟨hr, ht⟩ := replacementArgs false r t hn
  have hfirst := firstEmpty (ReNullable.nullable_sound _ _ hb)
  simp only [search, eoApp2] at hfirst
  rw [eqFormula, hE, eoApp2, __eo_prog_str_replace_re_eval.eq_1, flatEmpty,
    show __eo_is_str emp = .Boolean true from rfl, requires_self (by simp), hfirst]
  cases b
  · change __eo_requires (__str_eval_replace_re emp r.toEo t.toEo (pair minusOne minusOne)) empty.toEo _ = _
    rw [pair, eoApp2, __str_eval_replace_re.eq_4 _ _ _ (by simp) hr ht, show empty.toEo = emp from wordEo [],
      requires_self (by simp)]
  · change __eo_requires (__str_eval_replace_re emp r.toEo t.toEo (pair zero zero)) (replacement t).toEo _ = _
    rw [pair, eoApp2, __str_eval_replace_re.eq_5 _ _ _ _ _ (by simp) (by simp) hr ht]
    change __eo_requires (__eo_mk_apply (__eo_mk_apply (.UOp .str_concat) emp)
      (__eo_mk_apply (.Apply (.UOp .str_concat) t.toEo)
        (__eo_mk_apply (__eo_mk_apply (.UOp .str_concat) emp) emp))) (replacement t).toEo _ = _
    have hs : __eo_mk_apply (.UOp .str_concat) emp = .Apply (.UOp .str_concat) emp := rfl
    have he : __eo_mk_apply (.Apply (.UOp .str_concat) emp) emp = eoApp2 .str_concat emp emp := rfl
    rw [hs, he, mk_apply (a := .Apply (.UOp .str_concat) t.toEo) (by simp) (by simp [eoApp2]),
      mk_apply (a := .Apply (.UOp .str_concat) emp) (by simp) (by simp),
      replacementEo]
    simp only [eoApp2]
    exact requires_self (by simp) _

private theorem evalReplaceAll (r t : Node) (hn : (mkNode .STRING_REPLACE_RE_ALL #[empty, r, t]).smtType ≠ .None) :
    let n := mkNode .STRING_REPLACE_RE_ALL #[empty, r, t]
    __eo_prog_str_replace_re_all_eval (eqFormula n empty) = eqFormula n empty := by
  intro n
  have hE : n.toEo = .Apply (.Apply (.Apply (.UOp .str_replace_re_all) emp) r.toEo) t.toEo := by
    rw [show n.toEo = _ from toEo_k3 (op := .str_replace_re_all) rfl _ _ _, show empty.toEo = emp from wordEo []]
  change termTy n.toEo ≠ .None at hn
  rw [hE] at hn
  obtain ⟨_, ht⟩ := replacementArgs true r t hn
  rw [eqFormula, hE, show empty.toEo = emp from wordEo [], eoApp2, __eo_prog_str_replace_re_all_eval.eq_1,
    flatEmpty, show __eo_is_str emp = .Boolean true from rfl, requires_self (by simp),
    __str_eval_replace_re_all_rec.eq_5 _ _ _ _ (by simp) (by simp) ht (by simp),
    eo_eq_self (by simp), eo_ite_true]
  rfl

private theorem eval {rule : Rule} {n m : Node} (h : rhs? rule n = some m) (hn : n.smtType ≠ .None) :
    __eo_cmd_step_proven CState.nil rule.ruleId.toCpc (.cons (eqFormula n m) .nil) .nil = eqFormula n m := by
  unfold rhs? at h
  split at h
  · rename_i k w r t
    split at h
    next hk =>
      have he := beq_iff_eq.mp hk
      subst k
      cases rule
      · cases t with
        | const c =>
          cases c <;> try cases h
          rename_i i
          exact evalIndex w r i h
        | _ => cases h
      · cases w with
        | nil =>
          cases hb : ReNullable.nullable? r with
          | none => simp [hb] at h
          | some b =>
            change (ReNullable.nullable? r).map (fun b => if b then replacement t else empty) = some m at h
            rw [hb] at h
            obtain rfl := Option.some.inj h
            exact evalReplace r t b hb hn
        | cons c cs => cases h
      · cases w with
        | nil => cases h; exact evalReplaceAll r t hn
        | cons c cs => cases h
    next => cases h
  · cases h

theorem provesEq [LogosFacts] {rule : Rule} {n m : Node} (h : Ok rule n m) : ProvesEq (cmds rule n m) n m := by
  obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound ht
  have hn : n.smtType ≠ .None := by
    have he := hb
    rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at he
    exact he.1
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩ (hr := by cases rule <;> rfl))
    (eval (beq_iff_eq.mp hs) hn) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReEvalBoundary
