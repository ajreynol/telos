import TelosProofs.Core.Node.CheckedTypeSound
import Telos.Core.Theory.Strings.ReReplaceAll
import TelosProofs.Core.Theory.Strings.ReSearch
import TelosProofs.Core.Theory.Strings.StrSplit

/-! The native replacement produces the same string pieces as the CPC program. -/

open Eo Smtm SmtEval

namespace Telos.ReReplaceAll

open Node Template AciProof ArithRedProof QuantBinderProof WordChain ReComposite ReSearch

private abbrev minusOne : Term := .Numeral (-1)
private abbrev piecesTerm (ps : List Node) : Term := AciProof.chain .str_concat empty (ps.map Node.toEo)

private theorem wordEo (w : List Nat) : (Node.const (.string w)).toEo = .String w := by
  rw [toEo, Const.toEo]

private theorem decrement (n : Nat) : __eo_add (.Numeral ((n + 1 : Nat) : Int)) minusOne = .Numeral n := by
  have h : (((n + 1 : Nat) : Int) + (-1 : Int)) = (n : Int) := by omega
  exact congrArg Term.Numeral h

private theorem acceptsPrefix {w : List Nat} {r : Regex} {b : Bool} (h : accepts? w (prefixPattern r) = some b) :
    __str_eval_str_in_re_rec (ofWord w)
      (eoApp2 .re_concat (encode r) (eoApp2 .re_concat (.UOp .re_all) (eoApp1 .str_to_re empty))) =
      .Boolean b := acceptsSound h

private theorem piecesSound {r : Regex} {t : Node} (ht : t.toEo ≠ .Stuck)
    {w acc : List Nat} {skip : Nat} {ps : List Node} (h : pieces? r t w acc skip = some ps) :
    __str_eval_replace_re_all_rec (ofWord w) (.String acc.reverse) (encode r) t.toEo (.Numeral skip) =
      piecesTerm ps := by
  induction w generalizing acc skip ps with
  | nil =>
    change __str_eval_replace_re_all_rec empty (.String acc.reverse) (encode r) t.toEo (.Numeral skip) = _
    rw [__str_eval_replace_re_all_rec.eq_5 _ _ _ _ (by simp) (encode_ne r) ht (by simp)]
    cases acc with
    | nil => cases h; rfl
    | cons c cs =>
      have hne : ([] : List Nat) ≠ (c :: cs).reverse := fun he => by
        have hn := List.reverse_eq_nil_iff.mp he.symm
        cases hn
      cases h
      rw [eo_eq (by simp) (by simp), decide_eq_false (fun he => hne (Term.String.inj he)), eo_ite_false]
      change _ = eoApp2 .str_concat (Node.const (.string (c :: cs).reverse)).toEo empty
      rw [wordEo]
      rfl
  | cons c cs ih =>
    cases skip with
    | succ k =>
      change __str_eval_replace_re_all_rec (eoApp2 .str_concat (.String [c]) (ofWord cs))
        (.String acc.reverse) (encode r) t.toEo (.Numeral ((k + 1 : Nat) : Int)) = _
      have hne : (.Numeral ((k + 1 : Nat) : Int) : Term) ≠ .Numeral 0 := by
        intro he
        have hn : ((k + 1 : Nat) : Int) = 0 := Term.Numeral.inj he
        omega
      rw [eoApp2, __str_eval_replace_re_all_rec.eq_7 _ _ _ _ _ _ (by simp) (encode_ne r) ht (by simp) hne,
        decrement]
      exact ih h
    | zero =>
      cases ha : accepts? (c :: cs) (prefixPattern r) with
      | none => simp [pieces?, ha] at h
      | some yes =>
        have hc := acceptsPrefix ha
        change __str_eval_str_in_re_rec (eoApp2 .str_concat (.String [c]) (ofWord cs)) _ = _ at hc
        simp only [eoApp2, eoApp1] at hc
        change __str_eval_replace_re_all_rec (eoApp2 .str_concat (.String [c]) (ofWord cs))
          (.String acc.reverse) (encode r) t.toEo (.Numeral 0) = _
        rw [eoApp2, __str_eval_replace_re_all_rec.eq_6 _ _ _ _ _ (by simp) (encode_ne r) ht, hc]
        cases yes
        · have hNext : pieces? r t cs (c :: acc) 0 = some ps := by simpa [pieces?, ha] using h
          rw [eo_ite_false, eo_eq_self (by simp), eo_ite_true]
          rw [show __eo_concat (.String acc.reverse) (.String [c]) = .String (c :: acc).reverse by
            simp [__eo_concat, native_str_concat, List.reverse_cons]]
          exact ih hNext
        · cases hm : prefixLength? (c :: cs) r 0 with
          | none => simp [pieces?, ha, hm] at h
          | some length =>
            cases length with
            | zero => simp [pieces?, ha, hm] at h
            | succ k =>
              cases hp : pieces? r t cs [] k with
              | none => simp [pieces?, ha, hm, hp] at h
              | some rest =>
                have he : Node.const (.string acc.reverse) :: t :: rest = ps := by
                  simpa [pieces?, ha, hm, hp] using h
                subst ps
                have hLen : __str_first_match_rec_smallest (eoApp2 .str_concat (.String [c]) (ofWord cs))
                    (encode r) (.Numeral 0) = .Numeral ((k + 1 : Nat) : Int) := prefixLengthSound hm
                unfold eoApp2 at hLen
                have hne : minusOne ≠ .Numeral ((k + 1 : Nat) : Int) := by
                  intro he
                  cases Term.Numeral.inj he
                have hRest : __str_eval_replace_re_all_rec (ofWord cs) (.String []) (encode r) t.toEo
                    (.Numeral k) = piecesTerm rest := ih hp
                rw [eo_ite_true, hLen, eo_eq (by simp) (by simp), decide_eq_false hne, eo_ite_false,
                  decrement, hRest, mk_apply (a := .Apply (.UOp .str_concat) t.toEo) (by simp) (chain_ne listOp _),
                  mk_apply (by simp) (by simp)]
                change _ = eoApp2 .str_concat (Node.const (.string acc.reverse)).toEo
                  (eoApp2 .str_concat t.toEo (piecesTerm rest))
                rw [wordEo]
                rfl

private theorem resultSound (ps : List Node) (ht : (result ps).smtType = .Seq .Char) :
    __eo_list_singleton_elim (.UOp .str_concat) (piecesTerm ps) = (result ps).toEo := by
  rw [__eo_list_singleton_elim, is_list listOp, requires_true]
  cases ps with
  | nil =>
    change empty = (Node.const (.string [])).toEo
    rw [wordEo]
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      change piecesTerm (a :: b :: rest) = (Node.app (.kind .STRING_CONCAT) (a :: b :: rest).toArray).toEo
      have hc := (toEo_chain (k := .STRING_CONCAT) (op := .str_concat) (nil := .typed) (e := empty)
        (R := fun x => termTy x = .Seq .Char) rfl
        (fun x hx => by rw [Nil.eval, typedNil_eq, hx]; rfl)
        (fun x y hx => by rw [termTy_str_concat] at hx; exact StrSplitProof.seq_op_2_char hx)
        (cs := (a :: b :: rest).toArray) (by simp) ht).1
      simpa [piecesTerm] using hc.symm

private theorem replacementTypes {a b c : Term}
    (h : termTy (.Apply (.Apply (.Apply (.UOp .str_replace_re_all) a) b) c) ≠ .None) :
    termTy (.Apply (.Apply (.Apply (.UOp .str_replace_re_all) a) b) c) = .Seq .Char ∧ c ≠ .Stuck := by
  rw [termTy_str_replace_re_all] at h ⊢
  constructor
  · cases hA : native_Teq (termTy a) (.Seq .Char) <;>
      cases hB : native_Teq (termTy b) .RegLan <;>
      cases hC : native_Teq (termTy c) (.Seq .Char) <;>
      simp_all [native_ite]
  · intro hc
    rw [hc, termTy_stuck] at h
    exact h (by simp [native_ite, native_Teq])

private theorem evalOnWord (w : List Nat) (r t : Node) {regex : Regex} {m : Node}
    (hr : decode? r = some regex) (h : rhs? ⟨w, regex, t⟩ = some m) :
    let n := mkNode .STRING_REPLACE_RE_ALL #[.const (.string w), r, t]
    n.smtType ≠ .None → n.smtType = m.smtType →
    __eo_prog_str_replace_re_all_eval (eqFormula n m) = eqFormula n m := by
  intro n hn he
  have hE : n.toEo = .Apply (.Apply (.Apply (.UOp .str_replace_re_all) (.String w)) (encode regex)) t.toEo := by
    rw [show n.toEo = _ from toEo_k3 (op := .str_replace_re_all) rfl _ _ _, wordEo, decodeEo hr]
  change termTy n.toEo ≠ .None at hn
  rw [hE] at hn
  obtain ⟨hc, ht⟩ := replacementTypes hn
  have hw : n.smtType = .Seq .Char := by
    change termTy n.toEo = _
    rw [hE, hc]
  have hm : m.smtType = .Seq .Char := he.symm.trans hw
  have hm' : m.toEo ≠ .Stuck := by
    intro hs
    change termTy m.toEo = _ at hm
    rw [hs, termTy_stuck] at hm
    cases hm
  unfold rhs? at h
  split at h
  next hl =>
    change (w.length : Int) < 4294967296 at hl
    change (pieces? (nonempty regex) t w [] 0).map result = some m at h
    cases hp : pieces? (nonempty regex) t w [] 0 with
    | none => simp [hp] at h
    | some ps =>
      have heM : result ps = m := by simpa [hp] using h
      have hP := piecesSound ht hp
      change __str_eval_replace_re_all_rec (ofWord w) empty
        (eoApp2 .re_inter (encode regex) (eoApp2 .re_inter (eoApp1 .re_comp (eoApp1 .str_to_re empty)) (.UOp .re_all)))
        t.toEo (.Numeral 0) = _ at hP
      simp only [eoApp1, eoApp2] at hP
      simp only [eqFormula, hE, eoApp2]
      rw [__eo_prog_str_replace_re_all_eval.eq_1, show __eo_is_str (.String w) = .Boolean true from rfl,
        requires_true, flatten w hl, hP, resultSound ps (heM ▸ hm), heM, requires_self hm']
  next => cases h

private theorem eval {n m : Node} (h : Ok n m) (hn : n.smtType ≠ .None) (he : n.smtType = m.smtType) :
    __eo_prog_str_replace_re_all_eval (eqFormula n m) = eqFormula n m := by
  obtain ⟨input, hi, h, _ht⟩ := h
  unfold input? at hi
  split at hi
  · rename_i w r t
    split at hi
    next => cases hi
    next =>
      cases hr : decode? r with
      | none => simp [hr] at hi
      | some regex =>
        have hI : (⟨w, regex, t⟩ : ReplaceInput) = input := by simpa [hr] using hi
        subst input
        exact evalOnWord w r t hr h hn he
  · cases hi

theorem provesEq [LogosFacts] {n m : Node} (h : Ok n m) : ProvesEq (ReEvalBoundary.cmds .replaceAll n m) n m := by
  have hb : HasBoolType (eqFormula n m) := by
    rw [← toEo_eq]
    exact checkedBool_sound h.choose_spec.2.2
  have ht := hb
  rw [HasBoolType, typeof_eqFormula, typeof_eq_eq_bool_iff] at ht
  refine provesEq_one (cmdTranslationOk_of_args ⟨?_, trivial⟩) (eval h ht.1 ht.2) hb
  rw [eoHasSmtTranslation, hb]; simp

end Telos.ReReplaceAll
