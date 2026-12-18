import TelosProofs.Core.Theory.Strings.LenConcat
import TelosProofs.Core.Theory.Strings.ConcatEq
import TelosProofs.Core.Congruence

/-! The list arguments reconstructed at proof output give the same equations
as the node rewrites, including when CPC removes a singleton list. -/

open Eo Smtm SmtEval

namespace Telos

open Node Template AciProof

namespace ReSplit

private def op (inter : Bool) : UserOp := if inter then .re_inter else .re_union
private def unit (inter : Bool) : Term := .UOp (if inter then .re_all else .re_none)

private theorem listOp (i : Bool) : ListOp (op i) (unit i) := by
  cases i <;> exact ⟨rfl, fun _ _ _ => rfl, by simp [unit], by simp [unit]⟩

private def tail (i : Bool) (xs : List Node) := chain (op i) (unit i) (xs.map Node.toEo)

private theorem tail_type (i : Bool) {xs : List Node} (h : ∀ x ∈ xs, x.smtType = .RegLan) :
    termTy (tail i xs) = .RegLan := by
  induction xs with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    change termTy (.Apply (.Apply (.UOp (op i)) x.toEo) (tail i xs)) = _
    cases i
    · rw [show op false = .re_union from rfl, termTy_re_union, termTy_toEo, h x (by simp), ht]
      rfl
    · rw [show op true = .re_inter from rfl, termTy_re_inter, termTy_toEo, h x (by simp), ht]
      rfl

private theorem toEo_op (i : Bool) (a b : Node) (cs : List Node) :
    (mkNode (kind i) ⟨a :: b :: cs⟩).toEo = tail i (a :: b :: cs) := by
  apply toEo_chain_const (cs := ⟨a :: b :: cs⟩)
  · cases i <;> rfl
  · simp

private theorem singleton (i : Bool) (b : Node) (cs : List Node) :
    __eo_list_singleton_elim (.UOp (op i))
      (.Apply (.Apply (.UOp (op i)) b.toEo) (tail i cs)) = (combine i b cs).toEo := by
  have hrest : (combine i b cs).toEo = form (op i) (unit i) ((b :: cs).map Node.toEo) := by
    cases cs with
    | nil => rfl
    | cons c cs => exact toEo_op i b c cs
  rw [hrest]
  exact singleton_elim (listOp i) ((b :: cs).map Node.toEo)

private theorem combine_type (i : Bool) {b : Node} {cs : List Node}
    (h : ∀ x ∈ b :: cs, x.smtType = .RegLan) : termTy (combine i b cs).toEo = .RegLan := by
  cases cs with
  | nil => exact h b (by simp)
  | cons c cs =>
    rw [show combine i b (c :: cs) = mkNode (kind i) ⟨b :: c :: cs⟩ from rfl, toEo_op]
    exact tail_type i h

private theorem memEo (s r : Node) :
    (ReSigma.membership s r).toEo = eoApp2 .str_in_re s.toEo r.toEo :=
  toEo_spine2 rfl _ _

theorem provesEq [LogosFacts] {i : Bool} {s a b : Node} {cs : List Node} {n m : Node}
    (h : Ok i s a b cs n m) : ProvesEq (StaticProc.cmds (.reSplit i s a b cs) n m) n m := by
  obtain ⟨rfl, rfl, hs, hr⟩ := h
  simp only [smtTypeF_eq] at hs hr
  have ha := hr a (by simp)
  have hb := hr b (by simp)
  have ht := tail_type i (xs := cs) fun x hx => hr x (by simp [hx])
  let rest := combine i b cs
  have hsingle := singleton i b cs
  have hrt : termTy rest.toEo = .RegLan :=
    combine_type i fun x hx => hr x (List.mem_cons_of_mem _ hx)
  have hl : (lhs i s a b cs).toEo = eoApp2 .str_in_re s.toEo (tail i (a :: b :: cs)) := by
    rw [lhs, memEo, toEo_op]
  have hm : (rhs i s a b cs).toEo = eoApp2 (DeMorgan.op i) (eoApp2 .str_in_re s.toEo a.toEo)
      (eoApp2 (DeMorgan.op i) (eoApp2 .str_in_re s.toEo rest.toEo) (.Boolean i)) := by
    have he := toEo_chain_const (k := if i then .AND else .OR) (op := DeMorgan.op i)
      (e := .Boolean i) (by cases i <;> rfl)
      (cs := #[ReSigma.membership s a, ReSigma.membership s rest]) (by simp)
    rw [rhs, mkNode, he]
    change chain _ _ [(ReSigma.membership s a).toEo, (ReSigma.membership s rest).toEo] = _
    rw [memEo, memEo]
    rfl
  have hty : termTy (eqFormula (lhs i s a b cs) (rhs i s a b cs)) = .Bool := by
    have ho : DeMorgan.op i = .and ∨ DeMorgan.op i = .or := by cases i <;> decide
    rw [eqFormula, hl, hm]
    simp only [eoApp2, termTy_eq, ty_op ho, termTy_str_in_re, termTy_boolean,
      tail_type i hr, hrt, termTy_toEo, hs, ha]
    rfl
  have hsS := toEo_ne_stuck (a := s) (by simp [smtTypeF_eq, hs])
  have haS := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hbS := toEo_ne_stuck (a := b) (by simp [smtTypeF_eq, hb])
  have htS : tail i cs ≠ .Stuck := chain_ne (listOp i) _
  have hrS : rest.toEo ≠ .Stuck := ne_of_ty (by rw [hrt]; simp)
  rw [StaticProc.cmds]
  refine provesEq_one ?_ ?_ hty
  · exact cmdTranslationOk_of_args ⟨show s.WellTyped by simp [WellTyped, hs],
      show a.WellTyped by simp [WellTyped, ha], show b.WellTyped by simp [WellTyped, hb],
      show termTy (tail i cs) ≠ .None by rw [ht]; simp, trivial⟩ (by cases i <;> rfl)
  · rw [eqFormula, hl, hm]
    cases i
    · change __eo_prog_str_in_re_union_elim s.toEo a.toEo b.toEo (tail false cs) = _
      rw [__eo_prog_str_in_re_union_elim.eq_5 _ _ _ _ hsS haS hbS htS]
      rw [show op false = .re_union from rfl] at hsingle
      rw [hsingle, mk_apply (by simp) hrS]
      rfl
    · change __eo_prog_str_in_re_inter_elim s.toEo a.toEo b.toEo (tail true cs) = _
      rw [__eo_prog_str_in_re_inter_elim.eq_5 _ _ _ _ hsS haS hbS htS]
      rw [show op true = .re_inter from rfl] at hsingle
      rw [hsingle, mk_apply (by simp) hrS]
      rfl

end ReSplit

namespace ReConstElim

open ReSplit (op tail listOp tail_type combine_type toEo_op memEo)

private theorem types {c : ReConstElim} (h : c.check = true) :
    c.str.smtType = .Seq .Char ∧ ∀ r ∈ c.regex :: c.rest, r.smtType = .RegLan := by
  simpa only [check, decide_eq_true_eq, smtTypeF_eq] using h

private theorem bool_toEo (b : Bool) : (Node.const (.boolean b)).toEo = .Boolean b := by
  rw [Node.toEo]; rfl

private theorem literal_toEo (c : ReConstElim) :
    c.literal.toEo = .Apply (.UOp .str_to_re) c.str.toEo := toEo_spine1 rfl _

private theorem literal_type {c : ReConstElim} (h : c.check = true) : c.literal.smtType = .RegLan := by
  rw [← termTy_toEo, literal_toEo, termTy_str_to_re, termTy_toEo, (types h).1]
  rfl

private theorem lhs_type {c : ReConstElim} (h : c.check = true) : c.lhs.smtType = .RegLan := by
  rw [← termTy_toEo, lhs, toEo_op]
  exact tail_type _ (List.forall_mem_cons.mpr ⟨literal_type h, (types h).2⟩)

theorem premise_wellTyped {c : ReConstElim} (h : c.check = true) : c.premise.WellTyped := by
  obtain ⟨hs, hr⟩ := types h
  show termTy c.premise.toEo ≠ .None
  rw [premise, memEo, eoApp2, termTy_str_in_re, termTy_toEo, termTy_toEo, hs]
  cases c.rule with
  | remove _ => rw [hr c.regex (by simp)]; exact show SmtType.Bool ≠ .None by simp
  | whole _ => rw [lhs_type h]; exact show SmtType.Bool ≠ .None by simp

private theorem none_toEo : (mkNode .REGEXP_NONE #[]).toEo = .UOp .re_none := by
  rw [mkNode, Node.toEo_app]; rfl

private theorem rhs_type {c : ReConstElim} (h : c.check = true) : termTy c.rhs.toEo = .RegLan := by
  have hr := (types h).2
  rw [rhs]
  cases c.rule with
  | remove i =>
    apply combine_type
    exact List.forall_mem_cons.mpr ⟨by split; exact literal_type h; exact hr _ (by simp),
      fun x hx => hr x (List.mem_cons_of_mem _ hx)⟩
  | whole member =>
    cases member
    · change termTy (mkNode .REGEXP_NONE #[]).toEo = _
      rw [none_toEo]; rfl
    · exact literal_type h

private def cpc : Rule → CRule
  | .remove i => if i then .re_inter_const_elim else .re_union_const_elim
  | .whole member => if member then .re_inter_cstring else .re_inter_cstring_neg

private def args (c : ReConstElim) := argListT [c.regex.toEo, tail c.inter c.rest, c.str.toEo]

private theorem remove_step {c : ReConstElim} (h : c.check = true) {i : Bool}
    (he : c.rule = .remove i) :
    __eo_cmd_step_proven (provenState [eqFormula c.premise c.value]) (cpc c.rule) c.args (idxList 1) =
      eqFormula c.lhs c.rhs := by
  obtain ⟨hs, hr⟩ := types h
  have hsS := toEo_ne_stuck (a := c.str) (by simp [smtTypeF_eq, hs])
  have hrS := toEo_ne_stuck (a := c.regex) (by simp [smtTypeF_eq, hr c.regex (by simp)])
  have htS : tail i c.rest ≠ .Stuck := chain_ne (listOp _) _
  have hmS : c.rhs.toEo ≠ .Stuck := ne_of_ty (by rw [rhs_type h]; simp)
  have hsingle : __eo_list_singleton_elim (.UOp (op i))
      (.Apply (.Apply (.UOp (op i)) (if i then c.literal else c.regex).toEo)
        (tail i c.rest)) = c.rhs.toEo := by
    rw [rhs, he]
    exact ReSplit.singleton _ _ _
  have hpE : eqFormula c.premise c.value =
      eoApp2 .eq (eoApp2 .str_in_re c.str.toEo c.regex.toEo) (.Boolean true) := by
    simp only [eqFormula, premise, value, he, memEo, mkTrue, bool_toEo]
  have hmatch : __eo_and (__eo_eq c.str.toEo c.str.toEo) (__eo_eq c.regex.toEo c.regex.toEo) =
      .Boolean true := by
    rw [eo_eq hsS hsS, eo_eq hrS hrS, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have hi : c.inter = i := by rw [inter, he]
  rw [hpE, args, eqFormula, lhs, toEo_op, hi, he]
  cases i
  · rw [show op false = .re_union from rfl, ite_eq_right (by decide : false ≠ true)] at hsingle
    change __eo_prog_re_union_const_elim c.regex.toEo (tail false c.rest) c.str.toEo
      (Proof.pf (eoApp2 .eq (eoApp2 .str_in_re c.str.toEo c.regex.toEo) (.Boolean true))) = _
    rw [eoApp2, eoApp2, __eo_prog_re_union_const_elim.eq_4 _ _ _ _ _ hrS htS hsS,
      hmatch, requires_true, hsingle, mk_apply (by simp) hmS, ← literal_toEo]
    rfl
  · rw [show op true = .re_inter from rfl, ite_eq_left rfl] at hsingle
    change __eo_prog_re_inter_const_elim c.regex.toEo (tail true c.rest) c.str.toEo
      (Proof.pf (eoApp2 .eq (eoApp2 .str_in_re c.str.toEo c.regex.toEo) (.Boolean true))) = _
    rw [eoApp2, eoApp2, __eo_prog_re_inter_const_elim.eq_4 _ _ _ _ _ hrS htS hsS,
      hmatch, requires_true, ← literal_toEo, hsingle, mk_apply (by simp) hmS]
    rfl

private theorem whole_step {c : ReConstElim} (h : c.check = true) {b : Bool}
    (he : c.rule = .whole b) :
    __eo_cmd_step_proven (provenState [eqFormula c.premise c.value]) (cpc c.rule) c.args (idxList 1) =
      eqFormula c.lhs c.rhs := by
  obtain ⟨hs, hr⟩ := types h
  have hsS := toEo_ne_stuck (a := c.str) (by simp [smtTypeF_eq, hs])
  have hrS := toEo_ne_stuck (a := c.regex) (by simp [smtTypeF_eq, hr c.regex (by simp)])
  have htS : tail true c.rest ≠ .Stuck := chain_ne (listOp _) _
  have hi : c.inter = true := by rw [inter, he]
  have hl : c.lhs.toEo = eoApp2 .re_inter (.Apply (.UOp .str_to_re) c.str.toEo)
      (eoApp2 .re_inter c.regex.toEo (tail true c.rest)) := by
    rw [lhs, toEo_op, hi, ← literal_toEo]
    rfl
  have hpE : eqFormula c.premise c.value =
      eoApp2 .eq (eoApp2 .str_in_re c.str.toEo c.lhs.toEo) (.Boolean b) := by
    simp only [eqFormula, premise, value, he, memEo, bool_toEo]
  have hmatch : __eo_and (__eo_and (__eo_and (__eo_eq c.str.toEo c.str.toEo)
      (__eo_eq c.str.toEo c.str.toEo)) (__eo_eq c.regex.toEo c.regex.toEo))
      (__eo_eq (tail true c.rest) (tail true c.rest)) = .Boolean true := by
    rw [eo_eq hsS hsS, eo_eq hrS hrS, eo_eq htS htS, decide_eq_true rfl, decide_eq_true rfl,
      decide_eq_true rfl]
    rfl
  have first (p : Term) : __eo_state_proven_nth (provenState [p]) (Int.ofNat 0) = p := rfl
  rw [hpE, args, eqFormula, hl, hi, he, rhs, he]
  cases b
  · change __eo_prog_re_inter_cstring_neg c.regex.toEo (tail true c.rest) c.str.toEo (Proof.pf _) =
      eoApp2 .eq _ (mkNode .REGEXP_NONE #[]).toEo
    simp only [first, eoApp2, none_toEo]
    rw [__eo_prog_re_inter_cstring_neg.eq_4 _ _ _ _ _ _ _ hrS htS hsS, hmatch, requires_true]
  · change __eo_prog_re_inter_cstring c.regex.toEo (tail true c.rest) c.str.toEo (Proof.pf _) =
      eoApp2 .eq _ c.literal.toEo
    simp only [first, eoApp2, literal_toEo]
    rw [__eo_prog_re_inter_cstring.eq_4 _ _ _ _ _ _ _ hrS htS hsS, hmatch, requires_true]

theorem equiv [LogosFacts] {c : ReConstElim} (h : c.check = true) (hp : c.premise.Equiv c.value) :
    c.lhs.Equiv c.rhs := by
  obtain ⟨hs, hr⟩ := types h
  have ht := tail_type c.inter (xs := c.rest) fun x hx => hr x (by simp [hx])
  have hbool : HasBoolType (eqFormula c.lhs c.rhs) := by
    rw [HasBoolType, typeof_eqFormula, lhs_type h, ← termTy_toEo, rhs_type h]
    rfl
  let ps := [eqFormula c.premise c.value]
  have htrans : cmdTranslationOk (.step (cpc c.rule) c.args (idxList 1)) :=
    cmdTranslationOk_of_args ⟨show c.regex.WellTyped by simp [WellTyped, hr c.regex (by simp)],
      show termTy (tail c.inter c.rest) ≠ .None by rw [ht]; simp,
      show c.str.WellTyped by simp [WellTyped, hs], trivial⟩
      (by cases c.rule <;> simp only [cpc] <;> split <;> rfl)
  have hstep : __eo_cmd_step_proven (provenState ps) (cpc c.rule) c.args (idxList 1) =
      eqFormula c.lhs c.rhs := by
    match he : c.rule with
    | .remove i => exact he ▸ remove_step h he
    | .whole b => exact he ▸ whole_step h he
  have hvalid : ∀ p ∈ ps, Valid p := by
    intro p hmem
    rw [List.mem_singleton.mp hmem]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htrans (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

end ReConstElim

namespace ReSplit

private theorem append_tail (i : Bool) (xs ys : List Node) :
    __eo_list_concat (.UOp (op i)) (tail i xs) (tail i ys) = tail i (xs ++ ys) := by
  have h := listOp i
  unfold tail
  rw [__eo_list_concat, get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl,
    requires_true, concat_rec h, List.map_append]

private theorem tail_tr (i : Bool) {xs : List Node} (h : ∀ x ∈ xs, x.smtType = .RegLan) :
    eoHasSmtTranslation (tail i xs) := by
  show termTy _ ≠ .None
  rw [tail_type i h]; simp

private theorem tail_ne (i : Bool) (xs : List Node) : tail i xs ≠ .Stuck :=
  chain_ne (listOp i) _

end ReSplit

namespace ReStarUnion

open ReSplit (tail append_tail tail_ne tail_tr)

private theorem starEo (r : Node) : (ReSigma.star r).toEo = .Apply (.UOp .re_mult) r.toEo :=
  toEo_spine1 rfl _

private theorem charEo : ReSigma.allchar.toEo = .UOp .re_allchar := by
  change (Node.app (.kind .REGEXP_ALLCHAR) #[]).toEo = _
  rw [Node.toEo_app]; rfl

private theorem emptyEo : (special true).toEo = .Apply (.UOp .str_to_re) (.String []) := by
  have he : (special true).toEo = .Apply (.UOp .str_to_re) (Node.const (.string [])).toEo :=
    toEo_spine1 rfl _
  rw [he, Node.toEo]; rfl

private theorem unionEo {cs : List Node} (hn : cs ≠ []) :
    __eo_list_singleton_elim (.UOp .re_union) (tail false cs) = (union cs).toEo := by
  cases cs with
  | nil => contradiction
  | cons x xs => exact ReSplit.singleton false x xs

theorem provesEq [LogosFacts] {dropEmpty : Bool} {xs ys : List Node} {n m : Node}
    (h : Ok dropEmpty xs ys n m) :
    ProvesEq (StaticProc.cmds (.reStarUnion dropEmpty xs ys) n m) n m := by
  obtain ⟨rfl, rfl, hn, hargs, ht⟩ := h
  simp only [smtTypeF_eq] at hargs ht
  change termTy (eqNode (lhs dropEmpty xs ys) (rhs dropEmpty xs ys)).toEo = _ at ht
  rw [toEo_eq] at ht
  have he (x : Node) : (mkNode .REGEXP_UNION ⟨xs ++ x :: ys⟩).toEo = tail false (xs ++ x :: ys) := by
    apply toEo_chain_const (cs := ⟨xs ++ x :: ys⟩)
    · rfl
    · have hpos := List.length_pos_of_ne_nil hn
      simp at hpos ⊢
      omega
  have hcat (x : Node) : __eo_list_concat (.UOp .re_union) (tail false xs)
      (.Apply (.Apply (.UOp .re_union) x.toEo) (tail false ys)) = tail false (xs ++ x :: ys) :=
    append_tail false xs (x :: ys)
  obtain ⟨hx, hy⟩ := List.forall_mem_append.mp hargs
  rw [StaticProc.cmds]
  refine provesEq_one ?_ ?_ ht
  · exact cmdTranslationOk_of_args ⟨tail_tr false hx, tail_tr false hy, trivial⟩ (by cases dropEmpty <;> rfl)
  rw [eqFormula, lhs, rhs, starEo, he, starEo]
  cases dropEmpty
  · change __eo_prog_re_star_union_char (tail false xs) (tail false ys) = _
    rw [__eo_prog_re_star_union_char.eq_3 _ _ (tail_ne _ _) (tail_ne _ _), ← charEo,
      hcat, mk_apply (by simp) (tail_ne _ _)]
    rfl
  · have hu : (union (xs ++ ys)).toEo ≠ .Stuck := by
      generalize xs ++ ys = cs at hn hargs ⊢
      cases cs with
      | nil => contradiction
      | cons x xs => exact ne_of_ty (by rw [union, ReSplit.combine_type false hargs]; simp)
    have hr : __eo_list_concat (.UOp .re_union) (tail false xs) (tail false ys) =
        tail false (xs ++ ys) := append_tail false xs ys
    change __eo_prog_re_star_union_drop_emp (tail false xs) (tail false ys) = _
    rw [__eo_prog_re_star_union_drop_emp.eq_3 _ _ (tail_ne _ _) (tail_ne _ _),
      ← emptyEo, hcat, hr, unionEo hn]
    simp (disch := first | exact tail_ne _ _ | exact hu | simp) only [mk_apply]
    rfl

end ReStarUnion

namespace ReInterConflict

open ReSplit (tail append_tail tail_tr tail_ne)

private theorem types {c : ReInterConflict} (h : c.check = true) :
    c.s.smtType = .Seq .Char ∧ c.t.smtType = .Seq .Char ∧
    (∀ x ∈ c.before ++ c.middle ++ c.after, x.smtType = .RegLan) ∧
    (eqNode c.lhs rhs).smtType = .Bool := by
  simpa only [check, decide_eq_true_eq, smtTypeF_eq] using h

theorem premise_wellTyped {c : ReInterConflict} (h : c.check = true) : c.premise.WellTyped := by
  obtain ⟨hs, ht, _⟩ := types h
  show __smtx_typeof (__eo_to_smt c.premise.toEo) ≠ .None
  rw [premise, toEo_eq, typeof_eqFormula, hs, ht]
  exact show SmtType.Bool ≠ .None by simp

private theorem literalEo (s : Node) : (literal s).toEo = .Apply (.UOp .str_to_re) s.toEo :=
  toEo_spine1 rfl _

private theorem insert (xs : List Node) (s : Node) (ys : List Node) :
    __eo_list_concat (.UOp .re_inter) (tail true xs)
      (.Apply (.Apply (.UOp .re_inter) (literal s).toEo) (tail true ys)) =
    tail true (xs ++ literal s :: ys) := append_tail true xs (literal s :: ys)

theorem equiv [LogosFacts] {c : ReInterConflict} (h : c.check = true)
    (hp : c.premise.Equiv mkFalse) : c.lhs.Equiv rhs := by
  obtain ⟨hs, ht, hargs, hty⟩ := types h
  simp only [List.forall_mem_append] at hargs
  obtain ⟨⟨hx, hy⟩, hz⟩ := hargs
  have hsS := toEo_ne_stuck (a := c.s) (by simp [smtTypeF_eq, hs])
  have htS := toEo_ne_stuck (a := c.t) (by simp [smtTypeF_eq, ht])
  have he : c.lhs.toEo =
      tail true (c.before ++ literal c.s :: (c.middle ++ literal c.t :: c.after)) := by
    apply toEo_chain_const (cs := ⟨c.before ++ literal c.s :: (c.middle ++ literal c.t :: c.after)⟩)
    · rfl
    · simp; omega
  let args := argListT [tail true c.before, c.s.toEo, tail true c.middle, c.t.toEo, tail true c.after]
  let ps := [eqFormula c.premise mkFalse]
  have htrans : cmdTranslationOk (.step .re_inter_const_const_conflict args (idxList 1)) :=
    cmdTranslationOk_of_args ⟨tail_tr true hx, show c.s.WellTyped by simp [WellTyped, hs],
      tail_tr true hy, show c.t.WellTyped by simp [WellTyped, ht], tail_tr true hz, trivial⟩
  have hstep : __eo_cmd_step_proven (provenState ps) .re_inter_const_const_conflict args (idxList 1) =
      eqFormula c.lhs rhs := by
    show __eo_prog_re_inter_const_const_conflict (tail true c.before) c.s.toEo
      (tail true c.middle) c.t.toEo (tail true c.after) (.pf (eqFormula c.premise mkFalse)) = _
    have hf : mkFalse.toEo = .Boolean false := by rw [mkFalse, Node.toEo]; rfl
    simp only [premise, eqFormula, eoApp2, toEo_eq, hf, he, rhs, ReConstElim.none_toEo]
    rw [__eo_prog_re_inter_const_const_conflict.eq_6 _ _ _ _ _ _ _
      (tail_ne _ _) hsS (tail_ne _ _) htS (tail_ne _ _), eo_eq hsS hsS, eo_eq htS htS,
      decide_eq_true rfl, decide_eq_true rfl]
    change __eo_requires (.Boolean true) (.Boolean true) _ = _
    rw [requires_true, ← literalEo c.s, ← literalEo c.t, insert, mk_apply (by simp) (tail_ne _ _),
      insert, mk_apply (by simp) (tail_ne _ _)]
    rfl
  have hvalid : ∀ p ∈ ps, Valid p := by
    intro p hm
    rw [List.mem_singleton.mp hm]
    exact (Node.equiv_iff_termEquiv _ _).mp hp
  have hbool : HasBoolType (eqFormula c.lhs rhs) := by rw [← toEo_eq]; exact hty
  have hv := LogosFacts.step_sound _ _ _ _ hvalid htrans (by rw [hstep]; exact hbool)
  rw [hstep] at hv
  exact (Node.equiv_iff_termEquiv _ _).mpr hv

end ReInterConflict

theorem LenConcat.checkTyped_sound {a z : Node} {cs : List Node} (h : LenConcat.checkTyped a z cs = true) :
    ∃ E N, a.smtType = .Seq E ∧ ConcatEq.nilOf (.Seq E) = some N ∧ N.smtType = .Seq E ∧
      z.smtType = .Seq E ∧ ∀ x ∈ cs, x.smtType = .Seq E := by
  unfold LenConcat.checkTyped at h
  split at h
  next E he =>
    cases hn : ConcatEq.nilOf (.Seq E) with
    | none => simp [hn] at h
    | some N =>
      simp only [hn, Option.any_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.forall_mem_cons, smtTypeF_eq] at h
      exact ⟨E, N, (smtTypeF_eq _).symm.trans he, hn, h⟩
  next => contradiction

namespace RevConcat

open LenConcat

private theorem revEo (x : Node) : (rev x).toEo = .Apply (.UOp .str_rev) x.toEo :=
  toEo_spine1 rfl _

private theorem concatEo {a : Node} (cs : List Node) (z : Node) {E : SmtType} (ha : a.smtType = .Seq E) :
    (mkNode .STRING_CONCAT ⟨a :: (cs ++ [z])⟩).toEo = tail (a :: (cs ++ [z])) (.Seq E) := by
  cases cs <;> exact toEo_concat ha

private theorem appendLast (cs : List Node) (z : Node) (E : SmtType) :
    __eo_list_concat (.UOp .str_concat) (tail cs (.Seq E)) (tail [z] (.Seq E)) =
      tail (cs ++ [z]) (.Seq E) := by
  have h := seqListOp E
  unfold tail
  change __eo_list_concat _ (chain _ _ _) (chain _ _ _) = _
  rw [__eo_list_concat, get_nil h, get_nil h, eo_eq h.ne h.ne, decide_eq_true rfl,
    AciProof.requires_true, concat_rec h, List.map_append]
  rfl

theorem provesEq [LogosFacts] {a z n m : Node} {cs : List Node}
    (h : Ok a cs z n m) : ProvesEq (StaticProc.cmds (.revConcat a cs z) n m) n m := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨E, N, ha, hn, hN, hz, hc⟩ := LenConcat.checkTyped_sound h
  have F := ConcatEq.nilFacts hn hN
  have hnT : termTy (typedNilOfType .str_concat (.Seq E)) = .Seq E := by
    rw [← F.toEo, termTy_toEo, hN]
  have ht := tail_type_of_nil hnT hc
  have hp : (concatOf a cs).smtType = .Seq E := by
    cases cs with
    | nil => exact ha
    | cons b cs =>
      change termTy (Node.app (.kind .STRING_CONCAT) ⟨a :: b :: cs⟩).toEo = _
      rw [toEo_concat ha]
      exact tail_type_of_nil hnT (List.forall_mem_cons.mpr ⟨ha, hc⟩)
  have revTy {x : Node} (hx : x.smtType = .Seq E) : (rev x).smtType = .Seq E := by
    show termTy (rev x).toEo = _
    rw [revEo, termTy_str_rev, termTy_toEo, hx]
    rfl
  have hl : (lhs a cs z).toEo = .Apply (.UOp .str_rev) (tail (a :: (cs ++ [z])) (.Seq E)) := by
    rw [lhs, revEo, concatEo cs z ha]
  have hr : (rhs a cs z).toEo = tail [rev z, rev (concatOf a cs)] (.Seq E) :=
    toEo_concat (revTy hz)
  have hty : termTy (eqFormula (lhs a cs z) (rhs a cs z)) = .Bool := by
    have hlT := tail_type_of_nil (xs := a :: (cs ++ [z])) hnT
      (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_append.mpr ⟨hc, by simp [hz]⟩⟩)
    have hrT := tail_type_of_nil (xs := [rev z, rev (concatOf a cs)]) hnT
      (by simp [revTy hz, revTy hp])
    rw [eqFormula, eoApp2, hl, hr, termTy_eq, termTy_str_rev, hlT, hrT]
    simp [__smtx_typeof_seq_op_1, __smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq]
  have haS := toEo_ne_stuck (a := a) (by simp [smtTypeF_eq, ha])
  have hzS := toEo_ne_stuck (a := z) (by simp [smtTypeF_eq, hz])
  have hpS := toEo_ne_stuck (a := concatOf a cs) (by simp [smtTypeF_eq, hp])
  have hv : termTy (.Apply (.UOp .str_rev) z.toEo) = .Seq E := by
    rw [termTy_str_rev, termTy_toEo, hz]; rfl
  rw [StaticProc.cmds, smtTypeF_eq, ha]
  refine provesEq_one (cmdTranslationOk_of_args ⟨show a.WellTyped by simp [WellTyped, ha],
    show termTy (tail cs (.Seq E)) ≠ .None by rw [ht]; simp,
    show z.WellTyped by simp [WellTyped, hz], trivial⟩) ?_ hty
  change __eo_prog_seq_rev_concat a.toEo (tail cs (.Seq E)) z.toEo = _
  have hsingle : __eo_list_singleton_elim (.UOp .str_concat)
      (.Apply (.Apply (.UOp .str_concat) a.toEo) (tail cs (.Seq E))) = (concatOf a cs).toEo :=
    singleton ha
  rw [__eo_prog_seq_rev_concat.eq_4 _ _ _ haS (tail_ne _) hzS, F.nil _ ha, F.nil _ hv,
    hsingle, AciProof.mk_apply (by simp) F.list.ne, AciProof.mk_apply (by simp) hpS]
  have happ := appendLast cs z E
  change __eo_list_concat _ _ (.Apply (.Apply (.UOp .str_concat) z.toEo)
    (typedNilOfType .str_concat (.Seq E))) = _ at happ
  rw [happ, AciProof.mk_apply (by simp) (tail_ne _), eqFormula, hl, hr]
  simp (disch := solve | exact F.list.ne | simp) only [AciProof.mk_apply, tail, List.map_cons,
    List.map_nil, eoRightAssocNil, revEo, eoApp2]

end RevConcat

end Telos
