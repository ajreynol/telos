import TelosProofs.Core.Theory.Booleans.AciNorm
import TelosProofs.Core.Template

open Eo Smtm

namespace Telos.DeMorgan

open Node Template

private theorem isOp (conj : Bool) : AciProof.IsOp (op conj) conj := by
  cases conj
  · exact AciProof.isOp_or
  · exact AciProof.isOp_and

private theorem toEo_chain (conj : Bool) (a b : Node) (cs : List Node) :
    (mkNode (kind conj) ⟨a :: b :: cs⟩).toEo = tail conj (a :: b :: cs) := by
  apply AciProof.toEo_chain_const (cs := ⟨a :: b :: cs⟩)
  · cases conj <;> rfl
  · simp

private theorem singleton (conj : Bool) (b : Node) (cs : List Node) :
    __eo_list_singleton_elim (.UOp (op conj)) (tail conj (b :: cs)) = (rest conj b cs).toEo := by
  rw [__eo_list_singleton_elim,
    show __eo_is_list (.UOp (op conj)) (tail conj (b :: cs)) = .Boolean true from
      AciProof.is_list (isOp conj).list ((b :: cs).map Node.toEo),
    AciProof.requires_true]
  cases cs with
  | nil =>
    change __eo_ite (__eo_is_list_nil (.UOp (op conj)) (.Boolean conj)) b.toEo _ = b.toEo
    rw [(isOp conj).isNil, AciProof.eo_ite_true]
  | cons c cs =>
    change __eo_ite (__eo_is_list_nil (.UOp (op conj))
      (.Apply (.Apply (.UOp (op conj)) c.toEo) (tail conj cs))) b.toEo _ = _
    rw [(isOp conj).notNil, AciProof.eo_ite_false]
    exact (toEo_chain conj b c cs).symm

private theorem ty_op (conj : Bool) {x y : Term} (hx : termTy x = .Bool) (hy : termTy y = .Bool) :
    termTy (eoApp2 (op conj) x y) = .Bool := by
  have hop : op conj = .and ∨ op conj = .or := by cases conj <;> decide
  unfold eoApp2
  rw [AciProof.ty_op hop, hx, hy]
  rfl

private theorem ty_tail (conj : Bool) {cs : List Node} (h : ∀ x ∈ cs, x.smtType = .Bool) :
    termTy (tail conj cs) = .Bool := by
  induction cs with
  | nil => exact termTy_boolean conj
  | cons c cs ih =>
    exact ty_op conj (h c (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem ty_not {t : Term} (h : termTy t = .Bool) : termTy (eoApp1 .not t) = .Bool := by
  unfold eoApp1
  rw [termTy_not, h]
  rfl

theorem provesEq [LogosFacts] {conj : Bool} {a b : Node} {cs : List Node} {n m : Node}
    (h : Ok conj a b cs n m) : ProvesEq (cmds conj a b cs) n m := by
  obtain ⟨rfl, rfl, hs⟩ := h
  have hs' : ∀ x ∈ a :: b :: cs, x.smtType = .Bool := by
    change allCheckedBool _ = true at hs
    rw [allCheckedBool_eq, List.all_eq_true] at hs
    exact fun x hx => checkedBool_sound (hs x hx)
  have ha := hs' a (by simp)
  have hb := hs' b (by simp)
  have hc : termTy (tail conj cs) = .Bool := ty_tail conj fun x hx => hs' x (by simp [hx])
  have hrest : (rest conj b cs).smtType = .Bool := by
    cases cs with
    | nil => exact hb
    | cons c cs =>
      change termTy (mkNode (kind conj) ⟨b :: c :: cs⟩).toEo = _
      rw [toEo_chain]
      exact ty_tail conj fun x hx => hs' x (List.mem_cons_of_mem _ hx)
  have haS := toEo_ne_stuck (a := a) (by rw [smtTypeF_eq, ha]; simp)
  have hbS := toEo_ne_stuck (a := b) (by rw [smtTypeF_eq, hb]; simp)
  have hrS := toEo_ne_stuck (a := rest conj b cs) (by rw [smtTypeF_eq, hrest]; simp)
  have hcS : tail conj cs ≠ .Stuck := AciProof.chain_ne (isOp conj).list (cs.map Node.toEo)
  have hl : (lhs conj a b cs).toEo = eoApp1 .not (tail conj (a :: b :: cs)) := by
    rw [lhs, toEo_not, toEo_chain]
    rfl
  have hr : (rhs conj a b cs).toEo = eoApp2 (op (!conj)) (eoApp1 .not a.toEo)
      (eoApp2 (op (!conj)) (eoApp1 .not (rest conj b cs).toEo) (.Boolean (!conj))) := by
    rw [rhs, toEo_chain, tail, List.map_cons, List.map_cons, toEo_not, toEo_not]
    rfl
  have hlT : (lhs conj a b cs).smtType = .Bool := by
    change termTy (lhs conj a b cs).toEo = _
    rw [hl]
    exact ty_not (ty_tail conj hs')
  have hrT : (rhs conj a b cs).smtType = .Bool := by
    change termTy (rhs conj a b cs).toEo = _
    rw [hr]
    exact ty_op _ (ty_not ha) (ty_op _ (ty_not hrest) (termTy_boolean _))
  have hty : __smtx_typeof (__eo_to_smt (eqFormula (lhs conj a b cs) (rhs conj a b cs))) = .Bool := by
    rw [typeof_eqFormula, hlT, hrT]
    rfl
  have tr (t : Term) (ht : termTy t = .Bool) : eoHasSmtTranslation t := by
    change termTy t ≠ .None
    rw [ht]
    simp
  unfold cmds
  refine provesEq_one ?_ ?_ hty
  · cases conj <;> exact cmdTranslationOk_of_args ⟨tr _ ha, tr _ hb, tr _ hc, trivial⟩
  · cases conj <;>
      first
      | change __eo_prog_bool_or_de_morgan a.toEo b.toEo (tail false cs) = _
        rw [__eo_prog_bool_or_de_morgan, show __eo_list_singleton_elim (.UOp .or)
          (.Apply (.Apply (.UOp .or) b.toEo) (tail false cs)) = (rest false b cs).toEo from
            singleton false b cs] <;> try assumption
      | change __eo_prog_bool_and_de_morgan a.toEo b.toEo (tail true cs) = _
        rw [__eo_prog_bool_and_de_morgan, show __eo_list_singleton_elim (.UOp .and)
          (.Apply (.Apply (.UOp .and) b.toEo) (tail true cs)) = (rest true b cs).toEo from
            singleton true b cs] <;> try assumption
    all_goals
      rw [eqFormula, hl, hr]
      simp (disch := solve | exact hrS | simp) only [AciProof.mk_apply]
      rfl

end Telos.DeMorgan

namespace Telos.BoolList

open Node Template DeMorgan

private theorem tail_ne (c : Bool) (xs : List Node) : tail c xs ≠ .Stuck :=
  AciProof.chain_ne (isOp c).list (xs.map Node.toEo)

private theorem append_tail (c : Bool) (xs ys : List Node) :
    __eo_list_concat (.UOp (op c)) (tail c xs) (tail c ys) = tail c (xs ++ ys) := by
  let h := (isOp c).list
  unfold tail
  change __eo_list_concat (.UOp (op c)) (AciProof.chain _ _ _) (AciProof.chain _ _ _) = _
  rw [__eo_list_concat, AciProof.get_nil h, AciProof.get_nil h, AciProof.eo_eq h.ne h.ne,
    decide_eq_true rfl, AciProof.requires_true, AciProof.concat_rec h, List.map_append]
  rfl

private theorem pair (c : Bool) (pre : List Node) (x : Node) (mid : List Node) (y : Node)
    (post : List Node) :
    __eo_mk_apply (__eo_mk_apply (.UOp .eq) (__eo_list_concat (.UOp (op c)) (tail c pre)
      (__eo_mk_apply (.Apply (.UOp (op c)) x.toEo)
        (__eo_list_concat (.UOp (op c)) (tail c mid)
          (.Apply (.Apply (.UOp (op c)) y.toEo) (tail c post)))))) (.Boolean (!c)) =
      eqFormula (mkNode (kind c) ⟨pre ++ x :: (mid ++ y :: post)⟩) (.const (.boolean (!c))) := by
  have h : (mkNode (kind c) ⟨pre ++ x :: (mid ++ y :: post)⟩).toEo =
      tail c (pre ++ x :: (mid ++ y :: post)) := by
    apply AciProof.toEo_chain_const (cs := ⟨pre ++ x :: (mid ++ y :: post)⟩)
    · cases c <;> rfl
    · simp; omega
  change __eo_mk_apply (__eo_mk_apply _ (__eo_list_concat _ _
    (__eo_mk_apply _ (__eo_list_concat _ _ (tail c (y :: post)))))) _ = _
  rw [append_tail, AciProof.mk_apply (by simp) (tail_ne _ _)]
  change __eo_mk_apply (__eo_mk_apply _ (__eo_list_concat _ _
    (tail c (x :: (mid ++ y :: post))))) _ = _
  rw [append_tail, AciProof.mk_apply (by simp) (tail_ne _ _),
    AciProof.mk_apply (by simp) (by simp), eqFormula, h]
  rw [Node.toEo]
  rfl

private theorem tr (t : Term) (ht : termTy t = .Bool) : eoHasSmtTranslation t := by
  change termTy t ≠ .None
  rw [ht]
  simp

theorem provesEq [LogosFacts] {c : BoolList} {n m : Node}
    (h : c.Ok n m) : ProvesEq c.cmds n m := by
  obtain ⟨rfl, rfl, hs, ht⟩ := h
  rw [allCheckedBool_eq, List.all_eq_true] at hs
  have hs : ∀ x ∈ c.args, x.smtType = .Bool := fun x hx => checkedBool_sound (hs x hx)
  have ht := checkedBool_sound ht
  change termTy (eqNode c.lhs c.rhs).toEo = _ at ht
  rw [toEo_eq] at ht
  cases c with
  | complement c negFirst pre x mid post =>
    simp only [args, List.forall_mem_cons, List.forall_mem_append] at hs
    obtain ⟨hx, ⟨hp, hm⟩, hq⟩ := hs
    have hxS := toEo_ne_stuck (a := x) (by rw [smtTypeF_eq, hx]; simp)
    have hpS := tail_ne c pre
    have hmS := tail_ne c mid
    have hqS := tail_ne c post
    rw [cmds]
    refine provesEq_one ?_ ?_ ht
    · exact cmdTranslationOk_of_args ⟨tr _ (ty_tail c hp), tr _ hx,
        tr _ (ty_tail c hm), tr _ (ty_tail c hq), trivial⟩ (by cases c <;> cases negFirst <;> rfl)
    · cases c <;> cases negFirst
      · change __eo_prog_bool_or_taut (tail false pre) x.toEo (tail false mid) (tail false post) = _
        rw [__eo_prog_bool_or_taut] <;> try assumption
        rw [← toEo_not]
        exact pair false pre x mid (notNode x) post
      · change __eo_prog_bool_or_taut2 (tail false pre) x.toEo (tail false mid) (tail false post) = _
        rw [__eo_prog_bool_or_taut2] <;> try assumption
        rw [← toEo_not]
        exact pair false pre (notNode x) mid x post
      · change __eo_prog_bool_and_conf (tail true pre) x.toEo (tail true mid) (tail true post) = _
        rw [__eo_prog_bool_and_conf] <;> try assumption
        rw [← toEo_not]
        exact pair true pre x mid (notNode x) post
      · change __eo_prog_bool_and_conf2 (tail true pre) x.toEo (tail true mid) (tail true post) = _
        rw [__eo_prog_bool_and_conf2] <;> try assumption
        rw [← toEo_not]
        exact pair true pre (notNode x) mid x post
  | distrib a b cs d ds =>
    simp only [args, List.forall_mem_cons, List.forall_mem_append] at hs
    obtain ⟨ha, hb, hd, hc, he⟩ := hs
    have haS := toEo_ne_stuck (a := a) (by rw [smtTypeF_eq, ha]; simp)
    have hbS := toEo_ne_stuck (a := b) (by rw [smtTypeF_eq, hb]; simp)
    have hdS := toEo_ne_stuck (a := d) (by rw [smtTypeF_eq, hd]; simp)
    have hcS := tail_ne true cs
    have heS := tail_ne false ds
    have hrS : (rest true b cs).toEo ≠ .Stuck := by
      cases cs with
      | nil => exact hbS
      | cons x xs =>
        change (mkNode (kind true) ⟨b :: x :: xs⟩).toEo ≠ _
        rw [toEo_chain]
        exact tail_ne _ _
    rw [cmds]
    refine provesEq_one ?_ ?_ ht
    · exact cmdTranslationOk_of_args ⟨tr _ ha, tr _ hb, tr _ (ty_tail true hc), tr _ hd,
        tr _ (ty_tail false he), trivial⟩
    · change __eo_prog_bool_or_and_distrib a.toEo b.toEo (tail true cs) d.toEo (tail false ds) = _
      rw [__eo_prog_bool_or_and_distrib, show __eo_list_singleton_elim (.UOp .and)
        (.Apply (.Apply (.UOp .and) b.toEo) (tail true cs)) = (rest true b cs).toEo from
          singleton true b cs] <;> try assumption
      have cons (c : Bool) (x : Node) (xs : List Node) :
          tail c (x :: xs) = eoApp2 (op c) x.toEo (tail c xs) := rfl
      rw [eqFormula, lhs, rhs]
      simp only [← show kind true = Kind.AND from rfl, ← show kind false = Kind.OR from rfl,
        toEo_chain, cons, eoApp2]
      simp (disch := solve | exact hrS | simp) only [AciProof.mk_apply]
      rfl

end Telos.BoolList
