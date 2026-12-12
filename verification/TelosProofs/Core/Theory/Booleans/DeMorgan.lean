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
  have hs' : ∀ x ∈ a :: b :: cs, x.smtType = .Bool := fun x hx => by
    simpa only [smtTypeF_eq] using hs x hx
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
