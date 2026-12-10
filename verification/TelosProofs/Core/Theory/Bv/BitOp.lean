import TelosProofs.Core.Theory.Bv.ExtractConcat
import Telos.Core.Theory.Bv.BitNorm

/-! The values of words, and of applications of the bitwise operators. -/

open Eo Smtm SmtEval

namespace Telos.BvEval

open ExtractConcat

/-- The value of a term of width `w`. -/
noncomputable def val (M : SmtModel) (w : Nat) (n : Node) : BitVec w :=
  match __smtx_model_eval M n.toSmt with
  | .Binary _ p => BitVec.ofInt w p
  | _ => 0

theorem val_eq {M : SmtModel} {w : Nat} {n : Node} {x : BitVec w}
    (h : __smtx_model_eval M n.toSmt = .Binary w x.toNat) : val M w n = x := by
  unfold val
  rw [h]
  exact ofInt_toNat x

theorem eval_val [LogosFacts] {M : SmtModel} (hM : model_wf M) {w : Nat} {n : Node}
    (h : width? n = some w) : __smtx_model_eval M n.toSmt = .Binary w (val M w n).toNat := by
  obtain ⟨x, hx⟩ := evalWord hM h
  rw [val_eq hx, hx]

theorem eval_notNode {M : SmtModel} {x : Node} {w : Nat} {a : BitVec w}
    (h : __smtx_model_eval M x.toSmt = .Binary w a.toNat) :
    __smtx_model_eval M (Node.app (.kind .BITVECTOR_NOT) #[x]).toSmt = .Binary w (~~~a).toNat := by
  have hto : (Node.app (.kind .BITVECTOR_NOT) #[x]).toSmt = .bvnot x.toSmt := by
    unfold Node.toSmt
    rw [Node.toEo_app]
    simp [Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
    rfl
  rw [hto, __smtx_model_eval.eq_def]
  simp only [h]
  exact evalBvNot a

end Telos.BvEval

namespace Telos.BitOp

open BvEval ExtractConcat

def userOp : BitOp → UserOp
  | .and => .bvand
  | .or => .bvor
  | .xor => .bvxor

theorem eval_comm (op : BitOp) (x y : BitVec w) : op.eval x y = op.eval y x := by
  cases op
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y

theorem eval_assoc (op : BitOp) (x y z : BitVec w) :
    op.eval (op.eval x y) z = op.eval x (op.eval y z) := by
  cases op
  · exact BitVec.and_assoc x y z
  · exact BitVec.or_assoc x y z
  · exact BitVec.xor_assoc x y z

theorem eval_unit (op : BitOp) (x : BitVec w) : op.eval x (op.unit w) = x := by
  cases op <;> simp [eval, unit]

theorem eval_extract (op : BitOp) (x y : BitVec w) (lo v : Nat) :
    op.eval (x.extractLsb' lo v) (y.extractLsb' lo v) = (op.eval x y).extractLsb' lo v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases op <;> simp [eval, hi]

/-- The value of `op` applied to the terms. -/
noncomputable def fold (op : BitOp) (M : SmtModel) (w : Nat) (cs : List Node) : BitVec w :=
  cs.foldr (fun c a => op.eval (val M w c) a) (op.unit w)

theorem fold_middle (op : BitOp) (M : SmtModel) (w : Nat) (c : Node) (cs : List Node) :
    ∀ bs : List Node, op.fold M w (bs ++ c :: cs) = op.eval (val M w c) (op.fold M w (bs ++ cs))
  | [] => rfl
  | b :: bs => by
    change op.eval (val M w b) (op.fold M w (bs ++ c :: cs)) =
      op.eval (val M w c) (op.eval (val M w b) (op.fold M w (bs ++ cs)))
    rw [fold_middle op M w c cs bs, ← eval_assoc, ← eval_assoc, eval_comm op (val M w b)]

private theorem eval_nil (op : BitOp) (M : SmtModel) (w : Nat) :
    __smtx_model_eval M (__eo_to_smt (typedNilOfType op.userOp (.BitVec w))) =
      .Binary w (op.unit w).toNat := by
  have hp := Nat.two_pow_pos w
  cases op <;> simp only [userOp, typedNilOfType, unit] <;>
    (change __smtx_model_eval M (SmtTerm.Binary _ _) = _) <;> rw [evalBin]
  · rw [BitVec.toNat_allOnes, Nat.cast_sub hp]
    simp
  all_goals simp

private theorem eval_chain (op : BitOp) {M : SmtModel} {w : Nat} :
    ∀ {cs : List Node}, (∀ c ∈ cs, __smtx_model_eval M c.toSmt = .Binary w (val M w c).toNat) →
    __smtx_model_eval M (__eo_to_smt (eoRightAssocNil op.userOp
      (typedNilOfType op.userOp (.BitVec w)) (cs.map Node.toEo))) = .Binary w (op.fold M w cs).toNat
  | [], _ => eval_nil op M w
  | c :: cs, h => by
    have hc := h c (by simp)
    have hcs := eval_chain op (cs := cs) fun d hd => h d (List.mem_cons_of_mem _ hd)
    cases op
    · change __smtx_model_eval M (.bvand c.toSmt (__eo_to_smt _)) = _
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hc, hcs]
      exact evalBvAnd _ _
    · change __smtx_model_eval M (.bvor c.toSmt (__eo_to_smt _)) = _
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hc, hcs]
      exact evalBvOr _ _
    · change __smtx_model_eval M (.bvxor c.toSmt (__eo_to_smt _)) = _
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [hc, hcs]
      exact evalBvXor _ _

/-- The value of an application of `op` to words, the first of which is typed. -/
theorem eval_app (op : BitOp) {M : SmtModel} {w : Nat} {cs : Array Node} (hs : 2 ≤ cs.size)
    (hw : width? cs[0] = some w)
    (h : ∀ c ∈ cs.toList, __smtx_model_eval M c.toSmt = .Binary w (val M w c).toNat) :
    __smtx_model_eval M (Node.app (.kind op.kind) cs).toSmt =
      .Binary w (op.fold M w cs.toList).toNat := by
  have hk : op.kind.eoShape = .rightAssocNil op.userOp .typed := by cases op <;> rfl
  unfold Node.toSmt
  rw [toEo_chain cs hs hk, Node.typedNil_eq, Node.termTy_toEo, width_type hw]
  exact eval_chain op h

end Telos.BitOp
