import TelosProofs.Core.Theory.Bv.BvAddSolve
import Telos.Core.Theory.Bv.Poly

/-! Polynomial identities over the integers, then reduction modulo the
bit-vector width. Each atom denotes the value of the original node. -/

namespace Telos.BvPoly

open Eo Smtm SmtEval Node Template BvAddSolve

private def value (v : Node → Int) : Poly → Int
  | [] => 0
  | (xs, a) :: ps => a * (xs.map v).prod + value v ps

variable (v : Node → Int)

private theorem value_atom (x : Node) : value v (atom x) = v x := by
  simp [atom, value]

private theorem value_append (p q : Poly) :
    value v (p ++ q) = value v p + value v q := by
  induction p with
  | nil => simp [value]
  | cons a p ih => simp [value, ih, add_assoc]

private theorem value_neg (p : Poly) : value v (neg p) = -value v p := by
  unfold neg
  induction p with
  | nil => simp [value]
  | cons a p ih => simp [value, ih, add_comm]

private theorem value_mul (p q : Poly) : value v (mul p q) = value v p * value v q := by
  unfold mul
  induction p with
  | nil => simp [value]
  | cons a p ih =>
    obtain ⟨xs, a⟩ := a
    rw [List.flatMap_cons, value_append, ih, value, add_mul]
    clear ih
    congr 1
    induction q with
    | nil => simp [value]
    | cons b q hq =>
      obtain ⟨ys, b⟩ := b
      simp only [List.map_cons, value, List.map_append, List.prod_append, mul_add] at hq ⊢
      rw [hq]
      ac_rfl

private theorem value_collect (a : Monomial) (p : Poly) :
    value v (collect a p) = value v (a :: p) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [collect]
    split
    next h => simp only [value, (h.map v).prod_eq, add_mul, add_assoc]
    next => rw [value, ih, value, value, value, add_left_comm]

private theorem value_merge (p q : Poly) : value v (p.foldr collect q) = value v (p ++ q) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.foldr_cons, value_collect, value, ih, List.cons_append, value]

private theorem value_fold (p : Poly) : value v (p.foldr collect []) = value v p := by
  rw [value_merge, List.append_nil]

private theorem value_zero (d : Int) (p : Poly) (h : p.all (fun a => a.2 % d == 0) = true) :
    value v p ≡ 0 [ZMOD d] := by
  induction p with
  | nil => exact Int.ModEq.refl _
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true_iff, beq_iff_eq] at h
    have ha : a.2 ≡ 0 [ZMOD d] := by simpa only [Int.ModEq, Int.zero_emod] using h.1
    rw [value]
    simpa only [zero_mul, zero_add] using (ha.mul_right (a.1.map v).prod).add (ih h.2)

private theorem value_chain (d : Int) (f : Node → Poly) (b : Bool) (xs : List Node)
    (hx : ∀ x ∈ xs, value v (f x) ≡ v x [ZMOD d])
    {p : Poly} (hp : chain b (xs.map f) = some p) :
    value v p ≡ (if b then (xs.map v).prod else (xs.map v).sum) [ZMOD d] := by
  induction xs generalizing p with
  | nil => cases b <;> simp [chain] at hp <;> subst p <;> simp [value]
  | cons x xs ih =>
    rw [List.map_cons, chain] at hp
    cases he : chain b (xs.map f) with
    | none => simp [he] at hp
    | some q =>
      have hq := ih (fun y hy => hx y (by simp [hy])) he
      simp only [he, Option.bind_eq_bind, Option.bind_some] at hp
      have h := hx x (by simp)
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hp hq ⊢ <;>
        split at hp <;> try cases hp
      · rw [value_merge, value_append, List.map_cons, List.sum_cons]
        exact h.add hq
      · rw [value_mul, List.map_cons, List.prod_cons]
        exact h.mul hq

variable [LogosFacts] {w : Nat} (M : SmtModel) (hM : model_wf M)

omit [LogosFacts] in
private theorem mod_payload {x : Node} {a : Int}
    (h : __smtx_model_eval M x.toSmt = .Binary w (a % (2 : Int) ^ w)) :
    a ≡ payload M x [ZMOD (2 : Int) ^ w] := by
  simp [payload, h, Int.ModEq]

include hM in
private theorem value_expand (f : Node → Poly)
    (ih : ∀ x : Node, x.smtType = .BitVec w →
      value (payload M) (f x) ≡ payload M x [ZMOD (2 : Int) ^ w]) (n : Node) :
    value (payload M) (expand w f n) ≡ payload M n [ZMOD (2 : Int) ^ w] := by
  unfold expand
  split
  next u a =>
    simp only [value, List.map_nil, List.prod_nil, mul_one, add_zero, payload, Node.toSmt,
      Node.toEo, Const.toEo, __eo_to_smt]
    rw [__smtx_model_eval.eq_def]
  swap
  next => rw [value_atom]
  rename_i k cs
  split
  next x hc =>
    have : cs = #[x] := Array.toList_inj.mp hc
    subst cs
    split
    next hx =>
      have hx := checkedWidth_sound hx
      rw [smtTypeF_eq] at hx
      rw [value_neg]
      apply (ih x hx).neg.trans
      apply mod_payload
      unfold Node.toSmt
      rw [toEo_spine1 (op := .bvneg) rfl]
      change __smtx_model_eval M (.bvneg x.toSmt) = _
      rw [__smtx_model_eval.eq_def]
      simp only
      rw [(evalPayload M hM hx).1]
      simp [__smtx_model_eval_bvneg, native_mod_total, native_zneg, native_int_pow2,
        native_zexp_total, show ¬ (w : Int) < 0 by omega]
    next => rw [value_atom]
  next x y hc =>
    have : cs = #[x, y] := Array.toList_inj.mp hc
    subst cs
    split
    next h =>
      have h := And.intro (checkedWidth_sound h.1) (checkedWidth_sound h.2)
      simp only [smtTypeF_eq] at h
      rw [value_append, value_neg, ← sub_eq_add_neg]
      exact ((ih x h.1).sub (ih y h.2)).trans
        (mod_payload M (evalSub M x y w _ _ (evalPayload M hM h.1).1 (evalPayload M hM h.2).1))
    next => rw [value_atom]
  next k _ _ _ _ =>
    split
    next h =>
      obtain ⟨hk, hl, _, ht⟩ := h
      have ht : ∀ x ∈ cs.toList, x.smtTypeF = .BitVec w := allCheckedAs_sound ht
      simp only [smtTypeF_eq] at ht
      cases hp : chain (k == .BITVECTOR_MULT) (cs.toList.map f) with
      | none => simp [value_atom]
      | some p =>
        have hv := value_chain (payload M) ((2 : Int) ^ w) f _ cs.toList
          (fun x hx => ih x (ht x hx)) hp
        have he := evalNary w M hM hk cs.toList (by simpa using hl) ht
        rw [Array.toArray_toList] at he
        apply Int.ModEq.trans _ (mod_payload M he)
        rcases hk with rfl | rfl <;> simpa using hv
    next => rw [value_atom]

/- Every table entry has the right value, regardless of the traversal
order. A missing child contributes its own value as an atom. -/
include hM in
private theorem value_normalize (roots : List Node) (x : Node) (ht : x.smtType = .BitVec w) :
    value (payload M) (lookup (normalize w roots) x) ≡ payload M x [ZMOD (2 : Int) ^ w] := by
  let Good (t : Table) := ∀ z : Node, z.smtType = .BitVec w →
    value (payload M) (lookup t z) ≡ payload M z [ZMOD (2 : Int) ^ w]
  have step (t : Table) (h : Good t) (n : Node) : Good (record w t n) := by
    simp only [record]
    split
    · intro z hz
      rw [lookup, Std.HashMap.getElem?_insert]
      split
      next he =>
        have : n = z := congrArg Key.node (eq_of_beq he)
        subst z
        rw [Option.getD_some, value_fold]
        exact value_expand M hM _ h n
      next => exact h z hz
    · exact h
  have fold (xs : List Node) (t : Table) (ht : Good t) : Good (xs.foldl (record w) t) := by
    induction xs generalizing t with
    | nil => exact ht
    | cons n ns ih => exact ih _ (step t ht n)
  exact fold (order roots) {} (by intro z _; simp [lookup, value_atom]) x ht

omit [LogosFacts] in
private theorem diff_zero {p q : Poly} (h : vanishes w (p ++ neg q) = true) :
    value v p ≡ value v q [ZMOD (2 : Int) ^ w] := by
  have hd := value_zero v _ _ h
  rw [value_fold, value_append, value_neg, ← sub_eq_add_neg] at hd
  simpa using hd.add_right (value v q)

theorem equiv {n m : Node} (h : check n m = true) : n.Equiv m := by
  unfold check at h
  generalize hn : n.checkedWidth = W at h
  split at h
  next w =>
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨_, hm⟩, hz⟩ := h
    have hn := checkedWidth_sound hn
    have hm := checkedWidth_sound hm
    rw [smtTypeF_eq] at hn hm
    refine (Node.equiv_iff _ _).2 ⟨by unfold Node.WellTyped; rw [hn]; simp, hn.trans hm.symm, ?_⟩
    intro M hM
    have heq := (value_normalize M hM [n, m] n hn).symm.trans
      ((diff_zero (payload M) hz).trans (value_normalize M hM [n, m] m hm))
    obtain ⟨en, hn'⟩ := evalPayload M hM hn
    obtain ⟨em, hm'⟩ := evalPayload M hM hm
    unfold Int.ModEq at heq
    rw [← hn', ← hm'] at heq
    rw [en, em, heq]
    exact LogosFacts.value_rel_refl _
  next => cases h

omit [LogosFacts] in
private theorem difference_iff {x y a b d : Int}
    (hx : x = x % d) (hy : y = y % d) (ha : a = a % d) (hb : b = b % d)
    (h : x - y ≡ a - b [ZMOD d]) : x = y ↔ a = b := by
  have eq0 {u v : Int} (hu : u = u % d) (hv : v = v % d) : u = v ↔ u - v ≡ 0 [ZMOD d] := by
    rw [Int.modEq_zero_iff_dvd, ← Int.modEq_iff_dvd, Int.ModEq, ← hu, ← hv, eq_comm]
  rw [eq0 hx hy, eq0 ha hb]
  exact ⟨h.symm.trans, h.trans⟩

theorem eq_equiv {flip : Bool} {l r a b n m : Node} (h : EqOk w flip l r a b n m) :
    n.Equiv m := by
  obtain ⟨rfl, rfl, hn, hm, _, ht, hz⟩ := h
  have hn := checkedBool_sound hn
  have hm := checkedBool_sound hm
  have ht : ∀ x ∈ [l, r, a, b], x.smtTypeF = .BitVec w := allCheckedAs_sound ht
  simp only [smtTypeF_eq, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true] at ht
  obtain ⟨hl, hr, ha, hb⟩ := ht
  refine (Node.equiv_iff _ _).2 ⟨by unfold Node.WellTyped; rw [hn]; simp, hn.trans hm.symm, ?_⟩
  intro M hM
  obtain ⟨el, ml⟩ := evalPayload M hM hl
  obtain ⟨er, mr⟩ := evalPayload M hM hr
  obtain ⟨ea, ma⟩ := evalPayload M hM ha
  obtain ⟨eb, mb⟩ := evalPayload M hM hb
  have val := value_normalize (w := w) M hM [l, r, a, b]
  have diff := ((val l hl).sub (val r hr)).symm
  have hd := diff_zero (payload M) hz
  have iff : payload M l = payload M r ↔ payload M a = payload M b := by
    cases flip <;> simp only [Bool.false_eq_true, ite_false, ite_true, value_append, value_neg,
      ← sub_eq_add_neg] at hd
    · exact difference_iff ml mr ma mb (diff.trans (hd.trans ((val a ha).sub (val b hb))))
    · exact (difference_iff ml mr mb ma (diff.trans (hd.trans ((val b hb).sub (val a ha))))).trans eq_comm
  rw [evalEq, evalEq, el, er, ea, eb]
  simp only [__smtx_model_eval_eq, native_veq, SmtValue.Binary.injEq, true_and, decide_eq_decide.2 iff]
  exact LogosFacts.value_rel_refl _

end Telos.BvPoly
