import TelosProofs.Core.Equiv
import TelosProofs.Core.Template
import Telos.Core.Theory.Strings.Entail

/-!
# Entailed non-negativity is an equivalence

`entail_equiv`: under `Entail.ok n m`, `n` is `(>= t 0)` for a sum or product
of non-negative integer constants and string lengths, which has a non-negative
value in every well-formed model (`eval_nonneg`), so `n` is equivalent to
`true`. The terms are read as CPC terms (`SimpleT`), where the sums and
products are chains of `+` and `*` ending in their nil, `0` or `1`.
-/

open Eo Smtm SmtEval

namespace Telos.EntailProof

/-- The CPC terms of `Entail.simple` nodes. -/
inductive SimpleT : Term → Prop
  | num {i : Int} : 0 ≤ i → SimpleT (.Numeral i)
  | len (x : Term) : SimpleT (.Apply (.UOp .str_len) x)
  | plus {a b : Term} : SimpleT a → SimpleT b → SimpleT (.Apply (.Apply (.UOp .plus) a) b)
  | mult {a b : Term} : SimpleT a → SimpleT b → SimpleT (.Apply (.Apply (.UOp .mult) a) b)

theorem smt_plus (a b : Term) :
    __eo_to_smt (.Apply (.Apply (.UOp .plus) a) b) = SmtTerm.plus (__eo_to_smt a) (__eo_to_smt b) := by
  rfl

theorem smt_mult (a b : Term) :
    __eo_to_smt (.Apply (.Apply (.UOp .mult) a) b) = SmtTerm.mult (__eo_to_smt a) (__eo_to_smt b) := by
  rfl

theorem smt_len (x : Term) : __eo_to_smt (.Apply (.UOp .str_len) x) = SmtTerm.str_len (__eo_to_smt x) := by
  rfl

theorem smt_geq (a b : Term) :
    __eo_to_smt (.Apply (.Apply (.UOp .geq) a) b) = SmtTerm.geq (__eo_to_smt a) (__eo_to_smt b) := by
  rfl

theorem op2_int {T U : SmtType} (h : __smtx_typeof_arith_overload_op_2 T U = SmtType.Int) :
    T = SmtType.Int ∧ U = SmtType.Int := by
  cases T <;> cases U <;> simp_all [__smtx_typeof_arith_overload_op_2]

theorem eval_plus (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.plus a b) =
      __smtx_model_eval_plus (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_mult (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.mult a b) =
      __smtx_model_eval_mult (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_len (M : SmtModel) (a : SmtTerm) :
    __smtx_model_eval M (SmtTerm.str_len a) = __smtx_model_eval_str_len (__smtx_model_eval M a) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_geq (M : SmtModel) (a b : SmtTerm) :
    __smtx_model_eval M (SmtTerm.geq a b) =
      __smtx_model_eval_geq (__smtx_model_eval M a) (__smtx_model_eval M b) := by
  rw [__smtx_model_eval.eq_def]

theorem eval_numeral (M : SmtModel) (i : Int) :
    __smtx_model_eval M (SmtTerm.Numeral i) = SmtValue.Numeral i := by
  rw [__smtx_model_eval.eq_def]

/-- **A `SimpleT` integer term has a non-negative value in every model.** -/
theorem eval_nonneg [LogosFacts] (M : SmtModel) (hM : model_wf M) :
    ∀ {t : Term}, SimpleT t → __smtx_typeof (__eo_to_smt t) = SmtType.Int →
      ∃ i, 0 ≤ i ∧ __smtx_model_eval M (__eo_to_smt t) = SmtValue.Numeral i
  | _, .num h, _ => ⟨_, h, eval_numeral M _⟩
  | _, .len x, hty => by
    obtain ⟨i, hi⟩ := LogosFacts.eval_int M _ hM hty
    refine ⟨i, ?_, hi⟩
    rw [smt_len, eval_len] at hi
    cases hx : __smtx_model_eval M (__eo_to_smt x) <;>
      simp only [hx, __smtx_model_eval_str_len, reduceCtorEq, SmtValue.Numeral.injEq] at hi
    rw [← hi]; simp [native_seq_len]
  | _, .plus ha hb, hty => by
    rw [smt_plus, typeof_plus_eq] at hty
    obtain ⟨ta, tb⟩ := op2_int hty
    obtain ⟨i, hi, ei⟩ := eval_nonneg M hM ha ta
    obtain ⟨j, hj, ej⟩ := eval_nonneg M hM hb tb
    refine ⟨i + j, Int.add_nonneg hi hj, ?_⟩
    rw [smt_plus, eval_plus, ei, ej]; rfl
  | _, .mult ha hb, hty => by
    rw [smt_mult, typeof_mult_eq] at hty
    obtain ⟨ta, tb⟩ := op2_int hty
    obtain ⟨i, hi, ei⟩ := eval_nonneg M hM ha ta
    obtain ⟨j, hj, ej⟩ := eval_nonneg M hM hb tb
    refine ⟨i * j, Int.mul_nonneg hi hj, ?_⟩
    rw [smt_mult, eval_mult, ei, ej]; rfl

/-- A chain of `+` (or `*`) of `SimpleT` terms, ending in a `SimpleT` nil, is
`SimpleT`, given the types of its elements and nil. -/
theorem chain_simple (op : UserOp) (hop : op = .plus ∨ op = .mult) (nil : Term) :
    ∀ xs : List Term, __smtx_typeof (__eo_to_smt (eoRightAssocNil op nil xs)) = SmtType.Int →
      (∀ x ∈ xs, __smtx_typeof (__eo_to_smt x) = SmtType.Int → SimpleT x) →
      (__smtx_typeof (__eo_to_smt nil) = SmtType.Int → SimpleT nil) →
      SimpleT (eoRightAssocNil op nil xs)
  | [], hty, _, hnil => by simp only [eoRightAssocNil] at hty ⊢; exact hnil hty
  | x :: xs, hty, hxs, hnil => by
    simp only [eoRightAssocNil, eoApp2] at hty ⊢
    rcases hop with rfl | rfl
    · rw [smt_plus, typeof_plus_eq] at hty
      obtain ⟨tx, tr⟩ := op2_int hty
      exact .plus (hxs x (by simp) tx)
        (chain_simple _ (.inl rfl) nil xs tr (fun y hy => hxs y (by simp [hy])) hnil)
    · rw [smt_mult, typeof_mult_eq] at hty
      obtain ⟨tx, tr⟩ := op2_int hty
      exact .mult (hxs x (by simp) tx)
        (chain_simple _ (.inr rfl) nil xs tr (fun y hy => hxs y (by simp [hy])) hnil)

/-- The first element of an integer chain of `+` (or `*`) is an integer. -/
theorem chain_head_int (op : UserOp) (hop : op = .plus ∨ op = .mult) (nil x : Term) (xs : List Term)
    (hty : __smtx_typeof (__eo_to_smt (eoRightAssocNil op nil (x :: xs))) = SmtType.Int) :
    __smtx_typeof (__eo_to_smt x) = SmtType.Int := by
  simp only [eoRightAssocNil, eoApp2] at hty
  rcases hop with rfl | rfl
  · rw [smt_plus, typeof_plus_eq] at hty; exact (op2_int hty).1
  · rw [smt_mult, typeof_mult_eq] at hty; exact (op2_int hty).1

theorem toEo_int (i : Int) : (Node.const (.integer i)).toEo = Term.Numeral i := by
  simp [Node.toEo, Const.toEo]

/-- An integer chain of `+` or `*` over the CPC terms of `simple` nodes. -/
theorem chain_of (k : Kind) (op : UserOp) (hk : k.eoShape = .rightAssocNil op .typed)
    (hop : op = .plus ∨ op = .mult) (c d : Node) (rest : List Node)
    (hty : __smtx_typeof (__eo_to_smt (Node.app (.kind k) ⟨c :: d :: rest⟩).toEo) = SmtType.Int)
    (hch : ∀ x ∈ c :: d :: rest, __smtx_typeof (__eo_to_smt x.toEo) = SmtType.Int → SimpleT x.toEo) :
    SimpleT (Node.app (.kind k) ⟨c :: d :: rest⟩).toEo := by
  rw [Node.toEo_app] at hty ⊢
  simp only [Op.eoShape, hk, AppShape.toEo, Nil.eval, List.map_cons, List.headD_cons] at hty ⊢
  simp only [show 2 ≤ (c.toEo :: d.toEo :: List.map Node.toEo rest).length from by simp, ↓reduceIte]
    at hty ⊢
  have hc := chain_head_int _ hop _ _ _ hty
  refine chain_simple _ hop _ _ hty ?_ ?_
  · intro x hx htx
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨e, he, rfl⟩
    · exact hch c (by simp) htx
    · exact hch d (by simp) htx
    · exact hch e (by simp [he]) htx
  · intro _
    rcases hop with rfl | rfl <;> simp only [typedNil, hc, typedNilOfType] <;> exact .num (by decide)

theorem toSmt_true : (Node.const (.boolean true)).toSmt = SmtTerm.Boolean true := by
  simp [Node.toSmt, Node.toEo, Const.toEo]; rfl

theorem all_attach {cs : Array Node} {p : Node → Bool} (h : (cs.attach.all fun a => p a.1) = true) :
    ∀ x ∈ cs.toList, p x = true := by
  intro x hx
  rw [Array.all_eq_true] at h
  have hm : x ∈ cs := Array.mem_def.2 hx
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hm
  have := h i (by simpa using hi)
  rwa [Array.getElem_attach] at this

/-- The CPC term of an integer `Entail.simple` node is `SimpleT`. -/
theorem simpleT_of (t : Node) (h : Entail.simple t = true)
    (hty : __smtx_typeof (__eo_to_smt t.toEo) = SmtType.Int) : SimpleT t.toEo := by
  unfold Entail.simple at h
  split at h
  · rename_i i
    simp only [decide_eq_true_eq] at h
    rw [toEo_int]; exact .num h
  · rename_i cs
    simp only [beq_iff_eq] at h
    match cs, h with
    | ⟨[c]⟩, _ =>
      rw [show (Node.app (.kind .STRING_LENGTH) #[c]).toEo = Term.Apply (Term.UOp .str_len) c.toEo from
        Template.toEo_spine1 rfl c]
      exact .len _
  · rename_i cs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsz, hall⟩ := h
    have hch : ∀ x ∈ cs.toList, __smtx_typeof (__eo_to_smt x.toEo) = SmtType.Int → SimpleT x.toEo :=
      fun x hx htx => simpleT_of x (all_attach (p := Entail.simple) hall x hx) htx
    match cs, hsz, hch with
    | ⟨c :: d :: rest⟩, _, hch => exact chain_of .ADD .plus rfl (.inl rfl) c d rest hty hch
  · rename_i cs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hsz, hall⟩ := h
    have hch : ∀ x ∈ cs.toList, __smtx_typeof (__eo_to_smt x.toEo) = SmtType.Int → SimpleT x.toEo :=
      fun x hx htx => simpleT_of x (all_attach (p := Entail.simple) hall x hx) htx
    match cs, hsz, hch with
    | ⟨c :: d :: rest⟩, _, hch => exact chain_of .MULT .mult rfl (.inr rfl) c d rest hty hch
  · simp at h
termination_by sizeOf t
decreasing_by all_goals (have := Array.sizeOf_lt_of_mem (Array.mem_def.2 hx); simp_all; omega)

/-- **`entail` steps are equivalences.** -/
theorem entail_equiv [LogosFacts] (n m : Node) (h : Entail.ok n m = true) (hn : n.WellTyped) :
    n.Equiv m := by
  unfold Entail.ok at h
  split at h
  · rename_i t z
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hs⟩, rfl⟩ := h
    have he : (Node.app (.kind .GEQ) #[t, .const (.integer 0)]).toEo =
        Term.Apply (Term.Apply (Term.UOp .geq) t.toEo) (Term.Numeral 0) := by
      rw [Template.toEo_spine2 rfl, toEo_int]
    have hsmt : (Node.app (.kind .GEQ) #[t, .const (.integer 0)]).toSmt =
        SmtTerm.geq (__eo_to_smt t.toEo) (SmtTerm.Numeral 0) := by
      show __eo_to_smt _ = _; rw [he, smt_geq]; rfl
    have hgeq := hn
    unfold Node.WellTyped Node.smtType at hgeq
    rw [hsmt, __smtx_typeof.eq_def] at hgeq
    simp only at hgeq
    have hti : __smtx_typeof (__eo_to_smt t.toEo) = SmtType.Int := by
      revert hgeq
      rw [show __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int by rw [__smtx_typeof.eq_def]]
      cases __smtx_typeof (__eo_to_smt t.toEo) <;> simp [__smtx_typeof_arith_overload_op_2_ret]
    have hst := simpleT_of t hs hti
    refine (Node.equiv_iff _ _).2 ⟨hn, ?_, fun M hM => ?_⟩
    · rw [hsmt, __smtx_typeof.eq_def]
      simp only [hti, show __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int by rw [__smtx_typeof.eq_def],
        __smtx_typeof_arith_overload_op_2_ret]
      rw [toSmt_true, __smtx_typeof.eq_def]
    · obtain ⟨i, hi, ei⟩ := eval_nonneg M hM hst hti
      rw [hsmt, eval_geq, ei, eval_numeral]
      rw [toSmt_true, __smtx_model_eval.eq_def]
      simp only [__smtx_model_eval_geq, __smtx_model_eval_leq, native_zleq, decide_eq_true hi]
      exact LogosFacts.value_rel_refl _
  · simp at h

end Telos.EntailProof
