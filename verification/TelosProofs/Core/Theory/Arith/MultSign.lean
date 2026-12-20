import TelosProofs.Core.Step.Tri
import TelosProofs.Core.Theory.Arith.ArithRed

/-! Soundness of the sign of a monomial from its factors. -/

namespace Telos.ArithMult

open Eo Smtm SmtEval Node ArithRed ArithRedProof

/-- A signed value is nonzero and has the indicated arithmetic sort. -/
private inductive Signed : SmtType → SmtValue → Bool → Prop
  | int {x : Int} {p : Bool} (h : if p then 0 < x else x < 0) : Signed .Int (.Numeral x) p
  | real {x : ℝ} {p : Bool} (h : if p then 0 < x else x < 0) : Signed .Real (.Real x) p

private theorem Signed.mul {T x y p q} (a : Signed T x p) (b : Signed T y q) :
    Signed T (__smtx_model_eval_mult x y) (if p then q else !q) := by
  cases a <;> cases b <;> constructor <;>
    cases p <;> cases q <;> simp only [ite_true, Bool.false_eq_true, ite_false,
      Bool.not_true, Bool.not_false, native_zmult, native_rmult] at * <;>
    first | exact mul_pos ‹_› ‹_› | exact mul_neg_of_pos_of_neg ‹_› ‹_›
          | exact mul_neg_of_neg_of_pos ‹_› ‹_› | exact mul_pos_of_neg_of_neg ‹_› ‹_›

private theorem Signed.pair {T x y p q} (a : Signed T x p) (b : Signed T y q) :
    Signed T (__smtx_model_eval_mult x (__smtx_model_eval_mult x y)) q := by
  have h := a.mul (a.mul b)
  cases p <;> simpa using h

noncomputable abbrev val (M : SmtModel) (x : Node) := __smtx_model_eval M x.toSmt

noncomputable def zero : SmtType → SmtValue
  | .Int => .Numeral 0
  | _ => .Real 0

private theorem evalZero (M : SmtModel) (x : Node) (ha : checkedArith x = true) :
    val M (zeroOf x) = zero x.smtTypeF := by
  unfold val zeroOf
  rw [checkedInt_eq ha]
  rcases checked_cases ha with ht | ht <;> simp only [ht, isInt, Bool.false_eq_true, ite_false, ite_true,
    Node.toSmt, toEo_intC, toEo_ratC, __eo_to_smt, zero] <;>
    rw [__smtx_model_eval.eq_def] <;> simp [native_rat_to_real]

private theorem signLit_eval (M : SmtModel) (x : Node) (p : Bool) (ha : checkedArith x = true) :
    TrueIn M (signLit p x).toEo ↔
    (if p then __smtx_model_eval_gt else __smtx_model_eval_lt)
      (val M x) (zero x.smtTypeF) = .Boolean true := by
  cases p
  · simp only [signLit, Bool.false_eq_true, ite_false, toEo_k2 (k := .LT) (op := .lt) rfl]
    change __smtx_model_eval M (.lt x.toSmt (zeroOf x).toSmt) = _ ↔ _
    rw [__smtx_model_eval.eq_def, ← evalZero M x ha]
  · simp only [signLit, ite_true, toEo_k2 (k := .GT) (op := .gt) rfl]
    change __smtx_model_eval M (.gt x.toSmt (zeroOf x).toSmt) = _ ↔ _
    rw [__smtx_model_eval.eq_def, ← evalZero M x ha]

theorem nonzero_eval (M : SmtModel) (x : Node) (ha : checkedArith x = true)
    (h : TrueIn M (notNode (eqNode x (zeroOf x))).toEo) :
    val M x ≠ zero x.smtTypeF := by
  rw [toEo_notN, toEo_eqN] at h
  change __smtx_model_eval M (.not (.eq x.toSmt (zeroOf x).toSmt)) = _ at h
  rw [__smtx_model_eval.eq_def] at h
  simp only at h
  rw [__smtx_model_eval.eq_def] at h
  simp only at h
  change __smtx_model_eval_not (__smtx_model_eval_eq (val M x) (val M (zeroOf x))) = _ at h
  rw [evalZero M x ha] at h
  intro he
  rw [he] at h
  unfold zero at h
  split at h <;> simp [__smtx_model_eval_eq, native_veq, __smtx_model_eval_not, native_not] at h

variable [LogosFacts] {M : SmtModel}

private theorem signLit_true (hM : model_wf M) {x : Node} {p : Bool}
    (ht : checkedArith x = true) :
    TrueIn M (signLit p x).toEo ↔ Signed x.smtTypeF (val M x) p := by
  rw [signLit_eval M x p ht]
  rcases checked_cases ht with he | he
  · obtain ⟨i, hi⟩ := LogosFacts.eval_int M x.toSmt hM (smtType_of he)
    rw [he, val, hi]
    cases p <;> simp [zero, __smtx_model_eval_gt, __smtx_model_eval_lt, native_zlt] <;>
      exact ⟨fun h => .int h, fun h => by cases h; assumption⟩
  · obtain ⟨r, hr⟩ := LogosFacts.eval_real M x.toSmt hM (smtType_of he)
    rw [he, val, hr]
    cases p <;> simp [zero, __smtx_model_eval_gt, __smtx_model_eval_lt, native_rlt] <;>
      exact ⟨fun h => .real h, fun h => by cases h; assumption⟩

private theorem signed_nonzero (hM : model_wf M) {x : Node} (ht : checkedArith x = true)
    (h : TrueIn M (notNode (eqNode x (zeroOf x))).toEo) :
    ∃ p, Signed x.smtTypeF (val M x) p := by
  have hn := nonzero_eval M x ht h
  rcases checked_cases ht with he | he
  · obtain ⟨i, hi⟩ := LogosFacts.eval_int M x.toSmt hM (smtType_of he)
    rw [he, val, hi] at hn ⊢
    have hi0 : i ≠ 0 := fun h => hn (by rw [h]; rfl)
    exact hi0.lt_or_gt.elim (fun h => ⟨false, .int h⟩) (fun h => ⟨true, .int h⟩)
  · obtain ⟨r, hr⟩ := LogosFacts.eval_real M x.toSmt hM (smtType_of he)
    rw [he, val, hr] at hn ⊢
    have hr0 : r ≠ 0 := fun h => hn (by rw [h]; rfl)
    exact hr0.lt_or_gt.elim (fun h => ⟨false, .real h⟩) (fun h => ⟨true, .real h⟩)

noncomputable def chain (M : SmtModel) (T : SmtType) (xs : List Node) :=
  __smtx_model_eval M (__eo_to_smt (eoRightAssocNil .mult (typedNilOfType .mult T)
    (xs.map Node.toEo)))

omit [LogosFacts] in
private theorem chain_nil (M : SmtModel) {T : SmtType} (h : isArith T = true) :
    Signed T (chain M T []) true := by
  have ht : T = .Int ∨ T = .Real := by unfold isArith at h; split at h <;> simp_all
  rcases ht with rfl | rfl
  · simp only [chain, List.map_nil, typedNilOfType, eoRightAssocNil, __eo_to_smt]
    rw [__smtx_model_eval.eq_def]
    exact .int (by simp)
  · simp only [chain, List.map_nil, typedNilOfType, eoRightAssocNil, __eo_to_smt]
    rw [__smtx_model_eval.eq_def]
    exact .real (by simp [native_rat_to_real, native_mk_rational])

omit [LogosFacts] in
theorem chain_cons (M : SmtModel) (T : SmtType) (x : Node) (xs : List Node) :
    chain M T (x :: xs) = __smtx_model_eval_mult (val M x) (chain M T xs) := by
  change __smtx_model_eval M (.mult x.toSmt _) = _
  rw [__smtx_model_eval.eq_def]
  rfl

omit [LogosFacts] in
private theorem strip_spec {T : SmtType} {x : Node} {p : Bool} (hx : Signed T (val M x) p)
    (xs : List Node) : stripPairs x xs ⊆ xs ∧
    ∀ q, Signed T (chain M T (stripPairs x xs)) q → Signed T (chain M T xs) q := by
  match xs with
  | [] | [_] => simp [stripPairs]
  | y :: z :: ys =>
    rw [stripPairs]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hs, ih⟩ := strip_spec hx ys
      refine ⟨fun t ht => by simp [hs ht], fun q hq => ?_⟩
      rw [chain_cons, chain_cons]
      exact hx.pair (ih q hq)
    next => simp
termination_by xs.length

private theorem sign_sound (hM : model_wf M) {T : SmtType} (ht : isArith T = true)
    {ls xs : List Node} {p : Bool} (hl : ∀ l ∈ ls, TrueIn M l.toEo)
    (hx : ∀ x ∈ xs, x.smtTypeF = T ∧ checkedArith x = true) (h : productSign ls xs = some p) :
    Signed T (chain M T xs) p := by
  induction ls generalizing xs p with
  | nil =>
    cases xs <;> simp only [productSign, Option.some.injEq] at h
    · subst p; exact chain_nil M ht
    · cases h
  | cons l ls ih =>
    cases xs with
    | nil => simp [productSign] at h
    | cons x xs =>
      have lh := hl l (by simp)
      have hl' := fun t hm => hl t (List.mem_cons_of_mem _ hm)
      obtain ⟨he, ha⟩ := hx x (by simp)
      have tail {b : Bool} (hb : Signed x.smtTypeF (val M x) b)
          {ys : List Node} (hs : ys ⊆ xs) {q : Bool} (hr : productSign ls (stripPairs x ys) = some q) :
          Signed T (chain M T ys) q := by
        rw [he] at hb
        obtain ⟨hsub, hp⟩ := strip_spec hb ys
        exact hp q (ih hl' (fun y hy => hx y (List.mem_cons_of_mem _ (hs (hsub hy)))) hr)
      rw [chain_cons]
      simp only [productSign] at h
      split at h
      next e =>
        rw [beq_iff_eq.mp e] at lh
        have hv := (signLit_true hM ha).mp lh
        have hs := tail hv (List.Subset.refl _) h
        rw [he] at hv
        exact hv.mul hs
      next =>
        split at h
        next e =>
          rw [beq_iff_eq.mp e] at lh
          have hv := (signLit_true hM ha).mp lh
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
          have hs := tail hv (List.Subset.refl _) hq
          rw [he] at hv
          exact hv.mul hs
        next =>
          split at h
          next e =>
            rw [beq_iff_eq.mp e] at lh
            obtain ⟨q, hv⟩ := signed_nonzero hM ha lh
            cases xs with
            | nil => cases h
            | cons y ys =>
              simp only at h
              split at h
              next hy =>
                obtain rfl := beq_iff_eq.mp hy
                have hs := tail hv (List.subset_cons_of_subset _ (List.Subset.refl _)) h
                rw [he] at hv
                rw [chain_cons]
                exact hv.pair hs
              next => cases h
          next => cases h

private theorem literals_true (hM : model_wf M) {a : Node} (ht : a.smtTypeF = .Bool)
    (h : TrueIn M a.toEo) : ∀ l ∈ literals a, TrueIn M l.toEo := by
  unfold literals
  split
  next cs =>
    have hlen : 2 ≤ cs.size := by
      by_contra hlen
      have he := Template.toEo_ne_stuck (a := Node.app (.kind .AND) cs) (by rw [ht]; simp)
      rw [Node.toEo_app] at he
      simp [Op.eoShape, Kind.eoShape, AppShape.toEo, hlen] at he
    rw [smtTypeF_eq] at ht
    have hall := (and_true_iff cs hlen M hM ((and_bool_iff cs hlen).mp ht)).mp h
    intro l hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    simpa using hall i (by simpa using hi)
  next => simp [h]

omit [LogosFacts] in
theorem val_product (M : SmtModel) {cs : Array Node} {T : SmtType} (hlen : 2 ≤ cs.size)
    (ht : ∀ x ∈ cs.toList, x.smtTypeF = T) :
    val M (.app (.kind .MULT) cs) = chain M T cs.toList := by
  have he : __smtx_typeof (__eo_to_smt ((cs.toList.map Node.toEo).headD .Stuck)) = T := by
    cases hl : cs.toList with
    | nil => simp [← Array.length_toList, hl] at hlen
    | cons x xs =>
      have hx := ht x (by simp [hl])
      rw [smtTypeF_eq] at hx
      exact hx
  unfold val Node.toSmt chain
  rw [Node.toEo_app]
  simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, List.length_map, Array.length_toList,
    hlen, ite_true, Nil.eval, typedNil, he]

private theorem imp_true (hM : model_wf M) {a b : Node} (ha : a.smtTypeF = .Bool)
    (hb : b.smtTypeF = .Bool) (h : TrueIn M a.toEo → TrueIn M b.toEo) :
    val M (mkNode .IMPLIES #[a,b]) = .Boolean true := by
  rw [smtTypeF_eq] at ha hb
  obtain ⟨x, hx⟩ := LogosFacts.eval_bool M a.toSmt hM ha
  obtain ⟨y, hy⟩ := LogosFacts.eval_bool M b.toSmt hM hb
  unfold val Node.toSmt
  rw [toEo_k2 (op := .imp) rfl]
  change __smtx_model_eval M (.imp a.toSmt b.toSmt) = _
  rw [__smtx_model_eval.eq_def]
  simp only
  rw [hx, hy]
  cases x
  · cases y <;> rfl
  · have ht : __smtx_model_eval M b.toSmt = .Boolean true := h hx
    rw [ht] at hy
    cases hy
    rfl

/-- Every accepted sign implication holds in every well-formed model. -/
theorem sign_equiv {h u n m : Node} (hok : (SemProc.arithMultSign h u).Ok n m)
    (hn : n.WellTyped) : n.Equiv m := by
  obtain ⟨hc, rfl⟩ := hok
  unfold signOk at hc
  split at hc
  next cs =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.any_eq_true] at hc
    obtain ⟨hlen, t, hu, ⟨⟨ht, hxs⟩, ha⟩, p, hr, hb, rfl⟩ := hc
    have ha := checked_bool ha
    have hb := checked_bool hb
    have ht' : checkedArith (.app (.kind .MULT) cs) = true := by
      rw [checkedArith, hu]
      exact ht
    refine (Node.equiv_iff _ _).2 ⟨hn, ?_, ?_⟩
    · apply Eq.trans _ smtType_true.symm
      unfold toSmt
      rw [toEo_k2 (op := .imp) rfl]
      rw [smtTypeF_eq] at ha hb
      exact (termTy_imp _ _).trans (by rw [termTy_toEo, termTy_toEo, ha, hb]; rfl)
    · intro M hM
      have hv := imp_true hM ha hb fun hh => (signLit_true hM ht').mpr (by
        have hx := allCheckedAs_sound hxs
        rw [val_product M hlen hx, checked_smtTypeF hu]
        apply sign_sound hM (numeric_sound ht) (literals_true hM ha hh) _ hr
        intro x hm
        refine ⟨hx x hm, ?_⟩
        rw [allCheckedAs_eq, List.all_eq_true] at hxs
        rw [checkedArith, eq_of_beq (hxs x hm)]
        exact ht)
      unfold val at hv
      rw [hv, toSmt_mkTrue, eval_true]
      exact LogosFacts.value_rel_refl _
  next => cases hc

end Telos.ArithMult
