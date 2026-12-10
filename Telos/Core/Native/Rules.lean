import Telos.Core.Node.TermEq
import Telos.Core.Native.Arithmetic
import Telos.Core.Native.Eval
import Telos.Core.Native.Quantifiers
import Telos.Core.Native.CoreRules
import Telos.Core.Native.AciNormFast
import Cpc.Logos

/-!
Native implementations of common CPC rules. The Logos programs in the
proofs specify the results, including rejection of malformed commands.
-/

open Eo SmtEval

namespace Telos.NativeRules

private def dagEq (a b : Term) : Bool := @decide (a = b) (Node.decTermEq a b)

private theorem dagEq_eq (a b : Term) : dagEq a b = native_teq a b := by
  unfold dagEq native_teq
  congr 1

private def same (a b : Term) : Bool :=
  match a, b with
  | .Stuck, _ | _, .Stuck => false
  | a, b => dagEq a b

private def whenEqual (a b t : Term) : Term := if same a b then t else .Stuck

private theorem whenEqual_ite (a b t : Term) :
    whenEqual a b t = __eo_ite (__eo_eq a b) t .Stuck := by
  by_cases ha : a = .Stuck
  · subst a; rfl
  by_cases hb : b = .Stuck
  · subst b; rw [whenEqual, same.eq_2 _ ha, __eo_eq.eq_2 _ ha]; rfl
  rw [whenEqual, same.eq_3 _ _ ha hb, __eo_eq.eq_3 _ _ ha hb, dagEq_eq]
  by_cases h : a = b
  · subst b; simp [__eo_ite, native_ite, native_teq]
  · simp [__eo_ite, native_ite, native_teq, h, Ne.symm h]

private theorem whenEqual_requires (a b t : Term) :
    whenEqual a b t = __eo_requires a b t := by
  unfold whenEqual same __eo_requires
  split <;> simp_all [dagEq_eq, native_ite, native_teq, native_not]

private theorem equal_is_true (a b : Term) : same a b = true ↔ __eo_eq a b = .Boolean true := by
  by_cases ha : a = .Stuck
  · subst a; simp [same, __eo_eq]
  by_cases hb : b = .Stuck
  · subst b; rw [same.eq_2 _ ha, __eo_eq.eq_2 _ ha]; simp
  rw [same.eq_3 _ _ ha hb, __eo_eq.eq_3 _ _ ha hb, dagEq_eq]
  simp [native_teq, eq_comm]

private theorem requires_true (a t : Term) :
    __eo_requires a (.Boolean true) t = if a = .Boolean true then t else .Stuck := by
  by_cases h : a = .Boolean true <;> simp [__eo_requires, native_teq, native_ite, native_not, h]

private theorem and_is_true (a b : Term) :
    __eo_and a b = .Boolean true ↔ a = .Boolean true ∧ b = .Boolean true := by
  unfold __eo_and
  split
  · simp [native_and]
  · simp [__eo_requires, native_ite, native_teq, native_not]
    split <;> simp
  · simp_all

private def apply (f x : Term) : Term :=
  match f, x with
  | .Stuck, _ | _, .Stuck => .Stuck
  | f, x => .Apply f x

private theorem apply_eq (f x : Term) : apply f x = __eo_mk_apply f x := rfl

private def eqLeft (t : Term) : Term := .Apply (.UOp .eq) t

@[match_pattern] private def app2 (op : UserOp) (a b : Term) : Term := .Apply (.Apply (.UOp op) a) b

private def refl : Term → Term
  | .Stuck => .Stuck
  | t => app2 .eq t t

private theorem refl_eq (t : Term) : refl t = __eo_prog_refl t := rfl

private def symm : Term → Term
  | app2 .eq a b => app2 .eq b a
  | .Apply (.UOp .not) (app2 .eq a b) => .Apply (.UOp .not) (app2 .eq b a)
  | _ => .Stuck

private theorem symm_eq (t : Term) : symm t = __eo_prog_symm (.pf t) := by
  unfold symm __eo_prog_symm __mk_symm app2
  rfl

/-- Read a relative premise index using the checker state's stack. -/
def factAt (s : CState) (i : Int) : Term :=
  match s with
  | .cons obj rest =>
    if i == 0 then
      match obj with
      | .assume t | .assume_push t | .proven t => t
    else factAt rest (i - 1)
  | .nil | .Stuck => .Boolean true

theorem factAt_eq (s : CState) (i : Int) : factAt s i = __eo_state_proven_nth s i := by
  induction s generalizing i with
  | cons obj rest ih =>
    by_cases hi : i = 0
    · subst i; cases obj <;> rfl
    · simp [factAt, hi, __eo_state_proven_nth.eq_2 i obj rest hi, ih,
        native_zplus, native_zneg, Int.sub_eq_add_neg]
  | nil | Stuck => rfl

@[csimp] theorem factAt_csimp : @__eo_state_proven_nth = @factAt :=
  funext fun s => funext fun i => (factAt_eq s i).symm

private def facts (s : CState) : CIndexList → List Term
  | .nil => []
  | .cons i rest => factAt s i :: facts s rest

private def conjunction : List Term → Term
  | [] => .Boolean true
  | t :: ts => .Apply (.Apply (.UOp .and) t) (conjunction ts)

private theorem conjunction_ne_stuck (ts : List Term) : conjunction ts ≠ .Stuck := by
  cases ts <;> simp [conjunction]

private theorem nil_of_conjunction (ts : List Term) :
    __eo_get_nil_rec (.UOp .and) (conjunction ts) = .Boolean true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [conjunction, __eo_get_nil_rec.eq_3, ih] <;> first | rfl | decide

private theorem facts_eq (s : CState) (ps : CIndexList) :
    conjunction (facts s ps) = __eo_mk_premise_list (.UOp .and) ps s := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    rw [facts, conjunction, factAt_eq, __eo_mk_premise_list, ← ih, __eo_cons]
    have h : __eo_is_list (.UOp .and) (conjunction (facts s ps)) = .Boolean true := by
      rw [__eo_is_list.eq_3 _ _ (by decide) (conjunction_ne_stuck _), nil_of_conjunction]
      rfl
    rw [h]; rfl

private theorem reverse_conjunction_aux (ts acc : List Term) :
    __eo_list_rev_rec (conjunction ts) (conjunction acc) = conjunction (ts.reverse ++ acc) := by
  induction ts generalizing acc with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    cases acc <;> rfl
  | cons t ts ih =>
    rw [conjunction, __eo_list_rev_rec.eq_3 _ _ _ _ (conjunction_ne_stuck acc)]
    exact (ih (t :: acc)).trans (by simp)

private theorem reverse_conjunction (ts : List Term) :
    __eo_list_rev (.UOp .and) (conjunction ts) = conjunction ts.reverse := by
  rw [__eo_list_rev, __eo_is_list.eq_3 _ _ (by decide) (conjunction_ne_stuck _), nil_of_conjunction]
  change __eo_list_rev_rec (conjunction ts) (conjunction []) = _
  simpa using reverse_conjunction_aux ts []

private def transTail : Term → Term → Term → Term
  | .Stuck, _, _ | _, .Stuck, _ => .Stuck
  | left, right, .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail =>
    whenEqual right a (transTail left b tail)
  | left, right, .Boolean true => .Apply (eqLeft left) right
  | _, _, _ => .Stuck

private theorem transTail_eq (left right ps : Term) :
    transTail left right ps = __mk_trans left right ps := by
  fun_induction transTail left right ps <;> rw [__mk_trans.eq_def] <;> split <;>
    simp_all [whenEqual_requires, eqLeft]

private def trans : Term → Term
  | .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail => transTail a b tail
  | _ => .Stuck

private theorem trans_eq (ps : Term) : trans ps = __eo_prog_trans (.pf ps) := by
  unfold trans __eo_prog_trans
  split <;> simp_all [transTail_eq]

private def congRhs : Term → Term → Term
  | .Stuck, _ | _, .Stuck => .Stuck
  | .Apply f x, .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail =>
    whenEqual x a (apply (congRhs f tail) b)
  | f, .Boolean true => f
  | _, _ => .Stuck

private theorem congRhs_eq (t ps : Term) : congRhs t ps = __mk_cong_rhs t ps := by
  fun_induction congRhs t ps <;> rw [__mk_cong_rhs.eq_def] <;> split <;>
    simp_all [whenEqual_ite, apply_eq, __eo_l_1___mk_cong_rhs]
  rename_i h
  exact (h _ _ _ _ _ rfl rfl rfl rfl rfl).elim

private def naryRhs : Term → Term → Term
  | .Stuck, _ | _, .Stuck => .Stuck
  | .Apply (.Apply f x) rest, .Apply (.Apply (.UOp .and) (.Apply (.Apply (.UOp .eq) a) b)) tail =>
    whenEqual x a (apply (.Apply f b) (naryRhs rest tail))
  | f, .Boolean true => f
  | _, _ => .Stuck

private theorem naryRhs_eq (t ps : Term) : naryRhs t ps = __mk_nary_cong_rhs t ps := by
  fun_induction naryRhs t ps <;> rw [__mk_nary_cong_rhs.eq_def] <;> split <;>
    simp_all [whenEqual_ite, apply_eq, __eo_l_1___mk_nary_cong_rhs]
  rename_i h
  exact (h _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).elim

private def cong (t : Term) (ps : List Term) : Term :=
  apply (eqLeft t) (congRhs t (conjunction ps.reverse))

private theorem cong_eq (t : Term) (ps : List Term) : cong t ps = __eo_prog_cong t (.pf (conjunction ps)) := by
  by_cases ht : t = .Stuck
  · subst t; rfl
  · rw [cong, apply_eq, congRhs_eq, ← reverse_conjunction, __eo_prog_cong.eq_2 _ _ ht]
    rfl

private def nary (t : Term) (ps : Term) : Term := apply (eqLeft t) (naryRhs t ps)

private theorem nary_eq (t ps : Term) : nary t ps = __eo_prog_nary_cong t (.pf ps) := by
  by_cases ht : t = .Stuck
  · subst t; rfl
  · rw [nary, apply_eq, naryRhs_eq, __eo_prog_nary_cong.eq_2 _ _ ht]
    rfl

private def pairwise (t ps : Term) : Term :=
  match t with
  | .Apply f xs => apply (eqLeft t) (apply f (naryRhs xs ps))
  | _ => .Stuck

private theorem pairwise_eq (t ps : Term) : pairwise t ps = __eo_prog_pairwise_cong t (.pf ps) := by
  cases t <;> try rfl
  rw [pairwise, apply_eq, apply_eq, naryRhs_eq, __eo_prog_pairwise_cong]; rfl

private def substr (s n m : Term) : Term := .Apply (app2 .str_substr s n) m

private def substrCombine₂ : Term → Term → Term → Term → Term → Term → Term → Term → Term
  | .Stuck, _, _, _, _, _, _, _ | _, .Stuck, _, _, _, _, _, _ | _, _, .Stuck, _, _, _, _, _
  | _, _, _, .Stuck, _, _, _, _ | _, _, _, _, .Stuck, _, _, _ => .Stuck
  | s, n₁, m₁, n₂, m₂,
      app2 .eq (app2 .geq n₁' (.Numeral 0)) (.Boolean true),
      app2 .eq (app2 .geq n₂' (.Numeral 0)) (.Boolean true),
      app2 .eq (app2 .geq (app2 .neg (app2 .neg m₁' n₂'') m₂') (.Numeral 0)) (.Boolean true) =>
    if same n₁ n₁' && same n₂ n₂' && same m₁ m₁' && same n₂ n₂'' && same m₂ m₂' then
      app2 .eq (substr (substr s n₁ m₁) n₂ m₂) (substr s (app2 .plus n₁ (app2 .plus n₂ (.Numeral 0))) m₂)
    else .Stuck
  | _, _, _, _, _, _, _, _ => .Stuck

private theorem substrCombine₂_eq (s n₁ m₁ n₂ m₂ a b c : Term) :
    substrCombine₂ s n₁ m₁ n₂ m₂ a b c = __eo_prog_str_substr_combine2 s n₁ m₁ n₂ m₂ (.pf a) (.pf b) (.pf c) := by
  unfold substrCombine₂ __eo_prog_str_substr_combine2
  split <;> split <;> simp_all [requires_true, and_is_true, ← equal_is_true, Bool.and_eq_true, app2, substr]

/-- Evaluate ported rules directly and delegate the remaining rules to the reference checker. -/
def step (s : CState) (r : CRule) (args : CArgList) (ps : CIndexList) :
    { result : Term // result = __eo_cmd_step_proven s r args ps } :=
  match r, args, ps with
  | .refl, .cons t .nil, .nil => ⟨refl t, refl_eq t⟩
  | .symm, .nil, .cons i .nil => ⟨symm (factAt s i), by rw [symm_eq, factAt_eq]; rfl⟩
  | .trans, .nil, ps => ⟨trans (conjunction (facts s ps)), by rw [trans_eq, facts_eq]; rfl⟩
  | .cong, .cons t .nil, ps => ⟨cong t (facts s ps), by rw [cong_eq, facts_eq]; rfl⟩
  | .nary_cong, .cons t .nil, ps => ⟨nary t (conjunction (facts s ps)), by rw [nary_eq, facts_eq]; rfl⟩
  | .pairwise_cong, .cons t .nil, ps => ⟨pairwise t (conjunction (facts s ps)), by rw [pairwise_eq, facts_eq]; rfl⟩
  | .resolution, .cons pol (.cons pivot .nil), .cons i (.cons j .nil) =>
    ⟨NativeStrings.__eo_prog_resolution pol pivot (.pf (factAt s i)) (.pf (factAt s j)), by
      rw [NativeStrings.resolution_eq, factAt_eq, factAt_eq]; rfl⟩
  | .factoring, .nil, .cons i .nil =>
    ⟨NativeStrings.__eo_prog_factoring (.pf (factAt s i)), by
      rw [NativeStrings.factoring_eq, factAt_eq]; rfl⟩
  | .evaluate, .cons t .nil, .nil =>
    let ⟨v, hv⟩ := NativeEval.step t
    ⟨v, by rw [hv]; rfl⟩
  | .arith_poly_norm, .cons t .nil, .nil =>
    ⟨NativeArithmetic.__eo_prog_arith_poly_norm t, NativeArithmetic.polyNorm_eq t⟩
  | .arith_poly_norm_rel, .cons t .nil, .cons i .nil =>
    ⟨NativeArithmetic.__eo_prog_arith_poly_norm_rel t (.pf (factAt s i)), by
      rw [NativeArithmetic.polyNormRel_eq, factAt_eq]; rfl⟩
  | .arith_string_pred_safe_approx, .cons t .nil, .nil =>
    ⟨NativeArithmetic.__eo_prog_arith_string_pred_safe_approx t, NativeArithmetic.safeApprox_eq t⟩
  | .quant_unused_vars, .cons t .nil, .nil => NativeQuantifiers.unusedVars t
  | .quant_miniscope_or, .cons t .nil, .nil => NativeQuantifiers.miniscopeOr t
  | .str_ctn_multiset_subset, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_ctn_multiset_subset t, NativeStrings.ctnMultisetSubset_eq t⟩
  | .str_overlap_endpoints_ctn, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_overlap_endpoints_ctn t, NativeStrings.overlapEndpointsCtn_eq t⟩
  | .str_overlap_endpoints_replace, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_overlap_endpoints_replace t, NativeStrings.overlapEndpointsReplace_eq t⟩
  | .str_overlap_split_ctn, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_overlap_split_ctn t, NativeStrings.overlapSplitCtn_eq t⟩
  | .aci_norm, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_aci_norm t, NativeStrings.aciNorm_eq t⟩
  | .str_in_re_consume, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_in_re_consume t, NativeStrings.strInReConsume_eq t⟩
  | .str_in_re_concat_star_char, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_in_re_concat_star_char t, NativeStrings.strInReConcatStarChar_eq t⟩
  | .seq_eval_op, .cons t .nil, .nil =>
    ⟨NativeStrings.__eo_prog_seq_eval_op t, NativeStrings.seqEvalOp_eq t⟩
  -- rules whose side conditions compare large shared terms (`CoreRules.lean`)
  | .eq_resolve, .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_eq_resolve (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_eq_resolve_same, factAt_eq, factAt_eq]; rfl⟩
  | .and_intro, .nil, premises =>
    ⟨NativeStrings.__eo_prog_and_intro (.pf (conjunction (facts s premises))), by
      rw [NativeStrings.__eo_prog_and_intro_same, facts_eq]; rfl⟩
  | .arith_sum_ub, .nil, premises =>
    ⟨NativeStrings.__eo_prog_arith_sum_ub (.pf (conjunction (facts s premises))), by
      rw [NativeStrings.__eo_prog_arith_sum_ub_same, facts_eq]; rfl⟩
  | .instantiate, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_instantiate a1 (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_instantiate_same, factAt_eq]; rfl⟩
  | .skolemize, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_skolemize (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_skolemize_same, factAt_eq]; rfl⟩
  | .dt_cons_eq, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_dt_cons_eq a1, by
      rw [NativeStrings.__eo_prog_dt_cons_eq_same]; rfl⟩
  | .dt_collapse_selector, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_dt_collapse_selector a1, by
      rw [NativeStrings.__eo_prog_dt_collapse_selector_same]; rfl⟩
  | .dt_inst, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_dt_inst a1, by
      rw [NativeStrings.__eo_prog_dt_inst_same]; rfl⟩
  | .bv_sub_eliminate, .cons a1 (.cons a2 .nil), .nil =>
    ⟨NativeStrings.__eo_prog_bv_sub_eliminate a1 a2, by
      rw [NativeStrings.__eo_prog_bv_sub_eliminate_same]; rfl⟩
  | .bv_poly_norm_eq, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_bv_poly_norm_eq a1 (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_bv_poly_norm_eq_same, factAt_eq]; rfl⟩
  -- bit-vector rules computed by programs (`BvPrograms.lean`)
  | .bv_bitwise_slicing, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_bitwise_slicing a1, by
      rw [NativeStrings.__eo_prog_bv_bitwise_slicing_same]; rfl⟩
  | .bv_repeat_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_repeat_elim a1, by
      rw [NativeStrings.__eo_prog_bv_repeat_elim_same]; rfl⟩
  | .bv_smulo_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_bv_smulo_elim a1, by
      rw [NativeStrings.__eo_prog_bv_smulo_elim_same]; rfl⟩
  -- the core rules of the strings solver (`StringsCore.lean`)
  | .string_length_pos, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_string_length_pos a1, by
      rw [NativeStrings.__eo_prog_string_length_pos_same]; rfl⟩
  | .string_length_non_empty, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_string_length_non_empty (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_string_length_non_empty_same, factAt_eq]; rfl⟩
  | .concat_eq, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_concat_eq a1 (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_concat_eq_same, factAt_eq]; rfl⟩
  | .concat_unify, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_unify a1 (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_concat_unify_same, factAt_eq, factAt_eq]; rfl⟩
  | .concat_csplit, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_csplit a1 (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_concat_csplit_same, factAt_eq, factAt_eq]; rfl⟩
  | .concat_split, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_split a1 (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_concat_split_same, factAt_eq, factAt_eq]; rfl⟩
  | .concat_lprop, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_lprop a1 (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_concat_lprop_same, factAt_eq, factAt_eq]; rfl⟩
  | .concat_cprop, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_concat_cprop a1 (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_concat_cprop_same, factAt_eq, factAt_eq]; rfl⟩
  | .string_decompose, .cons a1 .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_string_decompose a1 (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_string_decompose_same, factAt_eq, factAt_eq]; rfl⟩
  | .string_code_inj, .cons a1 (.cons a2 .nil), .nil =>
    ⟨NativeStrings.__eo_prog_string_code_inj a1 a2, by
      rw [NativeStrings.__eo_prog_string_code_inj_same]; rfl⟩
  | .string_seq_unit_inj, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_string_seq_unit_inj (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_string_seq_unit_inj_same, factAt_eq]; rfl⟩
  | .re_inter, .nil, .cons n1 (.cons n2 .nil) =>
    ⟨NativeStrings.__eo_prog_re_inter (.pf (factAt s n1)) (.pf (factAt s n2)), by
      rw [NativeStrings.__eo_prog_re_inter_same, factAt_eq, factAt_eq]; rfl⟩
  | .re_unfold_pos, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_re_unfold_pos (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_re_unfold_pos_same, factAt_eq]; rfl⟩
  | .re_unfold_neg_concat_fixed, .cons a1 .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_re_unfold_neg_concat_fixed a1 (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_re_unfold_neg_concat_fixed_same, factAt_eq]; rfl⟩
  | .re_unfold_neg, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_re_unfold_neg (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_re_unfold_neg_same, factAt_eq]; rfl⟩
  | .string_ext, .nil, .cons n1 .nil =>
    ⟨NativeStrings.__eo_prog_string_ext (.pf (factAt s n1)), by
      rw [NativeStrings.__eo_prog_string_ext_same, factAt_eq]; rfl⟩
  | .string_eager_reduction, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_string_eager_reduction a1, by
      rw [NativeStrings.__eo_prog_string_eager_reduction_same]; rfl⟩
  | .str_in_re_eval, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_str_in_re_eval a1, by
      rw [NativeStrings.__eo_prog_str_in_re_eval_same]; rfl⟩
  | .re_loop_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_loop_elim a1, by
      rw [NativeStrings.__eo_prog_re_loop_elim_same]; rfl⟩
  | .re_eq_elim, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_eq_elim a1, by
      rw [NativeStrings.__eo_prog_re_eq_elim_same]; rfl⟩
  | .re_inter_inclusion, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_inter_inclusion a1, by
      rw [NativeStrings.__eo_prog_re_inter_inclusion_same]; rfl⟩
  | .re_union_inclusion, .cons a1 .nil, .nil =>
    ⟨NativeStrings.__eo_prog_re_union_inclusion a1, by
      rw [NativeStrings.__eo_prog_re_union_inclusion_same]; rfl⟩
  | .str_indexof_contains_concat_pre, .cons a (.cons b (.cons c (.cons d .nil))), .nil =>
    ⟨NativeStrings.__eo_prog_str_indexof_contains_concat_pre a b c d,
      NativeStrings.indexofContainsConcatPre_eq a b c d⟩
  | .str_substr_len_include, .cons a (.cons b (.cons c (.cons d .nil))), .cons i .nil =>
    ⟨NativeStrings.__eo_prog_str_substr_len_include a b c d (.pf (factAt s i)), by
      rw [NativeStrings.substrLenInclude_eq, factAt_eq]; rfl⟩
  | .str_substr_combine2, .cons t (.cons n₁ (.cons m₁ (.cons n₂ (.cons m₂ .nil)))),
      .cons i (.cons j (.cons k .nil)) =>
    ⟨substrCombine₂ t n₁ m₁ n₂ m₂ (factAt s i) (factAt s j) (factAt s k), by
      rw [substrCombine₂_eq, factAt_eq, factAt_eq, factAt_eq]; rfl⟩
  | r, args, ps => ⟨__eo_cmd_step_proven s r args ps, rfl⟩

private def scope : Term → Term → Term
  | .Stuck, _ => .Stuck
  | a, b => app2 .imp a b

private theorem scope_eq (a b : Term) : scope a b = __eo_prog_scope a (.pf b) := by
  cases a <;> rfl

private def scopeStep (s : CState) (a : Term) : CRule → CArgList → CIndexList → Term
  | .scope, .nil, .cons i .nil => scope a (factAt s i)
  | _, _, _ => .Stuck

private theorem scopeStep_eq (s : CState) (a : Term) (r : CRule) (args : CArgList) (ps : CIndexList) :
    scopeStep s a r args ps = __eo_cmd_step_pop_proven s r args a ps := by
  unfold scopeStep __eo_cmd_step_pop_proven
  split <;> split <;> simp_all [scope_eq, factAt_eq]

/-- Compute the fact that discharges a pushed assumption. -/
def stepPop (s : CState) (r : CRule) (args : CArgList) (a : Term) (ps : CIndexList) :
    { result : Term // result = __eo_cmd_step_pop_proven s r args a ps } :=
  ⟨scopeStep s a r args ps, scopeStep_eq s a r args ps⟩

end Telos.NativeRules
