import TelosProofs.Core.Theory.Strings.Lemmas
import Telos.Core.Theory.Strings.Reduce

/-! The reductions of the extended string functions that the solver and its
certificates build on nodes (`StringsReduce.reduceExtfCpc`) are the conclusions
of CPC's `string_reduction`. -/

namespace Telos.StringsReduce

open Eo Smtm SmtEval Node Template ScopedLemma StringsExtProof

private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : x >>= f = f x := rfl

private theorem id_pure {α : Type} (a : α) : (pure a : Id α) = a := rfl

private theorem boundVar_toEo (name : String) (T : TypeNode) :
    (Node.boundVar name T).toEo = Term.Var (Term.String (native_string_lit name)) T.toEo := by
  simp only [Node.toEo]

private theorem strConst_toEo (w : List Nat) : (Node.const (.string w)).toEo = Term.String w := by
  simp only [Node.toEo, Const.toEo]

private theorem typedNil_ty (op : UserOp) (x : Term) : typedNil op x = typedNilOfType op (termTy x) := rfl

private theorem termTy_intVar (s : native_String) :
    termTy (Term.Var (Term.String s) (Term.UOp UserOp.Int)) = .Int := by
  rw [termTy_var]
  simp [__eo_to_smt_type, __smtx_typeof_guard_wf, __smtx_type_wf, __smtx_type_wf_component, native_ite,
    native_and, __smtx_inhabited_type, __smtx_type_wf_rec]

private theorem termTy_occur_index_re (a b c : Term) :
    termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) a) b) c) =
      native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan)
        (native_ite (native_Teq (termTy c) .Int) .Int .None) .None) .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) a) b) c) =
    SmtTerm._at_strings_occur_index_re (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def]

private theorem termTy_occur_index (a b c : Term) :
    termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) a) b) c) =
      __smtx_typeof_str_indexof (termTy a) (termTy b) (termTy c) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) a) b) c) =
    SmtTerm._at_strings_occur_index (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def]

private theorem intArg_ty {x : Node} (h : intArg x = true) : termTy x.toEo = .Int := by
  rw [termTy_toEo, ← smtTypeF_eq]; exact of_decide_eq_true h

private theorem strArg_ty {x : Node} (h : strArg x = true) : termTy x.toEo = .Seq .Char := by
  rw [termTy_toEo, ← smtTypeF_eq]; exact of_decide_eq_true h

private theorem reArg_ty {x : Node} (h : reArg x = true) : termTy x.toEo = .RegLan := by
  rw [termTy_toEo, ← smtTypeF_eq]; exact of_decide_eq_true h

private theorem seqArg_ty {x : Node} (h : seqArg x = true) :
    ∃ E, termTy x.toEo = .Seq E ∧ simpleTy (.Seq E) = true := by
  rw [termTy_toEo, ← smtTypeF_eq]
  unfold seqArg at h
  split at h
  · exact ⟨_, by assumption, h⟩
  · contradiction

private theorem sameSeq_ty {x y : Node} (h : sameSeq x y = true) :
    ∃ E, termTy x.toEo = .Seq E ∧ termTy y.toEo = .Seq E ∧ simpleTy (.Seq E) = true := by
  unfold sameSeq at h
  rw [Bool.and_eq_true] at h
  obtain ⟨E, hE, hs⟩ := seqArg_ty h.1
  refine ⟨E, hE, ?_, hs⟩
  rw [termTy_toEo, ← smtTypeF_eq, of_decide_eq_true h.2, smtTypeF_eq, ← termTy_toEo, hE]

/-- The nil of a concatenation whose first element has a sequence type. -/
private theorem nil_concat [LogosFacts] {a : Term} {E : SmtType} (ha : termTy a = .Seq E)
    (hs : simpleTy (.Seq E) = true) :
    __eo_nil (.UOp .str_concat) (__eo_typeof a) = typedNilOfType .str_concat (.Seq E) := by
  have hn : __smtx_typeof (__eo_to_smt a) ≠ .None := by
    change termTy a ≠ .None; rw [ha]; simp
  have hrt := eoOfSmt_simple hs
  have hty : __eo_typeof a = TypeNode.eoOfSmt (.Seq E) :=
    LogosFacts.eo_typeof_of_smt a _ hn (by rw [hrt]; exact LogosFacts.seq_type_wf _ _ hn ha)
      (by rw [hrt]; exact ha)
  rw [hty]
  by_cases hE : E = .Char
  · subst hE
    simp [TypeNode.eoOfSmt, TypeNode.ofSmt, TypeNode.toEo, __eo_nil, __eo_nil_str_concat, __seq_empty,
      typedNilOfType]
  · rw [AciProof.nil_str_seq hE hrt, AciProof.typedNil_seq hE]

/-! ### The replacement word of `str.update` -/

/-- The innermost head of a curried application. -/
private def spineHead : Term → Term
  | .Apply f _ => spineHead f
  | t => t

/-- A head under which a term is neither a string nor a sequence value. -/
private def headSafe : Term → Bool
  | .UOp op => op != .seq_unit && op != .str_concat
  | .UConst _ _ => true
  | .__eo_List_cons => true
  | .__eo_List_nil => true
  | _ => false

private theorem spineHead_foldl (h : Term) (xs : List Term) :
    spineHead (xs.foldl Term.Apply h) = spineHead h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

/-- A term with a safe head has no value length of one. -/
private theorem valueLen_ne_one {s : Term} (hs : s ≠ .Stuck) (h : headSafe (spineHead s) = true) :
    __eo_is_eq (__str_value_len s) (.Numeral 1) = .Boolean false := by
  have hstr : __eo_is_str s = .Boolean false := by
    cases s <;> simp_all [__eo_is_str, __eo_is_str_internal, spineHead, headSafe, native_and, native_not,
      native_teq]
  have hseq : __is_seq_const s = .Boolean false := by
    unfold __is_seq_const
    split
    · contradiction
    · simp [spineHead, headSafe] at h
    · unfold __is_seq_const_rec
      split
      · contradiction
      · simp [spineHead, headSafe] at h
      · simp [spineHead, headSafe] at h
      · rfl
  unfold __str_value_len
  split
  · contradiction
  · simp [spineHead, headSafe] at h
  · simp [hstr, hseq, __eo_ite, __eo_requires, __eo_is_eq, native_ite, native_teq, native_and, native_not]

/-- The shapes whose terms have safe heads. -/
private def shapeSafe : AppShape → Bool
  | .spine h _ => headSafe (spineHead h)
  | .rightAssocNil op _ | .typedList op | .binder op => op != .seq_unit && op != .str_concat
  | .binderList | .none => true

private theorem shape_head {s : AppShape} (h : shapeSafe s = true) (xs : List Term)
    (hne : s.toEo xs ≠ .Stuck) : headSafe (spineHead (s.toEo xs)) = true := by
  cases s with
  | spine hd a =>
    simp only [AppShape.toEo] at hne ⊢
    split at hne
    · rename_i ha
      simp only [ha, ite_true, spineHead_foldl]; exact h
    · contradiction
  | rightAssocNil op nil =>
    simp only [AppShape.toEo] at hne ⊢
    split at hne
    · rename_i hl
      simp only [hl, ite_true]
      match xs, hl with
      | x :: _, _ => simpa [eoRightAssocNil, eoApp2, spineHead, headSafe, shapeSafe] using h
    · contradiction
  | typedList op =>
    simp only [AppShape.toEo] at hne ⊢
    split at hne
    · rename_i hl
      simp only [hl, ite_true]; simpa [eoApp1, spineHead, headSafe, shapeSafe] using h
    · contradiction
  | binderList =>
    simp only [AppShape.toEo]
    cases xs <;> simp [eoList, spineHead, headSafe]
  | binder op =>
    simp only [shapeSafe] at h
    rcases xs with _ | ⟨vs, _ | ⟨body, _ | ⟨p, _ | _⟩⟩⟩ <;>
      simp_all [AppShape.toEo, eoApp2, spineHead, headSafe]
  | none => simp [AppShape.toEo] at hne

private theorem kind_safe (k : Kind) (h1 : k ≠ .SEQ_UNIT) (h2 : k ≠ .STRING_CONCAT) :
    shapeSafe k.eoShape = true := by
  cases k <;> simp_all [Kind.eoShape, shapeSafe, headSafe, spineHead]

private theorem knownHead_head {y : Node} (h : knownHead y = true) (hy : y.toEo ≠ .Stuck) :
    headSafe (spineHead y.toEo) = true := by
  unfold knownHead at h
  split at h
  · simp [Node.toEo, spineHead, headSafe]
  · simp [skolem_toEo, SkolemId.toEo, SkolemId.eoShape, AppShape.toEo, Arity.accepts, spineHead, headSafe]
  · rename_i k cs
    rw [Node.toEo_app] at hy ⊢
    simp only [bne_iff_ne, ne_eq, Bool.and_eq_true] at h
    exact shape_head (kind_safe k h.1 h.2) _ hy
  · rw [Node.toEo_app] at hy ⊢
    exact shape_head (by simp [Op.eoShape, nodeEoShape, shapeSafe, Node.toEo, spineHead, headSafe]) _ hy
  · contradiction

private theorem knownHead_oneWord {y : Node} (h : knownHead y = true) : oneWord y = false := by
  unfold knownHead at h
  split at h <;> first | contradiction | (unfold oneWord; split <;> simp_all)

private theorem notUnit_ne {c : Node} (h : notUnit c = true) (e : Term) :
    c.toEo ≠ .Apply (.UOp .seq_unit) e := by
  intro hc
  unfold notUnit at h
  split at h
  · simp [Node.toEo, Const.toEo] at hc
  · rename_i cs
    rw [Node.toEo_app] at hc
    simp only [Op.eoShape, Kind.eoShape, AppShape.toEo] at hc
    split at hc
    · rename_i hl
      match hcs : cs.toList.map Node.toEo, hl with
      | x :: _, _ => rw [hcs] at hc; simp [eoRightAssocNil, eoApp2] at hc
    · contradiction
  · have hs := knownHead_head h (by rw [hc]; simp)
    rw [hc] at hs
    simp [spineHead, headSafe] at hs

/-- CPC's choice of the replacement word of `str.update` is the reduction's. -/
private theorem upd_valueLen {y : Node} (h : updWordOk y = true) (hy : y.toEo ≠ .Stuck) :
    __eo_is_eq (__str_value_len y.toEo) (.Numeral 1) = .Boolean (oneWord y) := by
  unfold updWordOk at h
  split at h
  · rename_i w
    simp only [Node.toEo, Const.toEo]
    rcases w with _ | ⟨c, _ | ⟨d, w⟩⟩ <;>
      simp [__str_value_len, __eo_ite, __eo_is_str, __eo_is_str_internal, __eo_len, native_str_len,
        __eo_is_eq, oneWord, native_ite, native_teq, native_and, native_not]
    all_goals norm_cast
  · simp [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, __str_value_len,
      __eo_is_eq, oneWord, native_teq, native_and, native_not]
  · rename_i c rest
    have hne := notUnit_ne h
    have hrec : ∀ T, __is_seq_const (Term.Apply (Term.Apply (Term.UOp .str_concat) c.toEo) T) = .Boolean false := by
      intro T
      simp only [__is_seq_const]
      unfold __is_seq_const_rec
      split <;> simp_all
    rw [Node.toEo_app] at hy ⊢
    rcases rest with _ | ⟨r, rest⟩
    · simp [Op.eoShape, Kind.eoShape, AppShape.toEo] at hy
    · simp only [Op.eoShape, Kind.eoShape, AppShape.toEo, List.map_cons, List.length_cons,
        List.headD_cons, eoRightAssocNil, eoApp2, Nat.le_add_left, ite_true]
      simp [__str_value_len, hrec, __eo_ite, __eo_is_str, __eo_is_str_internal, __eo_requires, __eo_is_eq,
        oneWord, native_ite, native_teq, native_and, native_not]
  · rw [knownHead_oneWord h]
    exact valueLen_ne_one hy (knownHead_head h hy)

/-- A sequence type that the translation reads back. -/
private def seqTyOk : SmtType → Bool
  | .Seq E => simpleTy (.Seq E)
  | _ => false

private theorem nil_concat' [LogosFacts] {a : Term} (h : seqTyOk (termTy a) = true) :
    __eo_nil (.UOp .str_concat) (__eo_typeof a) = typedNilOfType .str_concat (termTy a) := by
  unfold seqTyOk at h
  split at h
  · rename_i E hE
    rw [nil_concat hE h, hE]
  · contradiction

private theorem typedNil_seq_ne (E : SmtType) : typedNilOfType .str_concat (.Seq E) ≠ .Stuck := by
  cases E <;> simp [typedNilOfType]

private theorem typedNil_plus_int : typedNilOfType .plus .Int = .Numeral 0 := rfl
private theorem typedNil_mult_int : typedNilOfType .mult .Int = .Numeral 1 := rfl
private theorem typedNil_str : typedNilOfType .str_concat (.Seq .Char) = .String [] := rfl

private theorem toEo_ne_of_ty {x : Node} {T : SmtType} (h : termTy x.toEo = T) (hT : T ≠ .None) :
    x.toEo ≠ .Stuck := fun hs => by rw [hs, termTy_stuck] at h; exact hT h.symm

set_option hygiene false in
/-- Unfold a reduction and Logos's predicate, and compare them. -/
local macro "reduction_tac" : tactic => `(tactic| (
  simp only [reduceExtfCpc, reduceExtf, purifySkolem, cpcSkolems, Id.run, id_bind, Reduce.prefix_,
    Reduce.suffixRem, Reduce.firstCtn, Reduce.skolem, Node.isConst, caseConv, ite_false,
    Bool.false_eq_true, id_pure] at he
  cases he
  refine ⟨_, rfl, ?_⟩
  simp only [Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts]
  simp only [__str_reduction_pred]
  simp [*, mkNode, eqNode, notNode, Node.mkBoundedForall, Node.toEo_app, Op.eoShape, Kind.eoShape,
    AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, indexVar, ReUnfold.indexVar, mkLen,
    Reduce.sub, Reduce.substr, Reduce.ite, Reduce.and, Reduce.add, Reduce.concat, Reduce.contains,
    Reduce.firstOccurrence, intConst, lengthVar, emptyWord, eoList, boundVar_toEo, const_int_toEo,
    strConst_toEo, TypeNode.toEo, StringsLemma.purify_toEo, applyUF, skolem_toEo, SkolemId.toEo,
    SkolemId.eoShape, nodeEoShape, isFnSkolemTerm, typedNil_ty, typedNil_plus_int, typedNil_mult_int,
    typedNil_str, termTy_intVar, Node.isConst,
    termTy_numeral, termTy_neg, termTy_plus, termTy_mult, termTy_str_to_code, termTy_str_substr,
    termTy_purify, termTy_str_len, termTy_str_from_int, termTy_str_to_int, termTy_str_indexof,
    termTy_str_indexof_re, termTy_occur_index_re, termTy_occur_index, __smtx_typeof_str_indexof,
    termTy_re_diff, termTy_str_to_re, termTy_string, native_string_valid,
    __smtx_typeof_arith_overload_op_2, __smtx_typeof_str_substr, __smtx_typeof_seq_op_1_ret,
    native_ite, native_Teq, native_teq, nil_concat', seqTyOk, typedNil_seq_ne, mkApp, ne_eq, reduceCtorEq, id_pure,
    not_false_eq_true]))

set_option linter.unusedSimpArgs false in
/-- The reduction of `t`, without the equality of `t` with its purification
skolem, is Logos's `$str_reduction_pred` of `t`. -/
theorem pred_eq [LogosFacts] {t F : Node} (he : reduceExtfCpc t = some F) (hok : argsOk t = true) :
    ∃ red, F = Reduce.and #[red, eqNode t (mkPurifySkolem t)] ∧ __str_reduction_pred t.toEo = red.toEo := by
  unfold argsOk at hok
  split at hok
  case h_6 x y =>
    obtain ⟨E, hx, hy, hs⟩ := sameSeq_ty hok
    reduction_tac
  case h_7 x y =>
    simp only [Bool.and_eq_true] at hok
    have hx := strArg_ty hok.1
    have hy := strArg_ty hok.2
    reduction_tac
  case h_10 x =>
    have hx := strArg_ty hok
    reduction_tac
  case h_12 x r z =>
    simp only [Bool.and_eq_true] at hok
    have hx := strArg_ty hok.1.1
    have hr := reArg_ty hok.1.2
    have hz := strArg_ty hok.2
    reduction_tac
  case h_13 x r z =>
    simp only [Bool.and_eq_true] at hok
    have hx := strArg_ty hok.1.1
    have hr := reArg_ty hok.1.2
    have hz := strArg_ty hok.2
    reduction_tac
  case h_1 x n l =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨E, hx, hs⟩ := seqArg_ty hok.1.1.1
    have hn := intArg_ty hok.1.1.2
    have hl := intArg_ty hok.1.2
    obtain ⟨-, hemp, hempS⟩ := StringsLemma.emptyOk_eo hok.2
    have hxs := toEo_ne_of_ty hx (by simp)
    have hns := toEo_ne_of_ty hn (by simp)
    have hls := toEo_ne_of_ty hl (by simp)
    reduction_tac
  case h_2 x n y =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨E, hx, hy, hs⟩ := sameSeq_ty hok.1.1
    have hn := intArg_ty hok.1.2
    have hxs := toEo_ne_of_ty hx (by simp)
    have hys := toEo_ne_of_ty hy (by simp)
    have hns := toEo_ne_of_ty hn (by simp)
    have hw := upd_valueLen hok.2 hys
    cases hb : oneWord y <;> (rw [hb] at hw; reduction_tac)
  case h_4 x y n =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨E, hx, hy, hs⟩ := sameSeq_ty hok.1.1
    have hn := intArg_ty hok.1.2
    obtain ⟨-, hemp, hempS⟩ := StringsLemma.emptyOk_eo hok.2
    have hxs := toEo_ne_of_ty hx (by simp)
    have hys := toEo_ne_of_ty hy (by simp)
    have hns := toEo_ne_of_ty hn (by simp)
    reduction_tac
  case h_5 x y z =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨E, hx, hy, hs⟩ := sameSeq_ty hok.1.1
    obtain ⟨E', hx', hz, -⟩ := sameSeq_ty hok.1.2
    obtain rfl : E' = E := by rw [hx] at hx'; cases hx'; rfl
    obtain ⟨-, hemp, hempS⟩ := StringsLemma.emptyOk_eo hok.2
    have hxs := toEo_ne_of_ty hx (by simp)
    have hys := toEo_ne_of_ty hy (by simp)
    have hzs := toEo_ne_of_ty hz (by simp)
    clear hx'
    reduction_tac
  case h_11 x y z =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨E, hx, hy, hs⟩ := sameSeq_ty hok.1.1
    obtain ⟨E', hx', hz, -⟩ := sameSeq_ty hok.1.2
    obtain rfl : E' = E := by rw [hx] at hx'; cases hx'; rfl
    obtain ⟨-, hemp, hempS⟩ := StringsLemma.emptyOk_eo hok.2
    have hxs := toEo_ne_of_ty hx (by simp)
    have hys := toEo_ne_of_ty hy (by simp)
    have hzs := toEo_ne_of_ty hz (by simp)
    clear hx'
    reduction_tac
  case h_3 x n =>
    simp only [Bool.and_eq_true] at hok
    obtain ⟨E, hx, hs⟩ := seqArg_ty hok.1
    have hn := intArg_ty hok.2
    have hxs := toEo_ne_of_ty hx (by simp)
    have hns := toEo_ne_of_ty hn (by simp)
    reduction_tac
  case h_8 x =>
    obtain ⟨E, hx, hs⟩ := seqArg_ty hok
    reduction_tac
  case h_9 n =>
    have hn := intArg_ty hok
    reduction_tac
  case h_14 x =>
    have hx := strArg_ty hok
    reduction_tac
  case h_15 x =>
    have hx := strArg_ty hok
    reduction_tac
  case h_16 x r n =>
    simp only [Bool.and_eq_true] at hok
    have hx := strArg_ty hok.1.1
    reduction_tac
  all_goals contradiction

/-- `string_reduction` concludes the reduction of `t`. -/
theorem reduction_provesEq [LogosFacts] {t n m : Node} (h : (StaticProc.stringReduction t).Ok n m) :
    ProvesEq ((StaticProc.stringReduction t).cmds n m) n m := by
  obtain ⟨rfl, he, hok, hm⟩ := h
  unfold ok at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨ht, hcl⟩, hargs⟩ := hok
  obtain ⟨red, rfl, hred⟩ := pred_eq he hargs
  have hA : (Reduce.and #[red, t.eqNode t.mkPurifySkolem]).toEo =
      .Apply (.Apply (.UOp .and) red.toEo)
        (.Apply (.Apply (.UOp .and) (t.eqNode t.mkPurifySkolem).toEo) (.Boolean true)) :=
    and2_toEo red _
  have hred_ne : red.toEo ≠ .Stuck := by
    intro hs
    rw [smtTypeF_eq, ← termTy_toEo, hA, hs, termTy_and, termTy_stuck] at hm
    simp [boolTy2, native_ite, native_Teq] at hm
  rw [smtTypeF_eq] at hm
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hm
  · change t.smtType ≠ .None
    rwa [← smtTypeF_eq]
  show __eo_prog_string_reduction _ = _
  rw [__eo_prog_string_reduction.eq_2 _ (neStuck ht), QuantFreeVars.closed_substitute hcl, requires_true, hred,
    hA, eq_toEo, StringsLemma.purify_toEo, mkApp (by simp) hred_ne, mkApp (by simp) (by simp)]

open StringsInference

/-- The containment reduction uses an index and two purified substrings.
The type of the prefix determines the nil of the concatenation. -/
theorem contains_provesEq [LogosFacts] {x y n m : Node}
    (h : (StaticProc.stringContains x y).Ok n m) :
    ProvesEq ((StaticProc.stringContains x y).cmds n m) n m := by
  obtain ⟨rfl, rfl, hxy, ht, hm⟩ := h
  obtain ⟨E, hx, hy, hs⟩ := sameSeq_ty hxy
  rw [smtTypeF_eq] at ht hm
  refine provesEq_lemma (cmdTranslationOk_of_args ⟨?_, trivial⟩) ?_ hm
  · change (Reduce.contains x y).smtType ≠ .None
    rw [ht]; simp
  show __eo_prog_string_eager_reduction _ = _
  have he : (Reduce.contains x y).toEo = .Apply (.Apply (.UOp .str_contains) x.toEo) y.toEo :=
    toEo_spine2 rfl _ _
  rw [he, __eo_prog_string_eager_reduction.eq_2 _ (by simp), __mk_str_eager_reduction.eq_4]
  simp [eagerContainsCpc, reduceContainsPos, cpcSkolems, Id.run, id_bind, id_pure, Reduce.firstCtn,
    Reduce.prefix_, Reduce.suffixRem, Reduce.skolem, Node.isConst, Reduce.concat, Reduce.substr,
    Reduce.sub, Reduce.add, mkLen, intConst, mkNode, eqNode, notNode, Node.toEo_app, Op.eoShape,
    Kind.eoShape, AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, const_int_toEo,
    StringsLemma.purify_toEo, typedNil_ty, typedNil_plus_int, termTy_numeral, termTy_str_substr,
    termTy_purify, termTy_str_len, termTy_str_indexof, __smtx_typeof_str_indexof, __smtx_typeof_str_substr,
    __smtx_typeof_seq_op_1_ret, native_ite, native_Teq, hx, hy, hs, nil_concat', seqTyOk, typedNil_seq_ne,
    mkApp]

/-- The solver uses the prefix direction of `string_decompose`. -/
theorem decompose_provesEq [LogosFacts] {x k n m : Node}
    (h : (StaticProc.stringDecompose x k).Ok n m) :
    ProvesEq ((StaticProc.stringDecompose x k).cmds n m) n m := by
  obtain ⟨rfl, rfl, hseq, hk, hp, hq, hc, hpcl, hqcl⟩ := h
  obtain ⟨E, hx, hs⟩ := seqArg_ty hseq
  have hks := neStuck (a := k) (by rw [hk]; simp)
  rw [smtTypeF_eq] at hk hp hq hc
  have hb : termTy (.Boolean false) ≠ .None := by rw [termTy_boolean]; simp
  refine provesEq_scoped2 (cmdTranslationOk_of_args ⟨hb, trivial⟩) hp hpcl hq hqcl ?_ hc
  show __eo_prog_string_decompose (.Boolean false) (Proof.pf (nonneg k).toEo) (Proof.pf (bound x k).toEo) = _
  have he : ∀ a b, (mkNode .GEQ #[a, b]).toEo = .Apply (.Apply (.UOp .geq) a.toEo) b.toEo :=
    fun _ _ => toEo_spine2 rfl _ _
  rw [nonneg, bound, he, he, intConst, const_int_toEo, mkLen,
    show (mkNode .STRING_LENGTH #[x]).toEo = .Apply (.UOp .str_len) x.toEo from toEo_spine1 rfl _,
    __eo_prog_string_decompose.eq_2 _ _ _ _ (by simp), eqSelf hks, requires_true, AciProof.eo_ite_false]
  have hk' : termTy k.toEo = .Int := hk
  simp [decompose, Reduce.substr, Reduce.sub, mkLen, intConst, mkNode, eqNode, andNode, Node.toEo_app,
    Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts, Nil.eval, eoRightAssocNil, eoApp2, const_int_toEo,
    StringsLemma.purify_toEo, typedNil_ty, termTy_numeral, termTy_str_substr, termTy_purify,
    __smtx_typeof_str_substr, hx, hk', hs, nil_concat', seqTyOk, typedNil_seq_ne, mkApp]

end Telos.StringsReduce
