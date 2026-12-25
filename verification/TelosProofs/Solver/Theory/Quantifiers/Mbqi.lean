import TelosProofs.Core.Node.CheckedTypeSound
import TelosProofs.Solver.Theory.Model
import TelosProofs.Solver.Frontend
import TelosProofs.Preprocess.Preprocess
import Telos.Solver.Prop.PropEngine

/-!
# MBQI model certificates

Specialization preserves evaluation when the ground query's constants take
the values of the original binders. The source and query models may have
different constant assignments. Function applications in the query are
expanded from the source model's tables.

The ground refutation then rules out every assignment to the binders. The
SAT certificate for the original assertions checks this in the model that
the solver returns.
-/

open Eo Smtm SmtEval

namespace Telos.Solver.Quantifiers.Mbqi

set_option linter.unusedSimpArgs false

private noncomputable abbrev value (N : SmtModel) (t : Node) : SmtValue := __smtx_model_eval N t.toSmt

/-! ## Evaluation of specialized function tables -/

private theorem evalBvLiteral (N : SmtModel) (w v : Int) :
    value N (.const (.bitVector w v)) = .Binary w v := by
  simp only [value, Node.toSmt, Node.toEo, Const.toEo, __eo_to_smt]
  rw [__smtx_model_eval.eq_def]

private theorem scalarNode_value (N : SmtModel) {v : MVal} {t : Node}
    (h : scalarNode v = some t) : value N t = toVal v := by
  cases v <;> simp only [scalarNode, Option.some.injEq, reduceCtorEq] at h
  · subst t
    exact evalsTo_const _ _
  · subst t
    simpa [value, Node.toSmt, Node.toEo, Const.toEo, toVal] using eval_numeral_term N _
  · subst t
    simpa [value, Node.toSmt, Node.toEo, Const.toEo, toVal, native_rat_to_real] using eval_rational_term N _
  · subst t
    exact evalBvLiteral N _ _

private theorem scalarNode_notRe {v : MVal} {t : Node} (h : scalarNode v = some t) :
    ∀ r, toVal v ≠ .RegLan r := by
  cases v <;> simp_all [scalarNode, toVal]

private theorem eval_eqNode (N : SmtModel) (a b : Node) :
    value N (Node.eqNode a b) = __smtx_model_eval_eq (value N a) (value N b) := by
  change __smtx_model_eval N (Node.app (.kind .EQUAL) #[a, b]).toSmt = _
  rw [toSmt_bin (k := .EQUAL) (op := UserOp.eq) rfl (by rfl)]
  exact eval_eq' _ _ _

private theorem eval_iteNode (N : SmtModel) (a b c : Node) :
    value N (Node.mkNode .ITE #[a, b, c]) = __smtx_model_eval_ite (value N a) (value N b) (value N c) := by
  change __smtx_model_eval N (Node.app (.kind .ITE) #[a, b, c]).toSmt = _
  rw [toSmt_tern (k := .ITE) (op := UserOp.ite) rfl (by rfl)]
  exact eval_ite' _ _ _ _

private theorem evalTableCases [LogosFacts] (N : SmtModel) (a : Node)
    (compile : MVal → Option Node) (f : MVal → SmtValue)
    (sound : ∀ v q, compile v = some q → value N q = f v)
    (d : Node) :
    ∀ (entries : List (MVal × MVal)) (out : Node),
      tableCases compile a d entries = some out →
      value N out = match entries.find? (fun (k, _) => native_veq (toVal k) (value N a)) with
        | none => value N d
        | some (_, v) => f v
  | [], out, h => by
    have e : some d = some out := h
    cases e
    rfl
  | (k, v) :: entries, out, h => by
    cases hk : scalarNode k with
    | none => simp [tableCases, hk] at h
    | some key =>
      cases hb : compile v with
      | none => simp [tableCases, hk, hb] at h
      | some branch =>
        cases hr : tableCases compile a d entries with
        | none => simp [tableCases, hk, hb, hr] at h
        | some rest =>
          have he : Node.mkNode .ITE #[Node.eqNode key a, branch, rest] = out := by
            simpa [tableCases, hk, hb, hr] using h
          subst out
          rw [eval_iteNode, eval_eqNode, scalarNode_value N hk,
            eval_eq_of_not_reglan _ _ (scalarNode_notRe hk), sound _ _ hb,
            evalTableCases N a compile f sound d entries rest hr]
          simp only [List.find?_cons]
          cases native_veq (toVal k) (value N a) <;> rfl

private theorem tableTerm_sound [LogosFacts] (M : Model) (N Q : SmtModel) (hf : N.nativeFuns = tableFun M) :
    ∀ (args : List Node) (f : MVal) (t : Node),
      (∀ a ∈ args, value Q a ≠ .NotValue) → tableTerm M args f = some t →
      value Q t = (args.map (value Q)).foldl (__smtx_model_eval_apply N) (toVal f)
  | [], _, _, _, h => scalarNode_value Q h
  | a :: args, f, t, hva, h => by
    cases f <;> simp only [tableTerm, reduceCtorEq] at h
    rename_i fid dom rng
    cases ht : M.funs[fid]? with
    | none => simp [ht] at h
    | some table =>
      rw [ht] at h
      change (if table.dom != dom || table.rng != rng then none else
        (tableTerm M args table.default).bind
          (fun d => tableCases (tableTerm M args) a d table.entries)) = some t at h
      split at h
      · cases h
      · rename_i hm
        have hd : table.dom = dom ∧ table.rng = rng := by simpa using hm
        obtain ⟨rfl, rfl⟩ := hd
        change (tableTerm M args table.default).bind
          (fun d => tableCases (tableTerm M args) a d table.entries) = some t at h
        obtain ⟨d, hdef, hcases⟩ := Option.bind_eq_some_iff.1 h
        have hv := hva a (by simp)
        have hr : ∀ b ∈ args, value Q b ≠ .NotValue := fun b hb => hva b (by simp [hb])
        rw [evalTableCases Q a (tableTerm M args)
          (fun v => (args.map (value Q)).foldl (__smtx_model_eval_apply N) (toVal v))
          (fun v t ht => tableTerm_sound M N Q hf args v t hr ht) d _ _ hcases]
        rw [tableTerm_sound M N Q hf args table.default d hr hdef]
        simp only [List.map_cons, List.foldl]
        have happ : __smtx_model_eval_apply N (toVal (.fn fid table.dom table.rng)) (value Q a) =
            native_eval_fun_apply N ((fid : ℝ) + 1) (tyS table.dom.val) (tyS table.rng.val) (value Q a) := by
          simp only [toVal]
          generalize value Q a = w at hv ⊢
          cases w <;> simp_all [__smtx_model_eval_apply]
        rw [happ]
        have hne : ((fid : ℝ) + 1) ≠ native_default_fun_id := by
          simp only [native_default_fun_id]
          positivity
        have hex : ∃ j : Nat, ((fid : ℝ) + 1) = (j : ℝ) + 1 := ⟨fid, rfl⟩
        have hid : ∀ e : (∃ j : Nat, ((fid : ℝ) + 1) = (j : ℝ) + 1),
            Classical.choose e = fid := by
          intro e
          have h := Classical.choose_spec e
          have h' : ((Classical.choose e : ℕ) : ℝ) = fid := by linarith
          exact_mod_cast h'
        simp only [native_eval_fun_apply, model_fun_lookup, hne, ↓reduceIte, hf, tableFun,
          hex, ↓reduceDIte, hid, ht, and_self]
        have hp : (fun (p : MVal × MVal) => decide (toVal p.1 = value Q a)) =
            (fun p => native_veq (toVal p.1) (value Q a)) := rfl
        rw [hp]
        cases table.entries.find? _ <;> rfl

/-! ## Specialization preserves evaluation -/

private abbrev Related (N Q : SmtModel) (a b : Node) : Prop :=
  a.smtTypeF = b.smtTypeF ∧ value N a = value Q b

private theorem unaryCongr (N Q : SmtModel) {k : Kind} {op : UserOp} {xs ys : List Node}
    (hk : k.eoShape = .spine (.UOp op) (.exactly 1))
    (evalOp : SmtValue → SmtValue)
    (hop : ∀ (S : SmtModel) (x : Node),
      __smtx_model_eval S (__eo_to_smt (eoApp1 op x.toEo)) = evalOp (value S x))
    (h : List.Forall₂ (Related N Q) xs ys) :
    value N (Node.mkNode k xs.toArray) = value Q (Node.mkNode k ys.toArray) := by
  cases h with
  | nil => simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo, Arity.accepts] <;> rfl
  | @cons a b _ _ hxy hrest =>
    cases hrest with
    | nil =>
      change __smtx_model_eval N (Node.app (.kind k) #[a]).toSmt =
        __smtx_model_eval Q (Node.app (.kind k) #[b]).toSmt
      rw [toSmt_un hk (by rfl), toSmt_un hk (by rfl)]
      change __smtx_model_eval N (__eo_to_smt (eoApp1 op a.toEo)) =
        __smtx_model_eval Q (__eo_to_smt (eoApp1 op b.toEo))
      rw [hop, hop, hxy.2]
    | cons _ _ =>
      simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo, Arity.accepts] <;> rfl

private theorem binaryCongr (N Q : SmtModel) {k : Kind} {op : UserOp} {xs ys : List Node}
    (hk : k.eoShape = .spine (.UOp op) (.exactly 2))
    (evalOp : SmtValue → SmtValue → SmtValue)
    (hop : ∀ (S : SmtModel) (x y : Node),
      __smtx_model_eval S (__eo_to_smt (eoApp2 op x.toEo y.toEo)) = evalOp (value S x) (value S y))
    (h : List.Forall₂ (Related N Q) xs ys) :
    value N (Node.mkNode k xs.toArray) = value Q (Node.mkNode k ys.toArray) := by
  cases h with
  | nil => simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo, Arity.accepts] <;> rfl
  | @cons a b _ _ hxy hrest =>
    cases hrest with
    | nil => simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo, Arity.accepts] <;> rfl
    | @cons c d _ _ hzw hrest =>
      cases hrest with
      | nil =>
        change __smtx_model_eval N (Node.app (.kind k) #[a, c]).toSmt =
          __smtx_model_eval Q (Node.app (.kind k) #[b, d]).toSmt
        rw [toSmt_bin hk (by rfl), toSmt_bin hk (by rfl)]
        change __smtx_model_eval N (__eo_to_smt (eoApp2 op a.toEo c.toEo)) =
          __smtx_model_eval Q (__eo_to_smt (eoApp2 op b.toEo d.toEo))
        rw [hop, hop, hxy.2, hzw.2]
      | cons _ _ =>
        simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo, Arity.accepts] <;> rfl

private theorem iteCongr (N Q : SmtModel) {xs ys : List Node}
    (h : List.Forall₂ (Related N Q) xs ys) :
    value N (Node.mkNode .ITE xs.toArray) = value Q (Node.mkNode .ITE ys.toArray) := by
  match h with
  | @List.Forall₂.cons _ _ _ a b _ _ ha
      (@List.Forall₂.cons _ _ _ c d _ _ hb (@List.Forall₂.cons _ _ _ e f _ _ hc .nil)) =>
    change value N (Node.mkNode .ITE #[a, c, e]) = value Q (Node.mkNode .ITE #[b, d, f])
    rw [eval_iteNode, eval_iteNode, ha.2, hb.2, hc.2]
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, Kind.eoShape, AppShape.toEo, Arity.accepts] <;> rfl

private theorem chainCongr (N Q : SmtModel) (op : UserOp) (nx ny : Term)
    (evalOp : SmtValue → SmtValue → SmtValue)
    (hop : ∀ (S : SmtModel) (x y : Term),
      __smtx_model_eval S (__eo_to_smt (eoApp2 op x y)) =
        evalOp (__smtx_model_eval S (__eo_to_smt x)) (__smtx_model_eval S (__eo_to_smt y)))
    (hn : __smtx_model_eval N (__eo_to_smt nx) = __smtx_model_eval Q (__eo_to_smt ny)) :
    ∀ {xs ys : List Node}, List.Forall₂ (Related N Q) xs ys →
      __smtx_model_eval N (__eo_to_smt (eoRightAssocNil op nx (xs.map Node.toEo))) =
      __smtx_model_eval Q (__eo_to_smt (eoRightAssocNil op ny (ys.map Node.toEo)))
  | [], [], .nil => hn
  | _ :: _, _ :: _, .cons hd ht => by
    simp only [List.map_cons, eoRightAssocNil]
    rw [hop, hop]
    exact congrArg₂ evalOp hd.2 (chainCongr N Q op nx ny evalOp hop hn ht)

private theorem chainKindCongr (N Q : SmtModel) {k : Kind} {op : UserOp} {nil : Nil} {xs ys : List Node}
    (hk : k.eoShape = .rightAssocNil op nil)
    (evalOp : SmtValue → SmtValue → SmtValue)
    (hop : ∀ (S : SmtModel) (x y : Term),
      __smtx_model_eval S (__eo_to_smt (eoApp2 op x y)) =
        evalOp (__smtx_model_eval S (__eo_to_smt x)) (__smtx_model_eval S (__eo_to_smt y)))
    (hn : ∀ (x y : Node), x.smtTypeF = y.smtTypeF →
      __smtx_model_eval N (__eo_to_smt (nil.eval op x.toEo)) =
        __smtx_model_eval Q (__eo_to_smt (nil.eval op y.toEo)))
    (h : List.Forall₂ (Related N Q) xs ys) :
    value N (Node.mkNode k xs.toArray) = value Q (Node.mkNode k ys.toArray) := by
  match h with
  | .nil | .cons _ .nil =>
    simp [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo] <;> rfl
  | .cons hd (.cons h₂ hr) =>
    simp only [value, Node.mkNode, Node.toSmt, Node.toEo_app, Op.eoShape, hk, AppShape.toEo,
      List.toList_toArray, List.length_map, List.length_cons, List.headD_cons, List.map_cons,
      Nat.add_le_add_iff_right, Nat.le_add_left, ↓reduceIte]
    exact chainCongr N Q op _ _ evalOp hop (hn _ _ hd.1) (.cons hd (.cons h₂ hr))

private theorem nilArithmetic (N Q : SmtModel) (op : UserOp) (ho : op = .plus ∨ op = .mult)
    (x y : Node) (ht : x.smtTypeF = y.smtTypeF) :
    __smtx_model_eval N (__eo_to_smt (Nil.typed.eval op x.toEo)) =
      __smtx_model_eval Q (__eo_to_smt (Nil.typed.eval op y.toEo)) := by
  rw [Node.smtTypeF_eq, Node.smtTypeF_eq] at ht
  change __smtx_typeof (__eo_to_smt x.toEo) = __smtx_typeof (__eo_to_smt y.toEo) at ht
  simp only [Nil.eval, typedNil, ht]
  rcases ho with rfl | rfl <;> cases __smtx_typeof (__eo_to_smt y.toEo) <;>
    simp [typedNilOfType, __eo_to_smt, eval_numeral_term, eval_rational_term, __smtx_model_eval.eq_def]

private theorem nilBitVec (N Q : SmtModel) (op : UserOp)
    (ho : op = .bvadd ∨ op = .bvmul ∨ op = .bvand ∨ op = .bvor ∨ op = .bvxor ∨ op = .concat)
    (x y : Node) (ht : x.smtTypeF = y.smtTypeF) :
    __smtx_model_eval N (__eo_to_smt (Nil.typed.eval op x.toEo)) =
      __smtx_model_eval Q (__eo_to_smt (Nil.typed.eval op y.toEo)) := by
  rw [Node.smtTypeF_eq, Node.smtTypeF_eq] at ht
  change __smtx_typeof (__eo_to_smt x.toEo) = __smtx_typeof (__eo_to_smt y.toEo) at ht
  simp only [Nil.eval, typedNil, ht]
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases __smtx_typeof (__eo_to_smt y.toEo) <;>
    simp [typedNilOfType, __eo_to_smt, __smtx_model_eval.eq_def]

private theorem supportedCongr (N Q : SmtModel) {k : Kind} {xs ys : List Node}
    (hk : supported k = true) (h : List.Forall₂ (Related N Q) xs ys) :
    value N (Node.mkNode k xs.toArray) = value Q (Node.mkNode k ys.toArray) := by
  cases k <;> simp only [supported, Bool.false_eq_true, reduceCtorEq] at hk
  case' ITE => exact iteCongr N Q h
  case' NOT => refine unaryCongr N Q rfl __smtx_model_eval_not ?_ h
  case' NEG => refine unaryCongr N Q rfl __smtx_model_eval_uneg ?_ h
  case' TO_REAL => refine unaryCongr N Q rfl __smtx_model_eval_to_real ?_ h
  case' ABS => refine unaryCongr N Q rfl __smtx_model_eval_abs ?_ h
  case' INTS_DIVISION_TOTAL => refine binaryCongr N Q rfl __smtx_model_eval_div_total ?_ h
  case' INTS_MODULUS_TOTAL => refine binaryCongr N Q rfl __smtx_model_eval_mod_total ?_ h
  case' EQUAL => refine binaryCongr N Q rfl __smtx_model_eval_eq ?_ h
  case' IMPLIES => refine binaryCongr N Q rfl __smtx_model_eval_imp ?_ h
  case' XOR => refine binaryCongr N Q rfl __smtx_model_eval_xor ?_ h
  case' SUB => refine binaryCongr N Q rfl __smtx_model_eval__ ?_ h
  case' LT => refine binaryCongr N Q rfl __smtx_model_eval_lt ?_ h
  case' LEQ => refine binaryCongr N Q rfl __smtx_model_eval_leq ?_ h
  case' GT => refine binaryCongr N Q rfl __smtx_model_eval_gt ?_ h
  case' GEQ => refine binaryCongr N Q rfl __smtx_model_eval_geq ?_ h
  case' AND =>
    refine chainKindCongr N Q rfl __smtx_model_eval_and ?_
      (fun _ _ _ => (eval_true N).trans (eval_true Q).symm) h
  case' OR =>
    refine chainKindCongr N Q rfl __smtx_model_eval_or ?_
      (fun _ _ _ => (eval_false N).trans (eval_false Q).symm) h
  case' ADD =>
    refine chainKindCongr N Q rfl __smtx_model_eval_plus ?_
      (nilArithmetic N Q _ (Or.inl rfl)) h
  case' MULT =>
    refine chainKindCongr N Q rfl __smtx_model_eval_mult ?_
      (nilArithmetic N Q _ (Or.inr rfl)) h
  case' BITVECTOR_NEG => refine unaryCongr N Q rfl __smtx_model_eval_bvneg ?_ h
  case' BITVECTOR_NOT => refine unaryCongr N Q rfl __smtx_model_eval_bvnot ?_ h
  case' BITVECTOR_SUB => refine binaryCongr N Q rfl __smtx_model_eval_bvsub ?_ h
  case' BITVECTOR_SHL => refine binaryCongr N Q rfl __smtx_model_eval_bvshl ?_ h
  case' BITVECTOR_LSHR => refine binaryCongr N Q rfl __smtx_model_eval_bvlshr ?_ h
  case' BITVECTOR_ASHR => refine binaryCongr N Q rfl __smtx_model_eval_bvashr ?_ h
  case' BITVECTOR_UDIV => refine binaryCongr N Q rfl __smtx_model_eval_bvudiv ?_ h
  case' BITVECTOR_UREM => refine binaryCongr N Q rfl __smtx_model_eval_bvurem ?_ h
  case' BITVECTOR_ULT => refine binaryCongr N Q rfl __smtx_model_eval_bvult ?_ h
  case' BITVECTOR_SLT => refine binaryCongr N Q rfl __smtx_model_eval_bvslt ?_ h
  case' BITVECTOR_NEGO => refine unaryCongr N Q rfl __smtx_model_eval_bvnego ?_ h
  case' BITVECTOR_NAND => refine binaryCongr N Q rfl __smtx_model_eval_bvnand ?_ h
  case' BITVECTOR_NOR => refine binaryCongr N Q rfl __smtx_model_eval_bvnor ?_ h
  case' BITVECTOR_XNOR => refine binaryCongr N Q rfl __smtx_model_eval_bvxnor ?_ h
  case' BITVECTOR_COMP => refine binaryCongr N Q rfl __smtx_model_eval_bvcomp ?_ h
  case' BITVECTOR_SDIV => refine binaryCongr N Q rfl __smtx_model_eval_bvsdiv ?_ h
  case' BITVECTOR_SREM => refine binaryCongr N Q rfl __smtx_model_eval_bvsrem ?_ h
  case' BITVECTOR_SMOD => refine binaryCongr N Q rfl __smtx_model_eval_bvsmod ?_ h
  case' BITVECTOR_ULE => refine binaryCongr N Q rfl __smtx_model_eval_bvule ?_ h
  case' BITVECTOR_UGT => refine binaryCongr N Q rfl __smtx_model_eval_bvugt ?_ h
  case' BITVECTOR_UGE => refine binaryCongr N Q rfl __smtx_model_eval_bvuge ?_ h
  case' BITVECTOR_SLE => refine binaryCongr N Q rfl __smtx_model_eval_bvsle ?_ h
  case' BITVECTOR_SGT => refine binaryCongr N Q rfl __smtx_model_eval_bvsgt ?_ h
  case' BITVECTOR_SGE => refine binaryCongr N Q rfl __smtx_model_eval_bvsge ?_ h
  case' BITVECTOR_UADDO => refine binaryCongr N Q rfl __smtx_model_eval_bvuaddo ?_ h
  case' BITVECTOR_SADDO => refine binaryCongr N Q rfl __smtx_model_eval_bvsaddo ?_ h
  case' BITVECTOR_UMULO => refine binaryCongr N Q rfl __smtx_model_eval_bvumulo ?_ h
  case' BITVECTOR_SMULO => refine binaryCongr N Q rfl __smtx_model_eval_bvsmulo ?_ h
  case' BITVECTOR_USUBO => refine binaryCongr N Q rfl __smtx_model_eval_bvusubo ?_ h
  case' BITVECTOR_SSUBO => refine binaryCongr N Q rfl __smtx_model_eval_bvssubo ?_ h
  case' BITVECTOR_SDIVO => refine binaryCongr N Q rfl __smtx_model_eval_bvsdivo ?_ h
  case' BITVECTOR_ADD =>
    refine chainKindCongr N Q rfl __smtx_model_eval_bvadd ?_ (nilBitVec N Q _ (by simp)) h
  case' BITVECTOR_MULT =>
    refine chainKindCongr N Q rfl __smtx_model_eval_bvmul ?_ (nilBitVec N Q _ (by simp)) h
  case' BITVECTOR_AND =>
    refine chainKindCongr N Q rfl __smtx_model_eval_bvand ?_ (nilBitVec N Q _ (by simp)) h
  case' BITVECTOR_OR =>
    refine chainKindCongr N Q rfl __smtx_model_eval_bvor ?_ (nilBitVec N Q _ (by simp)) h
  case' BITVECTOR_XOR =>
    refine chainKindCongr N Q rfl __smtx_model_eval_bvxor ?_ (nilBitVec N Q _ (by simp)) h
  case' BITVECTOR_CONCAT =>
    refine chainKindCongr N Q rfl __smtx_model_eval_concat ?_ (nilBitVec N Q _ (by simp)) h
  all_goals
    intros
    simp only [eoApp1, eoApp2, __eo_to_smt]
    rw [__smtx_model_eval.eq_def] <;> rfl

private theorem extractCongr (N Q : SmtModel) (hi lo : Int) (a b : Node)
    (h : value N a = value Q b) :
    value N (.app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[a]) =
      value Q (.app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[b]) := by
  have trans (t : Node) : (Node.app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[t]).toSmt =
      .extract (.Numeral hi) (.Numeral lo) t.toSmt := by
    rw [Node.toSmt, Node.toEo_app]
    rfl
  unfold value at *
  rw [trans, trans, __smtx_model_eval.eq_def, __smtx_model_eval.eq_def]
  simp only [__smtx_model_eval]
  rw [h]

private theorem scalarPreserving_some {t u : Node} {r : Option Node}
    (h : scalarPreserving t r = some u) :
    r = some u ∧ t.WellTyped ∧ t.smtTypeF = u.smtTypeF := by
  unfold scalarPreserving at h
  obtain ⟨v, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨T, ht, h⟩ := Option.bind_eq_some_iff.mp h
  simp at h
  obtain ⟨⟨_, hu⟩, rfl⟩ := h
  exact ⟨hr, Node.checkedType_wellTyped (by simp [ht]),
    (Node.checked_smtTypeF ht).trans (Node.checked_smtTypeF hu).symm⟩

private abbrev Source (M : Model) (N : SmtModel) : Prop :=
  N.nativeFuns = tableFun M ∧
    ∀ x T, native_model_lookup N x T = native_model_lookup (toSmtModel M) x T

private theorem sourceConst {M : Model} {N : SmtModel} (h : Source M N)
    {x : String} {T : TypeNode} {v : MVal} (hv : M.const x T = some v) :
    value N (.var x T) = toVal v := by
  unfold value
  rw [toSmt_var, __smtx_model_eval.eq_def]
  change native_model_lookup N _ _ = _
  rw [h.2]
  have he := eval_var (env := []) hv
  rw [toSmt_var, __smtx_model_eval.eq_def] at he
  exact he

private theorem evalSetCases [LogosFacts] (Q : SmtModel) (a : Node) {s : MVal} {T : SmtType}
    (hs : s.isSet = true) (hT : s.ty = .Set T) {p : Node}
    (h : tableCases scalarNode a Node.mkFalse (s.elems.map fun e => (e, .bool true)) = some p) :
    value Q p = __smtx_model_eval_set_member (value Q a) (toVal s) := by
  obtain ⟨m, hm⟩ := (toVal_props s).2.2 T hs hT
  rw [evalTableCases Q a scalarNode toVal (fun _ _ h => scalarNode_value Q h) _ _ _ h, hm.val]
  change _ = __smtx_map_lookup m (value Q a)
  rw [hm.lookup]
  have hf : ((s.elems.map fun e => (e, MVal.bool true)).find?
      (fun (k, _) => native_veq (toVal k) (value Q a))).isSome =
      decide (∃ e ∈ s.elems, toVal e = value Q a) := by
    rw [Bool.eq_iff_iff, List.find?_isSome, decide_eq_true_eq]
    simp [native_veq]
  generalize hfind : ((s.elems.map fun e => (e, MVal.bool true)).find?
    (fun (k, _) => native_veq (toVal k) (value Q a))) = found at hf ⊢
  cases found with
  | none =>
    rw [← hf]
    exact evalsTo_const Q false
  | some pair =>
    rw [← hf]
    have hp := List.mem_of_find?_eq_some hfind
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
    rfl

private theorem specializeMember_sound [LogosFacts] (M : Model) (N Q : SmtModel)
    (hs : Source M N) (visit : Node → Option Node)
    (hv : ∀ a b, visit a = some b → Related N Q a b)
    (cs : Array Node) (p : Node) (h : specializeMember M visit cs = some p) :
    value N (.app (.kind .SET_MEMBER) cs) = value Q p := by
  unfold specializeMember at h
  split at h
  · rename_i a x T hcs
    have hcs' : cs = #[a, .var x T] := Array.toList_inj.mp hcs
    subst cs
    obtain ⟨s, hset, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i E he
      split at h
      · cases h
      · rename_i hs'
        obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
        have hm : value N (.app (.kind .SET_MEMBER) #[a, .var x T]) =
            __smtx_model_eval_set_member (value N a) (value N (.var x T)) := by
          unfold value
          rw [toSmt_bin (op := UserOp.set_member) rfl (by rfl)]
          change __smtx_model_eval N (.set_member a.toSmt (.var x T : Node).toSmt) = _
          rw [__smtx_model_eval.eq_def]
        rw [hm, (hv _ _ hb).2, sourceConst hs hset]
        exact (evalSetCases (T := E.asTy) Q b (by simpa using hs') (sort_sound he).2 hc).symm
    · cases h
  · cases h

private theorem mapM_rel {α β : Type} {f : α → Option β} {P : α → β → Prop}
    (hp : ∀ a b, f a = some b → P a b) :
    ∀ {l : List α} {out : List β}, l.mapM f = some out → List.Forall₂ P l out
  | [], out, h => by
    cases (show some [] = some out from h)
    exact .nil
  | a :: l, _, h => by
    cases ha : f a with
    | none => simp [List.mapM_cons, ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [List.mapM_cons, ha, hl] at h
      | some r =>
        simp [List.mapM_cons, ha, hl] at h
        subst_vars
        exact .cons (hp a b ha) (mapM_rel hp hl)

private theorem valuesRelated {N Q : SmtModel} {xs ys : List Node}
    (h : List.Forall₂ (Related N Q) xs ys) : xs.map (value N) = ys.map (value Q) := by
  induction h with
  | nil => rfl
  | cons hd _ ih => simp [hd.2, ih]

private theorem valuesDefined {N Q : SmtModel} {xs ys : List Node}
    (h : List.Forall₂ (fun x y => Related N Q x y ∧ value N x ≠ .NotValue) xs ys) :
    ∀ a ∈ ys, value Q a ≠ .NotValue := by
  induction h with
  | nil => simp
  | cons hd _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [← hd.1.2]
      exact hd.2
    · exact ih _ ha

private theorem evalApplyChain (N : SmtModel) : ∀ (xs : List SmtTerm) (f : SmtTerm),
    ((∃ s T, f = SmtTerm.UConst s T) ∨ ∃ a b, f = SmtTerm.Apply a b) →
    __smtx_model_eval N (xs.foldl SmtTerm.Apply f) =
      (xs.map (__smtx_model_eval N)).foldl (__smtx_model_eval_apply N) (__smtx_model_eval N f)
  | [], _, _ => rfl
  | a :: xs, f, hf => by
    simp only [List.foldl, List.map_cons]
    rw [evalApplyChain N xs (.Apply f a) (Or.inr ⟨f, a, rfl⟩), eval_apply_of N hf]

private theorem specialize_sound [LogosFacts] (M : Model) (N Q : SmtModel) (bs : List Binding)
    (hs : Source M N) (hN : model_wf N)
    (hb : ∀ key b, bs.find? (·.1 == key) = some b →
      value Q b.2 = native_model_var_lookup N (native_string_lit key.1) (tyS key.2)) :
    ∀ (n : Nat) (t p : Node), specialize M bs n t = some p →
      Related N Q t p ∧ value N t ≠ .NotValue
  | 0, _, _, h => by cases h
  | n + 1, t, p, h => by
    rw [specialize] at h
    obtain ⟨hstep, hscalar, htype⟩ := scalarPreserving_some h
    have hnone : __smtx_typeof t.toSmt ≠ .None := hscalar
    have hval : value N t ≠ .NotValue := by
      intro hv
      have hty := LogosFacts.eval_typed N t.toSmt hN hnone
      change __smtx_typeof_value (value N t) = _ at hty
      rw [hv] at hty
      exact hnone hty.symm
    refine ⟨⟨htype, ?_⟩, hval⟩
    have visitSound := fun a b h => specialize_sound M N Q bs hs hN hb n a b h
    cases t with
    | const c =>
      cases c <;> simp only [specializeStep, Option.some.injEq] at hstep
      all_goals try contradiction
      all_goals subst p
      · exact (evalsTo_const N _).trans (evalsTo_const Q _).symm
      · simpa [value, Node.toSmt, Node.toEo, Const.toEo] using
          (eval_numeral_term N _).trans (eval_numeral_term Q _).symm
      · simpa [value, Node.toSmt, Node.toEo, Const.toEo] using
          (eval_rational_term N _).trans (eval_rational_term Q _).symm
      · exact (evalBvLiteral N _ _).trans (evalBvLiteral Q _ _).symm
    | var x T =>
      simp only [specializeStep] at hstep
      obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.1 hstep
      exact (sourceConst hs hv).trans (scalarNode_value Q hp).symm
    | boundVar x T =>
      simp only [specializeStep] at hstep
      obtain ⟨b, hf, rfl⟩ := Option.map_eq_some_iff.1 hstep
      unfold value
      rw [toSmt_boundVar, __smtx_model_eval.eq_def]
      exact (hb _ _ hf).symm
    | skolem _ _ => cases hstep
    | app o cs =>
      cases o with
      | kind k =>
        by_cases hmember : k == .SET_MEMBER
        · obtain rfl := beq_iff_eq.1 hmember
          simp only [specializeStep, beq_self_eq_true, ↓reduceIte] at hstep
          exact specializeMember_sound M N Q hs _ (fun a b h => (visitSound a b h).1) cs p hstep
        simp only [specializeStep, hmember, Bool.false_eq_true, ↓reduceIte] at hstep
        change (if !supported k then none else _) = some p at hstep
        split at hstep
        · cases hstep
        · rename_i hk
          obtain ⟨args, ha, hp⟩ := Option.bind_eq_some_iff.1 hstep
          cases hp
          have hr := mapM_rel (fun a b h => (visitSound a b h).1) ha
          have hok : supported k = true := by cases e : supported k <;> simp_all
          simpa only [Array.toArray_toList, Node.mkNode] using supportedCongr N Q hok hr
      | indexed k is =>
        cases k <;> try cases hstep
        case BITVECTOR_EXTRACT =>
          simp only [specializeStep] at hstep
          split at hstep
          · rename_i hi lo his
            split at hstep
            · rename_i a hcs
              have his' : is = #[hi, lo] := Array.toList_inj.1 his
              have hcs' : cs = #[a] := Array.toList_inj.1 hcs
              subst is cs
              obtain ⟨b, hb', hp⟩ := Option.bind_eq_some_iff.1 hstep
              change some (Node.app (.indexed .BITVECTOR_EXTRACT #[hi, lo]) #[b]) = some p at hp
              cases hp
              exact extractCongr N Q _ _ _ _ (visitSound _ _ hb').1.2
            · cases hstep
          · cases hstep
      | node k f =>
        simp only [specializeStep] at hstep
        change (if k != .APPLY_UF || cs.isEmpty then none else _) = some p at hstep
        split at hstep
        · cases hstep
        · rename_i hk
          have hk' : k = .APPLY_UF ∧ cs.isEmpty = false := by simpa using hk
          obtain ⟨rfl, hne⟩ := hk'
          cases f <;> try (change none = some p at hstep; cases hstep)
          rename_i x T
          obtain ⟨head, hh, ha⟩ := Option.bind_eq_some_iff.1 hstep
          obtain ⟨args, ha, ht⟩ := Option.bind_eq_some_iff.1 ha
          have hargs := mapM_rel visitSound ha
          have heq := valuesRelated (hargs.imp (fun _ _ h => h.1))
          have hsize : 1 ≤ cs.size := by
            have h := Array.isEmpty_eq_false_iff.1 hne
            have hz : cs.size ≠ 0 := fun he => h (Array.size_eq_zero_iff.1 he)
            omega
          unfold value
          rw [toSmt_apply_uf _ _ _ hsize, evalApplyChain]
          · rw [List.map_map]
            change (cs.toList.map (value N)).foldl _ (value N (.var x T)) = value Q p
            rw [heq, sourceConst hs hh]
            exact (tableTerm_sound M N Q hs.1 args head p (valuesDefined hargs) ht).symm
          · exact Or.inl ⟨_, _, toSmt_var _ _⟩

/-! ## Quantified assertions and the ground refutation -/

private theorem push_wf {N : SmtModel} (hN : model_wf N) (x : native_String) (T : SmtType)
    (w : SmtValue) (ht : __smtx_typeof_value w = T)
    (hc : __smtx_value_canonical N.usortDom w = true) :
    model_wf (native_model_push N x T w) := by
  refine ⟨?_, ?_, hN.2.2.1, hN.2.2.2⟩
  · intro isVar s U hU
    change __smtx_typeof_value (if { isVar := isVar, name := s, ty := U : SmtModelKey } =
      { isVar := true, name := x, ty := T } then w else _) = U
    split
    · rename_i e
      exact ht.trans (congrArg SmtModelKey.ty e).symm
    · exact hN.1 _ _ _ hU
  · intro isVar s U hU
    change __smtx_value_canonical N.usortDom (if { isVar := isVar, name := s, ty := U : SmtModelKey } =
      { isVar := true, name := x, ty := T } then w else _) = true
    split
    · exact hc
    · exact hN.2.1 _ _ _ hU

private theorem push_source {M : Model} {N : SmtModel} (hs : Source M N)
    (x : native_String) (T : SmtType) (w : SmtValue) :
    Source M (native_model_push N x T w) := by
  refine ⟨hs.1, ?_⟩
  intro s U
  simp [native_model_lookup, native_model_push, model_key, SmtModelKey.mk.injEq]
  exact hs.2 _ _

private theorem checkBinders (M : Model) (body : Node)
    (hbody : ∀ N, model_wf N → Source M N → value N body = .Boolean true) :
    ∀ (vs : List Node), (∀ v ∈ vs, ∃ x T, v = Node.boundVar x T) →
      ∀ N, model_wf N → Source M N →
        __smtx_model_eval N
          (__eo_to_smt_exists (eoList (vs.map Node.toEo)) (.not body.toSmt)) = .Boolean false
  | [], _, N, hN, hs => by
    change __smtx_model_eval N (.not body.toSmt) = _
    have hb := hbody N hN hs
    unfold value at hb
    rw [eval_not', hb]
    rfl
  | v :: vs, hvs, N, hN, hs => by
    obtain ⟨x, T, rfl⟩ := hvs v (by simp)
    simp only [List.map_cons, eoList, show (Node.boundVar x T).toEo =
      Term.Var (Term.String (native_string_lit x)) T.toEo by rw [Node.toEo], __eo_to_smt_exists]
    rw [__smtx_model_eval.eq_def]
    simp only
    split
    · rename_i hex
      obtain ⟨w, ht, hc, hw⟩ := hex
      rw [checkBinders M body hbody vs (fun v hv => hvs v (by simp [hv])) _
        (push_wf hN _ _ w ht hc) (push_source hs _ _ w)] at hw
      cases hw
    · rfl

/-- Each generated query constant has its own name, independent of its sort. -/
private def bindingKey (binding : Binding) : List Nat :=
  match binding.2 with
  | .var x _ => keyName x
  | _ => []

private theorem findKey_unique {bs : List Binding} (hn : (bs.map bindingKey).Nodup)
    {b : Binding} (hb : b ∈ bs) : bs.find? (fun c => bindingKey c == bindingKey b) = some b := by
  induction bs with
  | nil => cases hb
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    · have hn' : bindingKey a ≠ bindingKey b := fun h => hn.1 ⟨b, hb, h.symm⟩
      simp [List.find?_cons, hn', ih hn.2 hb]

private noncomputable def queryModel (N : SmtModel) (bs : List Binding) : SmtModel :=
  { N with values := fun k =>
      if k.isVar then N.values k else
        match bs.find? (fun b => bindingKey b == k.name) with
        | some b =>
          if tyS b.1.2 = k.ty then native_model_var_lookup N (native_string_lit b.1.1) (tyS b.1.2)
          else N.values k
        | none => N.values k }

private theorem queryModel_wf {N : SmtModel} (hN : model_wf N) (bs : List Binding)
    : model_wf (queryModel N bs) := by
  have hval : ∀ (k : SmtModelKey), ∃ k', k'.ty = k.ty ∧ (queryModel N bs).values k = N.values k' := by
    intro k
    by_cases hv : k.isVar = true
    · exact ⟨k, rfl, by simp [queryModel, hv]⟩
    · cases hf : bs.find? (fun b => bindingKey b == k.name) with
      | none => exact ⟨k, rfl, by simp [queryModel, hv, hf]⟩
      | some b =>
        by_cases he : tyS b.1.2 = k.ty
        · exact ⟨⟨true, native_string_lit b.1.1, tyS b.1.2⟩, he,
            by simp [queryModel, hv, hf, he, native_model_var_lookup]⟩
        · exact ⟨k, rfl, by simp [queryModel, hv, hf, he]⟩
  refine ⟨?_, ?_, hN.2.2.1, hN.2.2.2⟩
  · intro v x T hT
    obtain ⟨⟨v', x', T'⟩, h, he⟩ := hval ⟨v, x, T⟩
    change T' = T at h
    subst T'
    rw [he]
    exact hN.1 v' x' T hT
  · intro v x T hT
    obtain ⟨⟨v', x', T'⟩, h, he⟩ := hval ⟨v, x, T⟩
    change T' = T at h
    subst T'
    rw [he]
    exact hN.2.1 v' x' T hT

private abbrev BindingOk (b : Binding) : Prop :=
  ∃ x T, b.2 = Node.var x T ∧ b.1.2 = T

private theorem bindings_ok {vs : Array Node} {bs : List Binding} (h : bindings vs = some bs) :
    (∀ v ∈ vs.toList, ∃ x T, v = Node.boundVar x T) ∧
      (∀ b ∈ bs, BindingOk b) ∧ (bs.map bindingKey).Nodup := by
  unfold bindings at h
  have hf := mapM_rel (P := fun a b => (∃ x T, a.1 = Node.boundVar x T) ∧
      BindingOk b ∧ bindingKey b = keyName s!"@mbqi.{a.2}") (by
    intro a b h
    obtain ⟨a, i⟩ := a
    cases a <;> try cases h
    rename_i x T
    change (if scalarType T then some _ else none) = some b at h
    split at h
    · cases h
      exact ⟨⟨x, T, rfl⟩, ⟨_, T, rfl, rfl⟩, rfl⟩
    · cases h) h
  clear h
  generalize hzip : vs.toList.zipIdx = zs at hf
  have hl : ∀ v ∈ zs, ∃ x T, v.1 = Node.boundVar x T := by
    clear hzip vs
    induction hf with
    | nil => simp
    | cons hd _ ih =>
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hd.1
      · exact ih _ hv
  have hr : ∀ b ∈ bs, BindingOk b := by
    clear hzip vs hl
    induction hf with
    | nil => simp
    | cons hd _ ih =>
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hd.2.1
      · exact ih _ hb
  have keys : bs.map bindingKey = (zs.map Prod.snd).map (fun i => keyName s!"@mbqi.{i}") := by
    clear hzip vs hl hr
    induction hf with
    | nil => rfl
    | cons hd _ ih => rw [List.map_cons, hd.2.2, ih, List.map_cons, List.map_cons]
  have hd : (bs.map bindingKey).Nodup := by
    rw [keys, ← hzip, List.zipIdx_map_snd, List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_range' 1)
    intro i j hij he
    apply hij
    apply decimal_inj
    exact (String.append_right_inj "@mbqi.").mp (keyName_inj he)
  refine ⟨fun v hv => ?_, hr, hd⟩
  have hm : v ∈ (vs.toList.zipIdx.map Prod.fst) := by simpa using hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
  exact hl a (hzip ▸ ha)

private theorem queryBinding {bs : List Binding} (hn : (bs.map bindingKey).Nodup)
    (hok : ∀ b ∈ bs, BindingOk b) (N : SmtModel) (key : String × TypeNode) (b : Binding)
    (hf : bs.reverse.find? (·.1 == key) = some b) :
    value (queryModel N bs) b.2 = native_model_var_lookup N (native_string_lit key.1) (tyS key.2) := by
  have hm : b ∈ bs := by simpa using List.mem_of_find?_eq_some hf
  have hkey : b.1 = key := by simpa using List.find?_some hf
  obtain ⟨x, T, he, ht⟩ := hok b hm
  have hfind := findKey_unique hn hm
  rw [show bindingKey b = keyName x by simp [bindingKey, he]] at hfind
  unfold value
  rw [he, toSmt_var, __smtx_model_eval.eq_def]
  subst key
  simp [native_model_lookup, queryModel, model_key, hfind, ht]

/-- The sub-solver is a run of the solver on the query's assertions. (A lemma, as
the elaborator would unfold the solver to see it.) -/
private theorem mbqiSubsolve_eq (q : Node) (limit : Option Nat) :
    ∃ c, mbqiSubsolve q limit = runSat c (mbqiAssertions q) := by
  unfold mbqiSubsolve
  generalize Quantifiers.Mbqi.groundLogic q = g
  obtain ⟨arith, nonlinear, bv⟩ := g
  exact ⟨_, rfl⟩

private theorem checkQuery [LogosFacts] (N : SmtModel) (hN : model_wf N) (p : Node) (limit : Option Nat)
    (ht : HasBoolType p.toEo) (h : (mbqiSubsolve (Node.notNode p) limit).answer = .unsat) :
    value N p = .Boolean true := by
  obtain ⟨b, hb⟩ := LogosFacts.eval_bool N _ hN ht
  cases b with
  | true => exact hb
  | false =>
    exfalso
    change value N p = .Boolean false at hb
    let f := Node.notNode p
    have hf : HasBoolType f.toEo := by
      change __smtx_typeof f.toSmt = .Bool
      rw [show f.toSmt = SmtTerm.not p.toSmt from toSmt_not (cs := #[p]) rfl, Node.typeof_not]
      change __smtx_typeof p.toSmt = .Bool at ht
      rw [ht]
      rfl
    have hv : TrueIn N f.toEo := by
      change value N f = _
      calc
        value N f = __smtx_model_eval_not (value N p) := SatProof.eval_notNode N p
        _ = .Boolean true := by rw [hb]; rfl
    let input := Preprocess.inputNode [f]
    have hit : HasBoolType input.toEo := by
      change HasBoolType (Node.app (.kind .AND) #[f, Node.mkTrue, Node.mkTrue]).toEo
      rw [and_bool_iff _ (by simp)]
      intro i hi
      have hlt : i = 0 ∨ i = 1 ∨ i = 2 := by
        have : i < 3 := hi
        omega
      rcases hlt with rfl | rfl | rfl
      · exact hf
      · exact (Frontend.good_true N).1
      · exact (Frontend.good_true N).1
    have hiv : TrueIn N input.toEo := by
      unfold input Preprocess.inputNode Node.mkNode
      rw [toEo_and _ (by simp)]
      apply eval_andChain_true_in
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rcases (by simpa using ha : a = f ∨ a = Node.mkTrue) with rfl | rfl
      · exact hv
      · exact evalsTo_const _ true
    let out := (Preprocess.preprocessCert [f] {}).1
    have hEq : input.Equiv out := preprocess_correct_of_logos [f] (wellTyped_of_bool hit)
    obtain ⟨_, he, hval⟩ := (Node.equiv_iff _ _).1 hEq
    have hot : HasBoolType out.toEo := he.symm.trans hit
    obtain ⟨c, hc⟩ := LogosFacts.eval_bool N _ hN hot
    have hr := hval N hN
    change value N input = .Boolean true at hiv
    change value N out = .Boolean c at hc
    change SmtValueRel (value N input) (value N out) at hr
    rw [hiv, hc] at hr
    have hov : TrueIn N out.toEo := hc.trans (congrArg SmtValue.Boolean (valueRel_bool hr).symm)
    obtain ⟨c', hc'⟩ := mbqiSubsolve_eq f limit
    rw [hc'] at h
    apply runSat_refutes _ _ h N hN
    intro t hm
    change t ∈ [out] at hm
    rw [List.mem_singleton] at hm
    exact hm ▸ hov

private theorem checkUniversal [LogosFacts] (M : Model) (vs : Array Node) (body : Node)
    (hne : vs.isEmpty = false) (bs : List Binding) (hbs : bindings vs = some bs)
    (p : Node)
    (hp : specialize M bs.reverse Model.fuel body = some p)
    (ht : HasBoolType p.toEo) {limit : Option Nat}
    (hquery : (mbqiSubsolve (Node.notNode p) limit).answer = .unsat)
    (hM : model_wf (toSmtModel M)) :
    value (toSmtModel M) (Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST vs, body]) =
      .Boolean true := by
  obtain ⟨hvs, hb, hd⟩ := bindings_ok hbs
  have hbody (N : SmtModel) (hN : model_wf N) (hs : Source M N) : value N body = .Boolean true := by
    have hspec := specialize_sound M N (queryModel N bs) bs.reverse hs hN (queryBinding hd hb N) _ _ _ hp
    exact hspec.1.2.trans (checkQuery _ (queryModel_wf hN bs) p _ ht hquery)
  have hall := checkBinders M body hbody vs.toList hvs (toSmtModel M) hM ⟨rfl, fun _ _ => rfl⟩
  have hbvl : (Node.mkNode .BOUND_VAR_LIST vs).toEo = eoList (vs.toList.map Node.toEo) := by
    change (Node.app (.kind .BOUND_VAR_LIST) vs).toEo = _
    rw [Node.toEo_app]
    rfl
  have hlist : ∃ a rest, vs.toList = a :: rest := by
    cases e : vs.toList with
    | nil => simp [Array.toList_eq_nil_iff.1 e] at hne
    | cons a rest => exact ⟨a, rest, rfl⟩
  obtain ⟨a, rest, hlist⟩ := hlist
  unfold value Node.toSmt at *
  change __smtx_model_eval _ (__eo_to_smt (Node.app (.kind .FORALL)
    #[Node.mkNode .BOUND_VAR_LIST vs, body]).toEo) = _
  rw [Node.toEo_app]
  simp only [List.map_cons, List.map_nil]
  rw [hbvl, hlist] at ⊢
  rw [hlist] at hall
  simp only [List.map_cons, eoList] at hall ⊢
  show __smtx_model_eval _ (__eo_to_smt (eoApp2 UserOp.forall _ _)) = _
  simp only [eoApp2, __eo_to_smt]
  rw [eval_not', hall]
  rfl

private theorem query_sound [LogosFacts] {M : Model} {a : Node} {q : Query}
    (hq : query M a = some q) {limit : Option Nat}
    (h : (mbqiSubsolve q.formula limit).answer = .unsat)
    (hM : model_wf (toSmtModel M)) : TrueIn (toSmtModel M) a.toEo := by
  unfold query at hq
  split at hq
  · rename_i cs
    split at hq
    · rename_i vs body he
      have hcs : cs = #[Node.app (.kind .BOUND_VAR_LIST) vs, body] := Array.toList_inj.1 he
      subst cs
      split at hq
      · cases hq
      · rename_i hne
        obtain ⟨bs, hbs, hq⟩ := Option.bind_eq_some_iff.1 hq
        obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.1 hq
        split at hq
        · cases hq
        · rename_i ht
          cases hq
          have htb := Node.checkedBool_sound (n := p) (by simpa using ht)
          exact checkUniversal M vs body (Bool.eq_false_of_not_eq_true hne) bs hbs p hp htb h hM
    · cases hq
  · cases hq

/-- Refuting the model-specialized counterexample query validates the original
universal in the same model. -/
theorem satisfiesMbqi_sound [LogosFacts] {M : Model} {as : List Node} (h : satisfiesMbqi M as = true) :
    model_wf (toSmtModel M) ∧ TrueIn (toSmtModel M) (Preprocess.inputNode as).toEo := by
  simp only [satisfiesMbqi, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, ht⟩, hshape⟩, htype⟩, he⟩ := h
  have hM := toSmtModel_wf hc ht
  refine ⟨hM, ((conjuncts_sem _ hshape).2 (Node.checkedBool_sound htype) _ hM).2 ?_⟩
  intro a ha
  have h := he a ha
  rw [Bool.or_eq_true] at h
  rcases h with hs | hs
  · exact satisfies_mem hs _ (by simp)
  · cases hq : query M a with
    | none => simp [hq] at hs
    | some q =>
      have hu : (mbqiSubsolve q.formula (some mbqiCheckLimit)).answer = .unsat := by simpa [hq] using hs
      exact query_sound hq hu hM

end Telos.Solver.Quantifiers.Mbqi
