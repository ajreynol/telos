import Telos.Core.Node.Key
import Telos.Core.Node.ToEo
import Telos.Core.Node.KindTy
import Telos.Core.Node.TermTyDefs

/-!
# SMT types without translating to Logos

`Node.smtType t` is Logos's type of `t`'s translation: it builds the Logos term
`t.toEo`, translates it to an SMT term and types that. `Node.smtTypeF` computes
the same type on the node itself, for the common kinds, by the same rules as
Logos's `__smtx_typeof`, applied to the types of the children. On any other
node it falls back to `smtType`, for that node only.

`smtTypeF_eq` proves that the two are equal, so `smtTypeF` can replace
`smtType` in anything decided at run time. The instance `decWellTyped` below
does so for `WellTyped`, which the rewriter decides at every step.
-/

open Eo
open Smtm
open SmtEval

namespace Telos

namespace Node

/-- The shape of a node, to name the nodes that have no typing rule of their
own (`types: node fallback` in a profile). -/
def shapeName : Node → String
  | .const c => match c with
    | .boolean _ | .integer _ | .rational _ => "constant"
    | _ => "other constant"
  | .var _ T => s!"variable of type {(((repr T).pretty 1000000).splitOn " ").head!}"
  | .boundVar .. => "bound variable"
  | .skolem id _ => s!"skolem {repr id}"
  | .app (.kind k) _ => s!"kind {repr k}"
  | .app (.indexed k _) _ => s!"indexed {repr k}"
  | .app (.node k _) _ => s!"application {repr k}"

/-- The type of a node without a rule of its own, by `termTyF` of its
translation: a probe names them in a profile (`types: node fallback`). -/
def nodeFallback (t : Node) : SmtType :=
  Profile.time "types: node fallback" (fun _ => shapeName t) fun _ => termTyF t.toEo

/-- `smtType` computed on the node, for the nodes that `fastTy` does not cover
(see the module docstring): the children by their kept types when they have
them. -/
def smtTypeR (t : Node) : SmtType :=
  match t with
  | .const (.boolean _) => .Bool
  | .const (.integer _) => .Int
  | .const (.rational _) => .Real
  | .var _ .boolean => .Bool
  | .var _ .integer => .Int
  | .var _ .real => .Real
  | .app (.kind k) cs =>
    match kindTy k (cs.attach.toList.map fun ⟨c, _⟩ => c.fastTy.getD c.smtTypeR) with
    | some T => T
    -- (a list of variables, or what has no CPC counterpart, has no SMT type)
    | none =>
      match k.eoShape with
      | .binderList | .none => .None
      | _ => nodeFallback t
  | .app (.indexed k is) cs =>
    match indexedTy k is.toList (cs.attach.toList.map fun ⟨c, _⟩ => c.fastTy.getD c.smtTypeR) with
    | some T => T
    | none => nodeFallback t
  | _ => nodeFallback t

/-- `smtType`, computed on the node: its kept type (`fastTy`), else `smtTypeR`. -/
def smtTypeF (t : Node) : SmtType := t.fastTy.getD t.smtTypeR

/-! ## `smtTypeF` is `smtType`

Logos's typing rule of each operator, as the translation writes the
application: `termTy_*` for the operators, `app_*` for the shapes of the kinds
(`Kind.eoShape`), and `kindTy_sound` for `kindTy`. -/

theorem termTy_toEo (a : Node) : termTy a.toEo = a.smtType := rfl
theorem termTy_imp (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.imp) a) b) = boolTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.imp) a) b) = SmtTerm.imp (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_xor (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.xor) a) b) = boolTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.xor) a) b) = SmtTerm.xor (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_and (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.and) a) b) = boolTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.and) a) b) = SmtTerm.and (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_or (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.or) a) b) = boolTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) a) b) = SmtTerm.or (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_eq (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) = __smtx_typeof_eq (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) = SmtTerm.eq (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_plus (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.plus) a) b) = __smtx_typeof_arith_overload_op_2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.plus) a) b) = SmtTerm.plus (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_mult (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mult) a) b) = __smtx_typeof_arith_overload_op_2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mult) a) b) = SmtTerm.mult (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_neg (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.neg) a) b) = __smtx_typeof_arith_overload_op_2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.neg) a) b) = SmtTerm.neg (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_lt (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.lt) a) b) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.lt) a) b) = SmtTerm.lt (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_leq (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.leq) a) b) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.leq) a) b) = SmtTerm.leq (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_gt (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.gt) a) b) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.gt) a) b) = SmtTerm.gt (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_geq (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.geq) a) b) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.geq) a) b) = SmtTerm.geq (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_qdiv (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) a) b) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Real := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) a) b) = SmtTerm.qdiv (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_not (a : Term) : termTy (Term.Apply (Term.UOp UserOp.not) a) = boolTy1 (termTy a) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.not) a) = SmtTerm.not (__eo_to_smt a) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_eoo_neg_2 (a : Term) : termTy (Term.Apply (Term.UOp UserOp.__eoo_neg_2) a) = __smtx_typeof_arith_overload_op_1 (termTy a) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.__eoo_neg_2) a) = SmtTerm.uneg (__eo_to_smt a) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_to_real (a : Term) : termTy (Term.Apply (Term.UOp UserOp.to_real) a) = native_ite (native_Teq (termTy a) .Int) .Real .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.to_real) a) = SmtTerm.to_real (__eo_to_smt a) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_ite (c a b : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b) = __smtx_typeof_ite (termTy c) (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b) = SmtTerm.ite (__eo_to_smt c) (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl
theorem termTy_str_len (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_len) a) = __smtx_typeof_seq_op_1_ret (termTy a) .Int := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_len) a) = SmtTerm.str_len (__eo_to_smt a) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_str_substr (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) a) b) c) = __smtx_typeof_str_substr (termTy a) (termTy b) (termTy c) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) a) b) c) = SmtTerm.str_substr (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_str_concat (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) a) b) = __smtx_typeof_seq_op_2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) a) b) = SmtTerm.str_concat (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem termTy_string (w : native_String) : termTy (Term.String w) = native_ite (native_string_valid w) (.Seq .Char) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.String w) = SmtTerm.String w from rfl, __smtx_typeof.eq_def]

theorem termTy_purify (a : Term) : termTy (Term.Apply (Term.UOp UserOp._at_purify) a) = termTy a := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_purify) a) = SmtTerm._at_purify (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem termTy_nil_str_concat : termTy (typedNilOfType .str_concat (.Seq .Char)) = .Seq .Char := by
  simp only [typedNilOfType]; rw [termTy_string]; rfl

theorem termTy_true : termTy (Term.Boolean true) = .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Boolean true) = SmtTerm.Boolean true from rfl, __smtx_typeof.eq_def]
theorem termTy_false : termTy (Term.Boolean false) = .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Boolean false) = SmtTerm.Boolean false from rfl, __smtx_typeof.eq_def]
theorem termTy_nil_plus (T : SmtType) : termTy (typedNilOfType .plus T) = arithNilTy T := by
  cases T <;> simp only [typedNilOfType, arithNilTy, termTy] <;> first | rfl | (rw [show __eo_to_smt Term.Stuck = SmtTerm.None from rfl, __smtx_typeof.eq_def]) | skip
theorem termTy_nil_mult (T : SmtType) : termTy (typedNilOfType .mult T) = arithNilTy T := by
  cases T <;> simp only [typedNilOfType, arithNilTy, termTy] <;> first | rfl | (rw [show __eo_to_smt Term.Stuck = SmtTerm.None from rfl, __smtx_typeof.eq_def]) | skip

theorem termTy_ra (op : UserOp) (f : SmtType → SmtType → SmtType)
    (hop : ∀ a b, termTy (eoApp2 op a b) = f (termTy a) (termTy b)) (nil : Term) :
    ∀ xs : List Term, termTy (eoRightAssocNil op nil xs) = (xs.map termTy).foldr f (termTy nil)
  | [] => rfl
  | x :: xs => by simp only [eoRightAssocNil, hop, termTy_ra op f hop nil xs, List.map, List.foldr]


theorem typeof_none : __smtx_typeof SmtTerm.None = .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_split (a b c : SmtTerm) : __smtx_typeof (SmtTerm.str_indexof_re_split a b c) =
    splitTy (__smtx_typeof a) (__smtx_typeof b) (__smtx_typeof c) := by
  rw [__smtx_typeof.eq_def]; rfl

theorem typeof_substr (a b c : SmtTerm) : __smtx_typeof (SmtTerm.str_substr a b c) =
    __smtx_typeof_str_substr (__smtx_typeof a) (__smtx_typeof b) (__smtx_typeof c) := by
  rw [__smtx_typeof.eq_def]

theorem typeof_neg (a b : SmtTerm) : __smtx_typeof (SmtTerm.neg a b) =
    __smtx_typeof_arith_overload_op_2 (__smtx_typeof a) (__smtx_typeof b) := by
  rw [__smtx_typeof.eq_def]

theorem typeof_len (a : SmtTerm) : __smtx_typeof (SmtTerm.str_len a) =
    __smtx_typeof_seq_op_1_ret (__smtx_typeof a) .Int := by
  rw [__smtx_typeof.eq_def]

theorem typeof_numeral (i : native_Int) : __smtx_typeof (SmtTerm.Numeral i) = .Int := by
  rw [__smtx_typeof.eq_def]

theorem compTy_eq : ∀ (n : Nat) (S R : SmtTerm),
    __smtx_typeof (__eo_to_smt_re_unfold_pos_component S R n) = compTy (__smtx_typeof S) R n := by
  intro n
  induction n with
  | zero =>
    intro S R
    cases R <;> simp only [__eo_to_smt_re_unfold_pos_component, compTy, typeof_none, typeof_substr,
      typeof_split, typeof_numeral]
  | succ n ih =>
    intro S R
    cases R <;> simp only [__eo_to_smt_re_unfold_pos_component, compTy, typeof_none, ih, typeof_substr,
      typeof_split, typeof_neg, typeof_len]

theorem termTy_comp (x₁ x₂ x₃ : Term) :
    termTy (Term.UOp3 UserOp3._at_re_unfold_pos_component x₁ x₂ x₃) =
      native_ite (__eo_to_smt_nat_is_valid x₃) (compTy (termTy x₁) (__eo_to_smt x₂) (__eo_to_smt_nat x₃)) .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp3 UserOp3._at_re_unfold_pos_component x₁ x₂ x₃) =
    native_ite (__eo_to_smt_nat_is_valid x₃)
      (__eo_to_smt_re_unfold_pos_component (__eo_to_smt x₁) (__eo_to_smt x₂) (__eo_to_smt_nat x₃)) SmtTerm.None
    from rfl]
  cases __eo_to_smt_nat_is_valid x₃ <;> simp [native_ite, compTy_eq, typeof_none]

theorem termTy_str_in_re (a b : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) a) b) =
      native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) .Bool .None) .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) a) b) =
    SmtTerm.str_in_re (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_to_code (a : Term) :
    termTy (Term.Apply (Term.UOp UserOp.str_to_code) a) =
      native_ite (native_Teq (termTy a) (.Seq .Char)) .Int .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_code) a) =
    SmtTerm.str_to_code (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_contains (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) a) b) =
    __smtx_typeof_seq_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) a) b) = (SmtTerm.str_contains (__eo_to_smt a) (__eo_to_smt b)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_prefixof (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) a) b) =
    __smtx_typeof_seq_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) a) b) = (SmtTerm.str_prefixof (__eo_to_smt a) (__eo_to_smt b)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_suffixof (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) a) b) =
    __smtx_typeof_seq_op_2_ret (termTy a) (termTy b) .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) a) b) = (SmtTerm.str_suffixof (__eo_to_smt a) (__eo_to_smt b)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_at (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) a) b) =
    __smtx_typeof_str_at (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) a) b) = (SmtTerm.str_at (__eo_to_smt a) (__eo_to_smt b)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_indexof (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) a) b) c) =
    __smtx_typeof_str_indexof (termTy a) (termTy b) (termTy c) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) a) b) c) = (SmtTerm.str_indexof (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_replace (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) a) b) c) =
    __smtx_typeof_seq_op_3 (termTy a) (termTy b) (termTy c) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) a) b) c) = (SmtTerm.str_replace (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_replace_all (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) a) b) c) =
    __smtx_typeof_seq_op_3 (termTy a) (termTy b) (termTy c) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) a) b) c) = (SmtTerm.str_replace_all (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_to_re (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_re) a) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .RegLan .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_re) a) = (SmtTerm.str_to_re (__eo_to_smt a)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_to_int (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_int) a) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .Int .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_int) a) = (SmtTerm.str_to_int (__eo_to_smt a)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_from_int (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_from_int) a) =
    native_ite (native_Teq (termTy a) .Int) (.Seq .Char) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_int) a) = (SmtTerm.str_from_int (__eo_to_smt a)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_from_code (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_from_code) a) =
    native_ite (native_Teq (termTy a) .Int) (.Seq .Char) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_code) a) = (SmtTerm.str_from_code (__eo_to_smt a)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_is_digit (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_is_digit) a) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .Bool .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_is_digit) a) = (SmtTerm.str_is_digit (__eo_to_smt a)) from rfl, __smtx_typeof.eq_def]

theorem termTy_str_rev (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_rev) a) =
    __smtx_typeof_seq_op_1 (termTy a) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_rev) a) = (SmtTerm.str_rev (__eo_to_smt a)) from rfl, __smtx_typeof.eq_def]

/-- The application of a declared constant (Logos translates it as it is). -/
inductive UHead : Term → Prop
  | uconst (i : native_Nat) (T : Term) : UHead (Term.UConst i T)
  | dtcons (s : native_String) (dd : DatatypeDecl) (i : native_Nat) : UHead (Term.DtCons s dd i)
  | app {g : Term} (x : Term) : UHead g → UHead (Term.Apply g x)

/-- Past the operators Logos translates specially, an application of an
application is translated as an SMT application. -/
theorem toSmt_apply_apply_uhead {g x : Term} (h : UHead g) (y : Term) :
    __eo_to_smt (Term.Apply (Term.Apply g x) y) =
      SmtTerm.Apply (__eo_to_smt (Term.Apply g x)) (__eo_to_smt y) := by
  rcases h with _ | _ | ⟨_, h⟩
  · rfl
  · rfl
  rcases h with _ | _ | ⟨_, h⟩
  · rfl
  · rfl
  rcases h with _ | _ | ⟨_, h⟩
  · rfl
  · rfl
  rename_i g _ _
  cases g <;> first | rfl | cases h

theorem toSmt_apply_uhead {f : Term} (h : UHead f) (y : Term) :
    __eo_to_smt (Term.Apply f y) = SmtTerm.Apply (__eo_to_smt f) (__eo_to_smt y) := by
  induction h generalizing y with
  | uconst => rfl
  | dtcons => rfl
  | app x hg _ => exact toSmt_apply_apply_uhead hg y

theorem typeof_apply_uhead {f : Term} (h : UHead f) (y : Term) :
    termTy (Term.Apply f y) = __smtx_typeof_apply (termTy f) (termTy y) := by
  unfold termTy
  rw [toSmt_apply_uhead h]
  cases h with
  | uconst i T =>
    rw [show __eo_to_smt (Term.UConst i T) = SmtTerm.UConst (native_uconst_id i) (__eo_to_smt_type T) from rfl,
      __smtx_typeof.eq_def (SmtTerm.Apply _ _)]
  | dtcons s dd i =>
    rw [show __eo_to_smt (Term.DtCons s dd i) = native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
        (SmtTerm.DtCons s (__eo_to_smt_datatype_decl dd) i) from rfl]
    cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte] <;>
      rw [__smtx_typeof.eq_def (SmtTerm.Apply _ _)]
  | app x hg => rw [toSmt_apply_uhead hg, __smtx_typeof.eq_def (SmtTerm.Apply _ _)]

theorem isUHead_sound : ∀ {f : Term}, isUHead f = true → UHead f
  | .UConst i T, _ => .uconst i T
  | .DtCons s dd i, _ => .dtcons s dd i
  | .Apply f x, h => .app x (isUHead_sound (f := f) (by simpa [isUHead] using h))

theorem typeof_apply_isUHead {f : Term} (h : isUHead f = true) (x : Term) :
    __smtx_typeof_apply (termTy f) (termTy x) = termTy (Term.Apply f x) :=
  (typeof_apply_uhead (isUHead_sound h) x).symm

theorem termTy_uconst (i : native_Nat) (T : Term) : termTy (Term.UConst 0 T) = termTy (Term.UConst i T) := by
  unfold termTy
  rw [show __eo_to_smt (Term.UConst 0 T) = SmtTerm.UConst (native_uconst_id 0) (__eo_to_smt_type T) from rfl,
    show __eo_to_smt (Term.UConst i T) = SmtTerm.UConst (native_uconst_id i) (__eo_to_smt_type T) from rfl,
    __smtx_typeof.eq_def, __smtx_typeof.eq_def (SmtTerm.UConst (native_uconst_id i) _)]

/-! ### Literals, and the operators translated to an SMT operator

Logos's typing rule of the SMT operator, on the types of the arguments. -/

theorem termTy_numeral (n : native_Int) : termTy (Term.Numeral n) = .Int := by
  unfold termTy; rw [show __eo_to_smt (Term.Numeral n) = SmtTerm.Numeral n from rfl, __smtx_typeof.eq_def]

theorem termTy_rational (q : native_Rat) : termTy (Term.Rational q) = .Real := by
  unfold termTy; rw [show __eo_to_smt (Term.Rational q) = SmtTerm.Rational q from rfl, __smtx_typeof.eq_def]

theorem termTy_boolean (b : native_Bool) : termTy (Term.Boolean b) = .Bool := by
  unfold termTy; rw [show __eo_to_smt (Term.Boolean b) = SmtTerm.Boolean b from rfl, __smtx_typeof.eq_def]

theorem termTyG_ite (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) x1) x2) x3) = (__smtx_typeof_ite (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) x1) x2) x3) = (SmtTerm.ite (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.ite (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_ite ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_not (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.not) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) SmtType.Bool SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.not) x1) = (SmtTerm.not (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.not (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) SmtType.Bool SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_or (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.or) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.or) x1) x2) = (SmtTerm.or (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.or (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_and (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.and) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.and) x1) x2) = (SmtTerm.and (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.and (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_imp (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.imp) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.imp) x1) x2) = (SmtTerm.imp (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.imp (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_xor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.xor) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Bool) (native_ite (native_Teq (((termTy x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.xor) x1) x2) = (SmtTerm.xor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.xor (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_eq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x1) x2) = (__smtx_typeof_eq (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.eq) x1) x2) = (SmtTerm.eq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG__at_purify (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_purify) x1) = (((termTy x1))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_purify) x1) = (SmtTerm._at_purify (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_purify (__eo_to_smt x1)) = ((__smtx_typeof (__eo_to_smt x1))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_plus (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.plus) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.plus) x1) x2) = (SmtTerm.plus (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.plus (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_neg (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.neg) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.neg) x1) x2) = (SmtTerm.neg (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.neg (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_mult (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mult) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mult) x1) x2) = (SmtTerm.mult (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.mult (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_lt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.lt) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.lt) x1) x2) = (SmtTerm.lt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.lt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_leq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.leq) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.leq) x1) x2) = (SmtTerm.leq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.leq (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_gt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.gt) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.gt) x1) x2) = (SmtTerm.gt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.gt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_geq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.geq) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.geq) x1) x2) = (SmtTerm.geq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.geq (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_to_real (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.to_real) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Real SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.to_real) x1) = (SmtTerm.to_real (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.to_real (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Real SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.to_int) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Real) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.to_int) x1) = (SmtTerm.to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.to_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Real) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_is_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.is_int) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Real) SmtType.Bool SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.is_int) x1) = (SmtTerm.is_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.is_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Real) SmtType.Bool SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_abs (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.abs) x1) = (__smtx_typeof_arith_overload_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.abs) x1) = (SmtTerm.abs (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.abs (__eo_to_smt x1)) = (__smtx_typeof_arith_overload_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG___eoo_neg_2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.__eoo_neg_2) x1) = (__smtx_typeof_arith_overload_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.__eoo_neg_2) x1) = (SmtTerm.uneg (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.uneg (__eo_to_smt x1)) = (__smtx_typeof_arith_overload_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_div (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div) x1) x2) = (SmtTerm.div (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.div (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_mod (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod) x1) x2) = (SmtTerm.mod (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.mod (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_divisible (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) x1) x2) = (SmtTerm.divisible (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.divisible (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_int_pow2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.int_pow2) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.int_pow2) x1) = (SmtTerm.int_pow2 (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.int_pow2 (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_int_log2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.int_log2) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.int_log2) x1) = (SmtTerm.int_log2 (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.int_log2 (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_int_ispow2 (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.int_ispow2) x1) = (native_ite (native_Teq (((__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) ((SmtType.Int)) SmtType.Bool))) SmtType.Bool) (native_ite (native_Teq (((__smtx_typeof_eq (((termTy x1))) (((native_ite (native_Teq (((native_ite (native_Teq (((termTy x1))) SmtType.Int) SmtType.Int SmtType.None))) SmtType.Int) SmtType.Int SmtType.None)))))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.int_ispow2) x1) = (SmtTerm.and (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)) (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1))))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.int_log2 (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.int_log2 (__eo_to_smt x1)))) SmtType.Int) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1)))) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1)))))) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.and (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)) (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1))))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.geq (__eo_to_smt x1) (SmtTerm.Numeral 0)))) SmtType.Bool) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.int_pow2 (SmtTerm.int_log2 (__eo_to_smt x1)))))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5]

theorem termTyG_div_total (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) x1) x2) = (SmtTerm.div_total (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.div_total (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_mod_total (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq (((termTy x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) x1) x2) = (SmtTerm.mod_total (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.mod_total (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_int_div_by_zero (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_int_div_by_zero) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_int_div_by_zero) x1) = (SmtTerm.div (__eo_to_smt x1) (SmtTerm.Numeral 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.div (__eo_to_smt x1) (SmtTerm.Numeral 0)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_mod_by_zero (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_mod_by_zero) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_mod_by_zero) x1) = (SmtTerm.mod (__eo_to_smt x1) (SmtTerm.Numeral 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.mod (__eo_to_smt x1) (SmtTerm.Numeral 0)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

theorem termTyG_select (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.select) x1) x2) = (__smtx_typeof_select (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.select) x1) x2) = (SmtTerm.select (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.select (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_select ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_store (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) x1) x2) x3) = (__smtx_typeof_store (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) x1) x2) x3) = (SmtTerm.store (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.store (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_store ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_concat (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x1) x2) = (__smtx_typeof_concat (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.concat) x1) x2) = (SmtTerm.concat (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.concat (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_concat ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnot (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.bvnot) x1) = (__smtx_typeof_bv_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.bvnot) x1) = (SmtTerm.bvnot (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnot (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvand (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvand) x1) x2) = (SmtTerm.bvand (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvand (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvor) x1) x2) = (SmtTerm.bvor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnand (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvnand) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvnand) x1) x2) = (SmtTerm.bvnand (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnand (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvnor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvnor) x1) x2) = (SmtTerm.bvnor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvxor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvxor) x1) x2) = (SmtTerm.bvxor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvxor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvxnor (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvxnor) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvxnor) x1) x2) = (SmtTerm.bvxnor (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvxnor (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvcomp (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) (SmtType.BitVec (native_nat_succ native_nat_zero))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvcomp) x1) x2) = (SmtTerm.bvcomp (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvcomp (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) (SmtType.BitVec (native_nat_succ native_nat_zero))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvneg (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.bvneg) x1) = (__smtx_typeof_bv_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.bvneg) x1) = (SmtTerm.bvneg (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvneg (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvadd (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvadd) x1) x2) = (SmtTerm.bvadd (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvadd (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvmul (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvmul) x1) x2) = (SmtTerm.bvmul (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvmul (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvudiv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvudiv) x1) x2) = (SmtTerm.bvudiv (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvudiv (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvurem (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvurem) x1) x2) = (SmtTerm.bvurem (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvurem (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsub (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsub) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsub) x1) x2) = (SmtTerm.bvsub (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsub (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsdiv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdiv) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdiv) x1) x2) = (SmtTerm.bvsdiv (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsdiv (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsrem (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsrem) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsrem) x1) x2) = (SmtTerm.bvsrem (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsrem (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsmod (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmod) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmod) x1) x2) = (SmtTerm.bvsmod (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsmod (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvult (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvult) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvult) x1) x2) = (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvule (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvule) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvule) x1) x2) = (SmtTerm.bvule (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvule (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvugt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvugt) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvugt) x1) x2) = (SmtTerm.bvugt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvugt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvuge (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvuge) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvuge) x1) x2) = (SmtTerm.bvuge (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvuge (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvslt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvslt) x1) x2) = (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsle (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsle) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsle) x1) x2) = (SmtTerm.bvsle (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsle (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsgt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsgt) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsgt) x1) x2) = (SmtTerm.bvsgt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsgt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsge (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsge) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsge) x1) x2) = (SmtTerm.bvsge (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsge (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvshl (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvshl) x1) x2) = (SmtTerm.bvshl (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvshl (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvlshr (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvlshr) x1) x2) = (SmtTerm.bvlshr (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvlshr (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvashr (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) x1) x2) = (__smtx_typeof_bv_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvashr) x1) x2) = (SmtTerm.bvashr (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvashr (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_bvite (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) x1) x2) x3) = (__smtx_typeof_ite (((__smtx_typeof_eq (((termTy x1))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.bvite) x1) x2) x3) = (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Binary 1 1)))) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x1) (SmtTerm.Binary 1 1)))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2]

theorem termTyG_bvuaddo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvuaddo) x1) x2) = (SmtTerm.bvuaddo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvuaddo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvnego (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.bvnego) x1) = (__smtx_typeof_bv_op_1_ret (((termTy x1))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.bvnego) x1) = (SmtTerm.bvnego (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvnego (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsaddo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsaddo) x1) x2) = (SmtTerm.bvsaddo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsaddo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvumulo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvumulo) x1) x2) = (SmtTerm.bvumulo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvumulo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsmulo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsmulo) x1) x2) = (SmtTerm.bvsmulo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsmulo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvusubo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvusubo) x1) x2) = (SmtTerm.bvusubo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvusubo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvssubo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvssubo) x1) x2) = (SmtTerm.bvssubo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvssubo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_bvsdivo (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdivo) x1) x2) = (__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsdivo) x1) x2) = (SmtTerm.bvsdivo (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvsdivo (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_bvultbv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvultbv) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvultbv) x1) x2) = (SmtTerm.ite (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.Binary 1 0) = (native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.ite (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.bvult (__eo_to_smt x1) (__eo_to_smt x2)))) ((__smtx_typeof (SmtTerm.Binary 1 1))) ((__smtx_typeof (SmtTerm.Binary 1 0)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

set_option linter.unusedSimpArgs false in
theorem termTyG_bvsltbv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.bvsltbv) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_bv_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.bvsltbv) x1) x2) = (SmtTerm.ite (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_bv_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.Binary 1 0) = (native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.ite (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.bvslt (__eo_to_smt x1) (__eo_to_smt x2)))) ((__smtx_typeof (SmtTerm.Binary 1 1))) ((__smtx_typeof (SmtTerm.Binary 1 0)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_from_bools (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_from_bools) x1) x2) = (__smtx_typeof_concat (((termTy x2))) (((__smtx_typeof_ite (((termTy x1))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))))))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_from_bools) x1) x2) = (SmtTerm.concat (__eo_to_smt x2) (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Binary 1 1) = (native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Binary 1 0) = (native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0)) = (__smtx_typeof_ite ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Binary 1 1))) ((__smtx_typeof (SmtTerm.Binary 1 0)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.concat (__eo_to_smt x2) (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0))) = (__smtx_typeof_concat ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.ite (__eo_to_smt x1) (SmtTerm.Binary 1 1) (SmtTerm.Binary 1 0))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

theorem termTyG_str_len (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_len) x1) = (__smtx_typeof_seq_op_1_ret (((termTy x1))) SmtType.Int) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_len) x1) = (SmtTerm.str_len (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_len (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_concat (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x1) x2) = (__smtx_typeof_seq_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_concat) x1) x2) = (SmtTerm.str_concat (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_concat (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_substr (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) x1) x2) x3) = (__smtx_typeof_str_substr (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) x1) x2) x3) = (SmtTerm.str_substr (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_contains (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) x1) x2) = (__smtx_typeof_seq_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) x1) x2) = (SmtTerm.str_contains (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_contains (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) x1) x2) x3) = (__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) x1) x2) x3) = (SmtTerm.str_replace (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_indexof (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) x1) x2) x3) = (__smtx_typeof_str_indexof (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) x1) x2) x3) = (SmtTerm.str_indexof (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_indexof (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_indexof ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_at (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) x1) x2) = (__smtx_typeof_str_at (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) x1) x2) = (SmtTerm.str_at (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_at (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_str_at ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_prefixof (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) x1) x2) = (__smtx_typeof_seq_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) x1) x2) = (SmtTerm.str_prefixof (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_prefixof (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_suffixof (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) x1) x2) = (__smtx_typeof_seq_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) x1) x2) = (SmtTerm.str_suffixof (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_suffixof (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_rev (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_rev) x1) = (__smtx_typeof_seq_op_1 (((termTy x1)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_rev) x1) = (SmtTerm.str_rev (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_rev (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1 ((__smtx_typeof (__eo_to_smt x1)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_update (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) x1) x2) x3) = (__smtx_typeof_str_update (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) x1) x2) x3) = (SmtTerm.str_update (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_update (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_update ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_lower (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_lower) x1) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) _v0 SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_lower) x1) = (SmtTerm.str_to_lower (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_lower (__eo_to_smt x1)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) _v0 SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_upper (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_upper) x1) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) _v0 SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_upper) x1) = (SmtTerm.str_to_upper (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_upper (__eo_to_smt x1)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) _v0 SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_code (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_code) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_code) x1) = (SmtTerm.str_to_code (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_code (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_from_code (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_from_code) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_code) x1) = (SmtTerm.str_from_code (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_from_code (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_is_digit (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_is_digit) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.Bool SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_is_digit) x1) = (SmtTerm.str_is_digit (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_is_digit (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.Bool SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_int) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_int) x1) = (SmtTerm.str_to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_from_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_from_int) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_from_int) x1) = (SmtTerm.str_from_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_from_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_lt (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) x1) x2) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) x1) x2) = (SmtTerm.str_lt (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_lt (__eo_to_smt x1) (__eo_to_smt x2)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_leq (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) x1) x2) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) x1) x2) = (SmtTerm.str_leq (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_leq (__eo_to_smt x1) (__eo_to_smt x2)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) _v0) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace_all (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) x1) x2) x3) = (__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) x1) x2) x3) = (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace_re (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) x1) x2) x3) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) x1) x2) x3) = (SmtTerm.str_replace_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_replace_re_all (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) x1) x2) x3) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) x1) x2) x3) = (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_indexof_re (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) x1) x2) x3) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) x1) x2) x3) = (SmtTerm.str_indexof_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_indexof_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_allchar : termTy (Term.UOp UserOp.re_allchar) = SmtType.RegLan := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.re_allchar) = SmtTerm.re_allchar from rfl]
  have h0 : __smtx_typeof SmtTerm.re_allchar = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_none : termTy (Term.UOp UserOp.re_none) = SmtType.RegLan := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.re_none) = SmtTerm.re_none from rfl]
  have h0 : __smtx_typeof SmtTerm.re_none = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_all : termTy (Term.UOp UserOp.re_all) = SmtType.RegLan := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.re_all) = SmtTerm.re_all from rfl]
  have h0 : __smtx_typeof SmtTerm.re_all = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_to_re (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_re) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_re) x1) = (SmtTerm.str_to_re (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_to_re (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_mult (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_mult) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_mult) x1) = (SmtTerm.re_mult (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_mult (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_plus (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_plus) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_plus) x1) = (SmtTerm.re_plus (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_plus (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_opt (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_opt) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_opt) x1) = (SmtTerm.re_opt (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_opt (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_comp (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.re_comp) x1) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_comp) x1) = (SmtTerm.re_comp (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_comp (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_range (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) x1) x2) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) _v0) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) x1) x2) = (SmtTerm.re_range (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_range (__eo_to_smt x1) (__eo_to_smt x2)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) _v0) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_concat (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) x1) x2) = (SmtTerm.re_concat (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_concat (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_inter (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) x1) x2) = (SmtTerm.re_inter (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_inter (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_union (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) x1) x2) = (SmtTerm.re_union (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_union (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_re_diff (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) x1) x2) = (native_ite (native_Teq (((termTy x1))) SmtType.RegLan) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) x1) x2) = (SmtTerm.re_diff (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.re_diff (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_str_in_re (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) x1) x2) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) SmtType.Bool SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) x1) x2) = (SmtTerm.str_in_re (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.str_in_re (__eo_to_smt x1) (__eo_to_smt x2)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) SmtType.Bool SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_seq_unit (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.seq_unit) x1) = let _v0 := (SmtType.Seq (((termTy x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.seq_unit) x1) = (SmtTerm.seq_unit (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.seq_unit (__eo_to_smt x1)) = let _v0 := (SmtType.Seq ((__smtx_typeof (__eo_to_smt x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_seq_nth (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.seq_nth) x1) x2) = (__smtx_typeof_seq_nth (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.seq_nth) x1) x2) = (SmtTerm.seq_nth (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.seq_nth (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_nth ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG__at_strings_deq_diff (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_deq_diff) x1) x2) = (__smtx_typeof_seq_diff (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_deq_diff) x1) x2) = (SmtTerm.seq_diff (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.seq_diff (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_seq_diff ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_stoi_result (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_stoi_result) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_eq (((termTy x2))) ((SmtType.Int))))) ((SmtType.Int)) (((native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) (((termTy x2)))))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_stoi_result) x1) x2) = (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (__eo_to_smt x2)))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_stoi_non_digit (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_strings_stoi_non_digit) x1) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((native_ite (native_Teq ((SmtType.RegLan)) SmtType.RegLan) (native_ite (native_Teq (((native_ite (native_Teq ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((native_ite (native_string_valid (native_string_lit "0")) (SmtType.Seq SmtType.Char) SmtType.None))) _v0) (native_ite (native_Teq (((native_ite (native_string_valid (native_string_lit "9")) (SmtType.Seq SmtType.Char) SmtType.None))) _v0) SmtType.RegLan SmtType.None) SmtType.None))) SmtType.RegLan) SmtType.RegLan SmtType.None))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None))) SmtType.RegLan) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_strings_stoi_non_digit) x1) = (SmtTerm.str_indexof_re (__eo_to_smt x1) (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) (SmtTerm.Numeral 0)) from rfl]
  have h0 : __smtx_typeof SmtTerm.re_allchar = SmtType.RegLan := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.String (native_string_lit "0")) = (native_ite (native_string_valid (native_string_lit "0")) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.String (native_string_lit "9")) = (native_ite (native_string_valid (native_string_lit "9")) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (SmtTerm.String (native_string_lit "0")))) _v0) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.String (native_string_lit "9")))) _v0) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9")))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) SmtType.RegLan) SmtType.RegLan SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) = (native_ite (native_Teq ((__smtx_typeof SmtTerm.re_allchar)) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9")))))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h6 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h7 : __smtx_typeof (SmtTerm.str_indexof_re (__eo_to_smt x1) (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) (SmtTerm.Numeral 0)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.Numeral 0))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_itos_result (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_itos_result) x1) x2) = (__smtx_typeof_ite (((__smtx_typeof_eq (((termTy x2))) ((SmtType.Int))))) ((SmtType.Int)) (((native_ite (native_Teq (((__smtx_typeof_str_substr (((native_ite (native_Teq (((termTy x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None))) ((SmtType.Int)) (((termTy x2)))))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_itos_result) x1) x2) = (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) = (__smtx_typeof_eq ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_from_int (__eo_to_smt x1)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)) = (__smtx_typeof_str_substr ((__smtx_typeof (SmtTerm.str_from_int (__eo_to_smt x1)))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2))) = (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))) = (__smtx_typeof_ite ((__smtx_typeof (SmtTerm.eq (__eo_to_smt x2) (SmtTerm.Numeral 0)))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt x1)) (SmtTerm.Numeral 0) (__eo_to_smt x2)))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_num_occur (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((__smtx_typeof_seq_op_1_ret (((__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int)))))))) SmtType.Int))) (((__smtx_typeof_seq_op_1_ret (((__smtx_typeof_seq_op_3 (((termTy x1))) (((termTy x2))) (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int)))))))) SmtType.Int)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur) x1) x2) = (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Numeral 1) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 1)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))))) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h6 : __smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) := by rw [__smtx_typeof.eq_def]
  have h7 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h8 : __smtx_typeof (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))))) ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_num_occur_re (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur_re) x1) x2) = (__smtx_typeof_arith_overload_op_2 (((__smtx_typeof_seq_op_1_ret ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int))))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None))) SmtType.Int))) (((__smtx_typeof_seq_op_1_ret ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((termTy x1))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) ((SmtType.Int)) ((SmtType.Int))))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None))) SmtType.Int)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur_re) x1) x2) = (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Numeral 0) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.Numeral 1) = SmtType.Int := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 1)))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h4 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h5 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Numeral 0))) ((__smtx_typeof (SmtTerm.Numeral 0)))) := by rw [__smtx_typeof.eq_def]
  have h6 : __smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h7 : __smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h8 : __smtx_typeof (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))) = (__smtx_typeof_arith_overload_op_2 ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))))) ((__smtx_typeof (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt x1) (__eo_to_smt x2) (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0))))))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem termTyG__at_strings_occur_index (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) x1) x2) x3) = (__smtx_typeof_str_indexof (((termTy x1))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) x1) x2) x3) = (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_str_indexof ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG__at_strings_occur_index_re (x1 x2 x3 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) x1) x2) x3) = (native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) x1) x2) x3) = (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x3)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_replace_all_result (x1 x2 x3 x4 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_all_result) x1) x2) x3) x4) = (__smtx_typeof_seq_op_3 (((__smtx_typeof_str_substr (((termTy x1))) (((__smtx_typeof_str_indexof (((termTy x1))) (((termTy x2))) (((termTy x4)))))) (((__smtx_typeof_seq_op_1_ret (((termTy x1))) SmtType.Int)))))) (((termTy x2))) (((termTy x3)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_all_result) x1) x2) x3) x4) = (SmtTerm.str_replace_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) = (__smtx_typeof_str_indexof ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x4)))) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.str_len (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)))) ((__smtx_typeof (SmtTerm.str_len (__eo_to_smt x1))))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) = (__smtx_typeof_seq_op_3 ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))))) ((__smtx_typeof (__eo_to_smt x2))) ((__smtx_typeof (__eo_to_smt x3)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_strings_replace_re_all_result (x1 x2 x3 x4 : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_re_all_result) x1) x2) x3) x4) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((__smtx_typeof_str_substr (((termTy x1))) (((native_ite (native_Teq (((termTy x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x4))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None))) (((__smtx_typeof_seq_op_1_ret (((termTy x1))) SmtType.Int)))))) _v0) (native_ite (native_Teq (((termTy x2))) SmtType.RegLan) (native_ite (native_Teq (((termTy x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_re_all_result) x1) x2) x3) x4) = (SmtTerm.str_replace_re_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) from rfl]
  have h0 : __smtx_typeof (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) = (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x1))) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x4))) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.str_len (__eo_to_smt x1)) = (__smtx_typeof_seq_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  have h2 : __smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) = (__smtx_typeof_str_substr ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)))) ((__smtx_typeof (SmtTerm.str_len (__eo_to_smt x1))))) := by rw [__smtx_typeof.eq_def]
  have h3 : __smtx_typeof (SmtTerm.str_replace_re_all (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))) (__eo_to_smt x2) (__eo_to_smt x3)) = let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((__smtx_typeof (SmtTerm.str_substr (__eo_to_smt x1) (SmtTerm._at_strings_occur_index_re (__eo_to_smt x1) (__eo_to_smt x2) (__eo_to_smt x4)) (SmtTerm.str_len (__eo_to_smt x1))))) _v0) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x2))) SmtType.RegLan) (native_ite (native_Teq ((__smtx_typeof (__eo_to_smt x3))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1, h2, h3]

theorem termTyG_tuple_unit : termTy (Term.UOp UserOp.tuple_unit) = let _v0 := (SmtType.Datatype (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)); (__smtx_typeof_guard_wf _v0 (__smtx_typeof_dt_cons_rec _v0 (__smtx_dt_resolve (__smtx_dd_lookup (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) native_nat_zero)) := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp UserOp.tuple_unit) = (SmtTerm.DtCons (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil) native_nat_zero) from rfl]
  have h0 : __smtx_typeof (SmtTerm.DtCons (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil) native_nat_zero) = let _v0 := (SmtType.Datatype (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)); (__smtx_typeof_guard_wf _v0 (__smtx_typeof_dt_cons_rec _v0 (__smtx_dt_resolve (__smtx_dd_lookup (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) native_nat_zero)) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_singleton (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.set_singleton) x1) = let _v0 := (SmtType.Set (((termTy x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.set_singleton) x1) = (SmtTerm.set_singleton (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_singleton (__eo_to_smt x1)) = let _v0 := (SmtType.Set ((__smtx_typeof (__eo_to_smt x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_union (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_union) x1) x2) = (__smtx_typeof_sets_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_union) x1) x2) = (SmtTerm.set_union (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_union (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_inter (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_inter) x1) x2) = (__smtx_typeof_sets_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_inter) x1) x2) = (SmtTerm.set_inter (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_inter (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_minus (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_minus) x1) x2) = (__smtx_typeof_sets_op_2 (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_minus) x1) x2) = (SmtTerm.set_minus (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_minus (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_member (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_member) x1) x2) = (__smtx_typeof_set_member (((termTy x1))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_member) x1) x2) = (SmtTerm.set_member (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_member (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_set_member ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_set_subset (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_subset) x1) x2) = (__smtx_typeof_sets_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Bool) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_subset) x1) x2) = (SmtTerm.set_subset (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_subset (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Bool) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG_set_insert (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.set_insert) x1) x2) = (__smtx_typeof_sets_op_2 ((let _v0 := (SmtType.Set (((termTy x1)))); (__smtx_typeof_guard_wf _v0 _v0))) (((termTy x2)))) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.set_insert) x1) x2) = (SmtTerm.set_union (SmtTerm.set_singleton (__eo_to_smt x1)) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.set_singleton (__eo_to_smt x1)) = let _v0 := (SmtType.Set ((__smtx_typeof (__eo_to_smt x1)))); (__smtx_typeof_guard_wf _v0 _v0) := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.set_union (SmtTerm.set_singleton (__eo_to_smt x1)) (__eo_to_smt x2)) = (__smtx_typeof_sets_op_2 ((__smtx_typeof (SmtTerm.set_singleton (__eo_to_smt x1)))) ((__smtx_typeof (__eo_to_smt x2)))) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

theorem termTyG_qdiv (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Real) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) x1) x2) = (SmtTerm.qdiv (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.qdiv (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Real) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_qdiv_total (x1 x2 : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) x1) x2) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) (((termTy x2))) SmtType.Real) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) x1) x2) = (SmtTerm.qdiv_total (__eo_to_smt x1) (__eo_to_smt x2)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.qdiv_total (__eo_to_smt x1) (__eo_to_smt x2)) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (__eo_to_smt x2))) SmtType.Real) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

set_option linter.unusedSimpArgs false in
theorem termTyG__at_div_by_zero (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp._at_div_by_zero) x1) = (__smtx_typeof_arith_overload_op_2_ret (((termTy x1))) ((SmtType.Real)) SmtType.Real) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_div_by_zero) x1) = (SmtTerm.qdiv (__eo_to_smt x1) (SmtTerm.Rational (native_mk_rational 0 1))) from rfl]
  have h0 : __smtx_typeof (SmtTerm.Rational (native_mk_rational 0 1)) = SmtType.Real := by rw [__smtx_typeof.eq_def]
  have h1 : __smtx_typeof (SmtTerm.qdiv (__eo_to_smt x1) (SmtTerm.Rational (native_mk_rational 0 1))) = (__smtx_typeof_arith_overload_op_2_ret ((__smtx_typeof (__eo_to_smt x1))) ((__smtx_typeof (SmtTerm.Rational (native_mk_rational 0 1)))) SmtType.Real) := by rw [__smtx_typeof.eq_def]
  simp only [h0, h1]

theorem termTyG_ubv_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.ubv_to_int) x1) = (__smtx_typeof_bv_op_1_ret (((termTy x1))) SmtType.Int) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.ubv_to_int) x1) = (SmtTerm.ubv_to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.ubv_to_int (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem termTyG_sbv_to_int (x1 : Term) : termTy (Term.Apply (Term.UOp UserOp.sbv_to_int) x1) = (__smtx_typeof_bv_op_1_ret (((termTy x1))) SmtType.Int) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.sbv_to_int) x1) = (SmtTerm.sbv_to_int (__eo_to_smt x1)) from rfl]
  have h0 : __smtx_typeof (SmtTerm.sbv_to_int (__eo_to_smt x1)) = (__smtx_typeof_bv_op_1_ret ((__smtx_typeof (__eo_to_smt x1))) SmtType.Int) := by rw [__smtx_typeof.eq_def]
  simp only [h0]

theorem nullTy_sound (op : UserOp) (r : SmtType) (h : nullTy op = some r) :
    termTy (Term.UOp op) = r := by
  cases op
  case re_allchar => cases h; exact termTyG_re_allchar
  case re_none => cases h; exact termTyG_re_none
  case re_all => cases h; exact termTyG_re_all
  case tuple_unit => cases h; exact termTyG_tuple_unit
  all_goals simp [nullTy] at h

theorem unTy_sound (op : UserOp) (r : (SmtType → SmtType)) (x1 : Term) (h : unTy op = some r) :
    termTy (Term.Apply (Term.UOp op) x1) = r (termTy x1) := by
  cases op
  case not => cases h; exact termTyG_not x1
  case _at_purify => cases h; exact termTyG__at_purify x1
  case to_real => cases h; exact termTyG_to_real x1
  case to_int => cases h; exact termTyG_to_int x1
  case is_int => cases h; exact termTyG_is_int x1
  case abs => cases h; exact termTyG_abs x1
  case __eoo_neg_2 => cases h; exact termTyG___eoo_neg_2 x1
  case int_pow2 => cases h; exact termTyG_int_pow2 x1
  case int_log2 => cases h; exact termTyG_int_log2 x1
  case int_ispow2 => cases h; exact termTyG_int_ispow2 x1
  case _at_int_div_by_zero => cases h; exact termTyG__at_int_div_by_zero x1
  case _at_mod_by_zero => cases h; exact termTyG__at_mod_by_zero x1
  case bvnot => cases h; exact termTyG_bvnot x1
  case bvneg => cases h; exact termTyG_bvneg x1
  case bvnego => cases h; exact termTyG_bvnego x1
  case str_len => cases h; exact termTyG_str_len x1
  case str_rev => cases h; exact termTyG_str_rev x1
  case str_to_lower => cases h; exact termTyG_str_to_lower x1
  case str_to_upper => cases h; exact termTyG_str_to_upper x1
  case str_to_code => cases h; exact termTyG_str_to_code x1
  case str_from_code => cases h; exact termTyG_str_from_code x1
  case str_is_digit => cases h; exact termTyG_str_is_digit x1
  case str_to_int => cases h; exact termTyG_str_to_int x1
  case str_from_int => cases h; exact termTyG_str_from_int x1
  case str_to_re => cases h; exact termTyG_str_to_re x1
  case re_mult => cases h; exact termTyG_re_mult x1
  case re_plus => cases h; exact termTyG_re_plus x1
  case re_opt => cases h; exact termTyG_re_opt x1
  case re_comp => cases h; exact termTyG_re_comp x1
  case seq_unit => cases h; exact termTyG_seq_unit x1
  case _at_strings_stoi_non_digit => cases h; exact termTyG__at_strings_stoi_non_digit x1
  case set_singleton => cases h; exact termTyG_set_singleton x1
  case _at_div_by_zero => cases h; exact termTyG__at_div_by_zero x1
  case ubv_to_int => cases h; exact termTyG_ubv_to_int x1
  case sbv_to_int => cases h; exact termTyG_sbv_to_int x1
  all_goals simp [unTy] at h

theorem typeof_prep (dd : SmtDatatypeDecl) (d : SmtDatatype) (tail : SmtTerm) :
    ∀ (n : Nat) (acc : SmtTerm), (∃ f x, acc = SmtTerm.Apply f x) →
      __smtx_typeof (__eo_to_smt_tuple_prepend_rec dd d tail n acc) =
        prepTy dd (__smtx_typeof tail) n (__smtx_typeof acc)
  | 0, acc, _ => by simp [__eo_to_smt_tuple_prepend_rec, prepTy]
  | n + 1, acc, hacc => by
    have ih := typeof_prep dd d tail n acc hacc
    rw [show __eo_to_smt_tuple_prepend_rec dd d tail (n + 1) acc =
      SmtTerm.Apply (__eo_to_smt_tuple_prepend_rec dd d tail n acc)
        (SmtTerm.Apply (SmtTerm.DtSel (native_string_lit "@Tuple") dd native_nat_zero n) tail) from rfl]
    have hf : ∃ f x, __eo_to_smt_tuple_prepend_rec dd d tail n acc = SmtTerm.Apply f x := by
      cases n with
      | zero => exact hacc
      | succ m => exact ⟨_, _, rfl⟩
    obtain ⟨f, x, hfx⟩ := hf
    rw [__smtx_typeof.eq_def]
    simp only [hfx]
    rw [← hfx, ih]
    rw [__smtx_typeof.eq_def (SmtTerm.Apply (SmtTerm.DtSel _ _ _ _) _)]
    rfl

theorem termTy_tuple (x1 x2 : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.tuple) x1) x2) = tupleTy (termTy x1) (termTy x2) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.tuple) x1) x2) =
    __eo_to_smt_tuple_prepend_of_type (__smtx_typeof (__eo_to_smt x2)) (__eo_to_smt x1)
      (__smtx_typeof (__eo_to_smt x1)) (__eo_to_smt x2) from rfl]
  generalize hT : __smtx_typeof (__eo_to_smt x2) = TT
  rw [__eo_to_smt_tuple_prepend_of_type.eq_def]
  split
  · simp only [tupleTy, native_ite]
    split
    · rw [typeof_prep _ _ _ _ _ ⟨_, _, rfl⟩, hT]
      congr 1
    · exact typeof_none
  · rename_i hne
    rw [typeof_none]
    unfold tupleTy; split
    · exact (hne _ _ _ rfl).elim
    · rfl

theorem binTy_sound (op : UserOp) (r : (SmtType → SmtType → SmtType)) (x1 x2 : Term) (h : binTy op = some r) :
    termTy (Term.Apply (Term.Apply (Term.UOp op) x1) x2) = r (termTy x1) (termTy x2) := by
  cases op
  case or => cases h; exact termTyG_or x1 x2
  case and => cases h; exact termTyG_and x1 x2
  case imp => cases h; exact termTyG_imp x1 x2
  case xor => cases h; exact termTyG_xor x1 x2
  case eq => cases h; exact termTyG_eq x1 x2
  case tuple => cases h; exact termTy_tuple x1 x2
  case plus => cases h; exact termTyG_plus x1 x2
  case neg => cases h; exact termTyG_neg x1 x2
  case mult => cases h; exact termTyG_mult x1 x2
  case lt => cases h; exact termTyG_lt x1 x2
  case leq => cases h; exact termTyG_leq x1 x2
  case gt => cases h; exact termTyG_gt x1 x2
  case geq => cases h; exact termTyG_geq x1 x2
  case div => cases h; exact termTyG_div x1 x2
  case mod => cases h; exact termTyG_mod x1 x2
  case divisible => cases h; exact termTyG_divisible x1 x2
  case div_total => cases h; exact termTyG_div_total x1 x2
  case mod_total => cases h; exact termTyG_mod_total x1 x2
  case select => cases h; exact termTyG_select x1 x2
  case concat => cases h; exact termTyG_concat x1 x2
  case bvand => cases h; exact termTyG_bvand x1 x2
  case bvor => cases h; exact termTyG_bvor x1 x2
  case bvnand => cases h; exact termTyG_bvnand x1 x2
  case bvnor => cases h; exact termTyG_bvnor x1 x2
  case bvxor => cases h; exact termTyG_bvxor x1 x2
  case bvxnor => cases h; exact termTyG_bvxnor x1 x2
  case bvcomp => cases h; exact termTyG_bvcomp x1 x2
  case bvadd => cases h; exact termTyG_bvadd x1 x2
  case bvmul => cases h; exact termTyG_bvmul x1 x2
  case bvudiv => cases h; exact termTyG_bvudiv x1 x2
  case bvurem => cases h; exact termTyG_bvurem x1 x2
  case bvsub => cases h; exact termTyG_bvsub x1 x2
  case bvsdiv => cases h; exact termTyG_bvsdiv x1 x2
  case bvsrem => cases h; exact termTyG_bvsrem x1 x2
  case bvsmod => cases h; exact termTyG_bvsmod x1 x2
  case bvult => cases h; exact termTyG_bvult x1 x2
  case bvule => cases h; exact termTyG_bvule x1 x2
  case bvugt => cases h; exact termTyG_bvugt x1 x2
  case bvuge => cases h; exact termTyG_bvuge x1 x2
  case bvslt => cases h; exact termTyG_bvslt x1 x2
  case bvsle => cases h; exact termTyG_bvsle x1 x2
  case bvsgt => cases h; exact termTyG_bvsgt x1 x2
  case bvsge => cases h; exact termTyG_bvsge x1 x2
  case bvshl => cases h; exact termTyG_bvshl x1 x2
  case bvlshr => cases h; exact termTyG_bvlshr x1 x2
  case bvashr => cases h; exact termTyG_bvashr x1 x2
  case bvuaddo => cases h; exact termTyG_bvuaddo x1 x2
  case bvsaddo => cases h; exact termTyG_bvsaddo x1 x2
  case bvumulo => cases h; exact termTyG_bvumulo x1 x2
  case bvsmulo => cases h; exact termTyG_bvsmulo x1 x2
  case bvusubo => cases h; exact termTyG_bvusubo x1 x2
  case bvssubo => cases h; exact termTyG_bvssubo x1 x2
  case bvsdivo => cases h; exact termTyG_bvsdivo x1 x2
  case bvultbv => cases h; exact termTyG_bvultbv x1 x2
  case bvsltbv => cases h; exact termTyG_bvsltbv x1 x2
  case _at_from_bools => cases h; exact termTyG__at_from_bools x1 x2
  case str_concat => cases h; exact termTyG_str_concat x1 x2
  case str_contains => cases h; exact termTyG_str_contains x1 x2
  case str_at => cases h; exact termTyG_str_at x1 x2
  case str_prefixof => cases h; exact termTyG_str_prefixof x1 x2
  case str_suffixof => cases h; exact termTyG_str_suffixof x1 x2
  case str_lt => cases h; exact termTyG_str_lt x1 x2
  case str_leq => cases h; exact termTyG_str_leq x1 x2
  case re_range => cases h; exact termTyG_re_range x1 x2
  case re_concat => cases h; exact termTyG_re_concat x1 x2
  case re_inter => cases h; exact termTyG_re_inter x1 x2
  case re_union => cases h; exact termTyG_re_union x1 x2
  case re_diff => cases h; exact termTyG_re_diff x1 x2
  case str_in_re => cases h; exact termTyG_str_in_re x1 x2
  case seq_nth => cases h; exact termTyG_seq_nth x1 x2
  case _at_strings_deq_diff => cases h; exact termTyG__at_strings_deq_diff x1 x2
  case _at_strings_stoi_result => cases h; exact termTyG__at_strings_stoi_result x1 x2
  case _at_strings_itos_result => cases h; exact termTyG__at_strings_itos_result x1 x2
  case _at_strings_num_occur => cases h; exact termTyG__at_strings_num_occur x1 x2
  case _at_strings_num_occur_re => cases h; exact termTyG__at_strings_num_occur_re x1 x2
  case set_union => cases h; exact termTyG_set_union x1 x2
  case set_inter => cases h; exact termTyG_set_inter x1 x2
  case set_minus => cases h; exact termTyG_set_minus x1 x2
  case set_member => cases h; exact termTyG_set_member x1 x2
  case set_subset => cases h; exact termTyG_set_subset x1 x2
  case set_insert => cases h; exact termTyG_set_insert x1 x2
  case qdiv => cases h; exact termTyG_qdiv x1 x2
  case qdiv_total => cases h; exact termTyG_qdiv_total x1 x2
  all_goals simp [binTy] at h

theorem terTy_sound (op : UserOp) (r : (SmtType → SmtType → SmtType → SmtType)) (x1 x2 x3 : Term) (h : terTy op = some r) :
    termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) x1) x2) x3) = r (termTy x1) (termTy x2) (termTy x3) := by
  cases op
  case ite => cases h; exact termTyG_ite x1 x2 x3
  case store => cases h; exact termTyG_store x1 x2 x3
  case bvite => cases h; exact termTyG_bvite x1 x2 x3
  case str_substr => cases h; exact termTyG_str_substr x1 x2 x3
  case str_replace => cases h; exact termTyG_str_replace x1 x2 x3
  case str_indexof => cases h; exact termTyG_str_indexof x1 x2 x3
  case str_update => cases h; exact termTyG_str_update x1 x2 x3
  case str_replace_all => cases h; exact termTyG_str_replace_all x1 x2 x3
  case str_replace_re => cases h; exact termTyG_str_replace_re x1 x2 x3
  case str_replace_re_all => cases h; exact termTyG_str_replace_re_all x1 x2 x3
  case str_indexof_re => cases h; exact termTyG_str_indexof_re x1 x2 x3
  case _at_strings_occur_index => cases h; exact termTyG__at_strings_occur_index x1 x2 x3
  case _at_strings_occur_index_re => cases h; exact termTyG__at_strings_occur_index_re x1 x2 x3
  all_goals simp [terTy] at h

theorem quaTy_sound (op : UserOp) (r : (SmtType → SmtType → SmtType → SmtType → SmtType)) (x1 x2 x3 x4 : Term) (h : quaTy op = some r) :
    termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp op) x1) x2) x3) x4) = r (termTy x1) (termTy x2) (termTy x3) (termTy x4) := by
  cases op
  case _at_strings_replace_all_result => cases h; exact termTyG__at_strings_replace_all_result x1 x2 x3 x4
  case _at_strings_replace_re_all_result => cases h; exact termTyG__at_strings_replace_re_all_result x1 x2 x3 x4
  all_goals simp [quaTy] at h

/-! ### Variables, datatypes and binders -/

theorem termTy_var (s : native_String) (T : Term) :
    termTy (Term.Var (Term.String s) T) = __smtx_typeof_guard_wf (__eo_to_smt_type T) (__eo_to_smt_type T) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Var (Term.String s) T) = SmtTerm.Var s (__eo_to_smt_type T) from rfl,
    __smtx_typeof.eq_def]

theorem termTy_dtcons (s : native_String) (dd : DatatypeDecl) (i : native_Nat) :
    termTy (Term.DtCons s dd i) = dtConsTy s dd i := by
  unfold termTy dtConsTy
  rw [show __eo_to_smt (Term.DtCons s dd i) = native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
      (SmtTerm.DtCons s (__eo_to_smt_datatype_decl dd) i) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte] <;> rw [__smtx_typeof.eq_def]

theorem termTy_dtsel (s : native_String) (dd : DatatypeDecl) (i j : native_Nat) :
    termTy (Term.DtSel s dd i j) = .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.DtSel s dd i j) = native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
      (SmtTerm.DtSel s (__eo_to_smt_datatype_decl dd) i j) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte] <;> rw [__smtx_typeof.eq_def]

theorem termTy_sel (s : native_String) (dd : DatatypeDecl) (i j : native_Nat) (x : Term) :
    termTy (Term.Apply (Term.DtSel s dd i j) x) = selTy s dd i j (termTy x) := by
  unfold termTy selTy
  rw [show __eo_to_smt (Term.Apply (Term.DtSel s dd i j) x) = SmtTerm.Apply (native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
      (SmtTerm.DtSel s (__eo_to_smt_datatype_decl dd) i j)) (__eo_to_smt x) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte]
  · rw [__smtx_typeof.eq_def]
  · rw [__smtx_typeof.eq_def]; simp only [typeof_none]

theorem termTy_tester (s : native_String) (dd : DatatypeDecl) (i : native_Nat) (x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.is (Term.DtCons s dd i)) x) = testerTy s dd i (termTy x) := by
  unfold termTy testerTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.is (Term.DtCons s dd i)) x) =
      SmtTerm.Apply (__eo_to_smt_tester (native_ite (__eo_to_smt_reserved_datatype_name s) SmtTerm.None
        (SmtTerm.DtCons s (__eo_to_smt_datatype_decl dd) i))) (__eo_to_smt x) from rfl]
  cases __eo_to_smt_reserved_datatype_name s <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte, __eo_to_smt_tester]
  · rw [__smtx_typeof.eq_def]
  · rw [__smtx_typeof.eq_def]; simp only [typeof_none]

theorem existsTy_eq (vs : Term) (F : SmtTerm) :
    __smtx_typeof (__eo_to_smt_exists vs F) = existsTy vs (__smtx_typeof F) := by
  fun_induction __eo_to_smt_exists vs F with
  | case1 F => rfl
  | case2 s T vs F ih => rw [__smtx_typeof.eq_def]; simp only [existsTy, ih]
  | case3 vs F h₁ h₂ =>
    rw [typeof_none]; unfold existsTy; split
    · exact absurd rfl h₁
    · rename_i s Ty vs'; exact absurd rfl (h₂ s Ty vs')
    · rfl

theorem termTy_forall_nil (F : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.forall) Term.__eo_List_nil) F) = .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.forall) Term.__eo_List_nil) F) = SmtTerm.None from rfl,
    typeof_none]

theorem termTy_exists_nil (F : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.exists) Term.__eo_List_nil) F) = .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.exists) Term.__eo_List_nil) F) = SmtTerm.None from rfl,
    typeof_none]

theorem termTy_forall (vs F : Term) (h : vs ≠ Term.__eo_List_nil) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F) = boolTy1 (existsTy vs (boolTy1 (termTy F))) := by
  unfold termTy
  have e : __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F) =
      SmtTerm.not (__eo_to_smt_exists vs (SmtTerm.not (__eo_to_smt F))) := by
    cases vs <;> first | rfl | exact absurd rfl h
  have hn : ∀ a : SmtTerm, __smtx_typeof (SmtTerm.not a) = boolTy1 (__smtx_typeof a) := fun a => by
    rw [__smtx_typeof.eq_def]; rfl
  rw [e, hn, existsTy_eq, hn]

theorem termTy_exists (vs F : Term) (h : vs ≠ Term.__eo_List_nil) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp.exists) vs) F) = existsTy vs (termTy F) := by
  unfold termTy
  have e : __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.exists) vs) F) =
      __eo_to_smt_exists vs (__eo_to_smt F) := by
    cases vs <;> first | rfl | exact absurd rfl h
  rw [e, existsTy_eq]

theorem termTy_seq_empty (T : Term) :
    termTy (Term.UOp1 UserOp1.seq_empty T) = seqEmptyTy (__eo_to_smt_type T) := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp1 UserOp1.seq_empty T) = __eo_to_smt_seq_empty (__eo_to_smt_type T) from rfl]
  cases __eo_to_smt_type T <;> simp only [__eo_to_smt_seq_empty, seqEmptyTy] <;> rw [__smtx_typeof.eq_def]

theorem termTy_set_empty (T : Term) :
    termTy (Term.UOp1 UserOp1.set_empty T) = setEmptyTy (__eo_to_smt_type T) := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp1 UserOp1.set_empty T) = __eo_to_smt_set_empty (__eo_to_smt_type T) from rfl]
  cases __eo_to_smt_type T <;> simp only [__eo_to_smt_set_empty, setEmptyTy] <;> rw [__smtx_typeof.eq_def]

theorem termTy_list_cons (x y : Term) :
    termTy (Term.Apply (Term.Apply Term.__eo_List_cons x) y) = .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply Term.__eo_List_cons x) y) =
      SmtTerm.Apply (SmtTerm.Apply SmtTerm.None (__eo_to_smt x)) (__eo_to_smt y) from rfl]
  have h : __smtx_typeof (SmtTerm.Apply SmtTerm.None (__eo_to_smt x)) = .None := by
    rw [__smtx_typeof.eq_def]; simp only [typeof_none]; rfl
  rw [__smtx_typeof.eq_def]; simp only [h]; rfl

theorem termTy_array_deq_diff (x y : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_array_deq_diff) x) y) = arrDeqTy (termTy x) (termTy y) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_array_deq_diff) x) y) =
      __eo_to_smt_array_deq_diff (__eo_to_smt x) (__smtx_typeof (__eo_to_smt x)) (__eo_to_smt y)
        (__smtx_typeof (__eo_to_smt y)) from rfl]
  cases hA : __smtx_typeof (__eo_to_smt x) <;> cases hB : __smtx_typeof (__eo_to_smt y) <;>
    simp only [__eo_to_smt_array_deq_diff, arrDeqTy, typeof_none] <;>
    rw [__smtx_typeof.eq_def] <;> simp only [hA, hB]

theorem termTy_sets_deq_diff (x y : Term) :
    termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_sets_deq_diff) x) y) = setDeqTy (termTy x) (termTy y) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp._at_sets_deq_diff) x) y) =
      __eo_to_smt_sets_deq_diff (__eo_to_smt x) (__smtx_typeof (__eo_to_smt x)) (__eo_to_smt y)
        (__smtx_typeof (__eo_to_smt y)) from rfl]
  cases hA : __smtx_typeof (__eo_to_smt x) <;> cases hB : __smtx_typeof (__eo_to_smt y) <;>
    simp only [__eo_to_smt_sets_deq_diff, setDeqTy, typeof_none] <;>
    rw [__smtx_typeof.eq_def] <;> simp only [hA, hB]

theorem typeof_set_empty (E : SmtType) :
    __smtx_typeof (SmtTerm.set_empty E) = __smtx_typeof_guard_wf (.Set E) (.Set E) := by
  rw [__smtx_typeof.eq_def]

theorem typeof_map_diff (a b : SmtTerm) :
    __smtx_typeof (SmtTerm.map_diff a b) = __smtx_typeof_map_diff (__smtx_typeof a) (__smtx_typeof b) := by
  rw [__smtx_typeof.eq_def]

theorem termTy_set_choose (x : Term) :
    termTy (Term.Apply (Term.UOp UserOp.set_choose) x) = setChooseTy (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.set_choose) x) = SmtTerm.map_diff (__eo_to_smt x)
      (SmtTerm.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof (__eo_to_smt x)))) from rfl,
    typeof_map_diff, typeof_set_empty]
  rfl

theorem termTy_set_is_empty (x : Term) :
    termTy (Term.Apply (Term.UOp UserOp.set_is_empty) x) = setIsEmptyTy (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.set_is_empty) x) = SmtTerm.eq (__eo_to_smt x)
      (SmtTerm.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof (__eo_to_smt x)))) from rfl]
  have he : ∀ a b : SmtTerm, __smtx_typeof (SmtTerm.eq a b) = __smtx_typeof_eq (__smtx_typeof a) (__smtx_typeof b) :=
    fun a b => by rw [__smtx_typeof.eq_def]
  rw [he, typeof_set_empty]
  rfl

theorem termTy_set_is_singleton (x : Term) :
    termTy (Term.Apply (Term.UOp UserOp.set_is_singleton) x) = setIsSingletonTy (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.set_is_singleton) x) = SmtTerm.eq (__eo_to_smt x)
      (SmtTerm.set_singleton (SmtTerm.map_diff (__eo_to_smt x)
        (SmtTerm.set_empty (__eo_to_smt_set_elem_type (__smtx_typeof (__eo_to_smt x)))))) from rfl]
  have hs : ∀ a : SmtTerm, __smtx_typeof (SmtTerm.set_singleton a) =
      (let S := SmtType.Set (__smtx_typeof a); __smtx_typeof_guard_wf S S) := fun a => by
    rw [__smtx_typeof.eq_def]
  have he : ∀ a b : SmtTerm, __smtx_typeof (SmtTerm.eq a b) = __smtx_typeof_eq (__smtx_typeof a) (__smtx_typeof b) :=
    fun a b => by rw [__smtx_typeof.eq_def]
  rw [he, hs, typeof_map_diff, typeof_set_empty]
  rfl

theorem skTy_eq (vs : Term) (G : SmtTerm) (n : Nat) :
    __smtx_typeof (__eo_to_smt_quantifiers_skolemize vs G n) = skTy vs (__smtx_typeof G) n := by
  fun_induction __eo_to_smt_quantifiers_skolemize vs G n with
  | case1 s T vs G =>
    rw [__smtx_typeof.eq_def]; simp only [skTy, choiceTy, existsTy_eq]
  | case2 =>
    rename_i ih
    rw [ih, __smtx_typeof.eq_def]
    simp only [skTy, __smtx_typeof_bindings]
    rw [__smtx_typeof.eq_def (SmtTerm.choice _ _ _)]
    simp only [choiceTy, existsTy_eq]
    rfl
  | case3 vs G n h₁ h₂ =>
    rw [typeof_none]; unfold skTy; split
    · rename_i s T vs'; exact (h₁ s T vs' rfl rfl).elim
    · rename_i s T vs' m; exact (h₂ s T vs' m rfl rfl).elim
    · rfl

theorem termTy_skolemize (vs F i : Term) :
    termTy (Term.UOp2 UserOp2._at_quantifiers_skolemize (Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F) i) =
      native_ite (__eo_to_smt_nat_is_valid i) (skTy vs (boolTy1 (termTy F)) (__eo_to_smt_nat i)) .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.UOp2 UserOp2._at_quantifiers_skolemize (Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F) i) =
      native_ite (__eo_to_smt_nat_is_valid i)
        (__eo_to_smt_quantifiers_skolemize vs (SmtTerm.not (__eo_to_smt F)) (__eo_to_smt_nat i)) SmtTerm.None from rfl]
  have hn : __smtx_typeof (SmtTerm.not (__eo_to_smt F)) = boolTy1 (__smtx_typeof (__eo_to_smt F)) := by
    rw [__smtx_typeof.eq_def]; rfl
  cases __eo_to_smt_nat_is_valid i <;> simp only [native_ite, Bool.false_eq_true, ↓reduceIte, typeof_none]
  rw [skTy_eq, hn]

theorem termTy_binary (w n : native_Int) :
    termTy (Term.Binary w n) = native_ite (native_and (native_zleq 0 w) (native_zeq n (native_mod_total n (native_int_pow2 w))))
      (.BitVec (native_int_to_nat w)) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Binary w n) = SmtTerm.Binary w n from rfl, __smtx_typeof.eq_def]

theorem termTy_stuck : termTy Term.Stuck = .None := by
  unfold termTy; rw [show __eo_to_smt Term.Stuck = SmtTerm.None from rfl, typeof_none]

theorem termTy_bvsize (x : Term) :
    termTy (Term.Apply (Term.UOp UserOp._at_bvsize) x) =
      native_ite (native_zleq 0 (__eo_to_smt_bv_size (termTy x))) .Int .None := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_bvsize) x) =
      (let n := __eo_to_smt_bv_size (__smtx_typeof (__eo_to_smt x))
       native_ite (native_zleq 0 n) (SmtTerm._at_purify (SmtTerm.Numeral n)) SmtTerm.None) from rfl]
  simp only
  cases native_zleq 0 (__eo_to_smt_bv_size (__smtx_typeof (__eo_to_smt x))) <;>
    simp only [native_ite, Bool.false_eq_true, ↓reduceIte, typeof_none]
  rw [__smtx_typeof.eq_def]; simp only [typeof_numeral]

theorem termTyI_repeat (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.repeat i) x) = __smtx_typeof_repeat (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.repeat i) x) = SmtTerm.repeat (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_zero_extend (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.zero_extend i) x) = __smtx_typeof_zero_extend (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.zero_extend i) x) = SmtTerm.zero_extend (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_sign_extend (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.sign_extend i) x) = __smtx_typeof_sign_extend (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.sign_extend i) x) = SmtTerm.sign_extend (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_rotate_left (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.rotate_left i) x) = __smtx_typeof_rotate_left (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.rotate_left i) x) = SmtTerm.rotate_left (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_rotate_right (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.rotate_right i) x) = __smtx_typeof_rotate_right (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.rotate_right i) x) = SmtTerm.rotate_right (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_re_exp (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.re_exp i) x) = __smtx_typeof_re_exp (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.re_exp i) x) = SmtTerm.re_exp (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_int_to_bv (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.int_to_bv i) x) = __smtx_typeof_int_to_bv (__eo_to_smt i) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.int_to_bv i) x) = SmtTerm.int_to_bv (__eo_to_smt i) (__eo_to_smt x) from rfl,
    __smtx_typeof.eq_def]

theorem termTyI_extract (i j x : Term) :
    termTy (Term.Apply (Term.UOp2 UserOp2.extract i j) x) = __smtx_typeof_extract (__eo_to_smt i) (__eo_to_smt j) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp2 UserOp2.extract i j) x) =
      SmtTerm.extract (__eo_to_smt i) (__eo_to_smt j) (__eo_to_smt x) from rfl, __smtx_typeof.eq_def]

theorem termTyI_re_loop (i j x : Term) :
    termTy (Term.Apply (Term.UOp2 UserOp2.re_loop i j) x) = __smtx_typeof_re_loop (__eo_to_smt i) (__eo_to_smt j) (termTy x) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp2 UserOp2.re_loop i j) x) =
      SmtTerm.re_loop (__eo_to_smt i) (__eo_to_smt j) (__eo_to_smt x) from rfl, __smtx_typeof.eq_def]

theorem idx1Ty_sound (op : UserOp1) (r : SmtTerm → SmtType → SmtType) (i x : Term) (h : idx1Ty op = some r) :
    termTy (Term.Apply (Term.UOp1 op i) x) = r (__eo_to_smt i) (termTy x) := by
  cases op
  case «repeat» => cases h; exact termTyI_repeat i x
  case zero_extend => cases h; exact termTyI_zero_extend i x
  case sign_extend => cases h; exact termTyI_sign_extend i x
  case rotate_left => cases h; exact termTyI_rotate_left i x
  case rotate_right => cases h; exact termTyI_rotate_right i x
  case re_exp => cases h; exact termTyI_re_exp i x
  case int_to_bv => cases h; exact termTyI_int_to_bv i x
  all_goals simp [idx1Ty] at h

theorem idx2Ty_sound (op : UserOp2) (r : SmtTerm → SmtTerm → SmtType → SmtType) (i j x : Term)
    (h : idx2Ty op = some r) :
    termTy (Term.Apply (Term.UOp2 op i j) x) = r (__eo_to_smt i) (__eo_to_smt j) (termTy x) := by
  cases op
  case extract => cases h; exact termTyI_extract i j x
  case re_loop => cases h; exact termTyI_re_loop i j x
  all_goals simp [idx2Ty] at h

theorem tupleSelTy_eq (X : SmtType) (I t : SmtTerm) (ht : __smtx_typeof t = X) :
    __smtx_typeof (__eo_to_smt_tuple_select X I t) = tupleSelTy X I := by
  unfold __eo_to_smt_tuple_select
  split
  · rename_i s s2 d n
    unfold tupleSelTy
    cases hc : native_and (native_and (native_streq s (native_string_lit "@Tuple"))
        (native_streq s2 (native_string_lit "@Tuple"))) (native_zleq 0 n) <;>
      simp only [native_ite, hc, Bool.false_eq_true, ↓reduceIte, typeof_none]
    rw [__smtx_typeof.eq_def]; simp only [ht]; rfl
  · rename_i h
    rw [typeof_none]; unfold tupleSelTy; split
    · rename_i s s2 d n; exact (h s s2 d n rfl rfl).elim
    · rfl

theorem termTy_tuple_select (i x : Term) :
    termTy (Term.Apply (Term.UOp1 UserOp1.tuple_select i) x) = tupleSelTy (termTy x) (__eo_to_smt i) := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.tuple_select i) x) =
      __eo_to_smt_tuple_select (__smtx_typeof (__eo_to_smt x)) (__eo_to_smt i) (__eo_to_smt x) from rfl]
  exact tupleSelTy_eq _ _ _ rfl

theorem termTyFallback_eq (t : Term) : termTyFallback t = termTy t := rfl

theorem nodeFallback_eq (t : Node) : nodeFallback t = termTyF t.toEo := rfl

theorem termTyF_eq (t : Term) : termTyF t = termTy t := by
  fun_induction termTyF t
  all_goals first
    | exact termTy_uconst _ _
    | exact termTyFallback_eq _
    | exact (termTy_numeral _).symm
    | exact (termTy_rational _).symm
    | exact (termTy_boolean _).symm
    | exact (termTy_string _).symm
    | exact (termTy_var _ _).symm
    | exact (termTy_dtcons _ _ _).symm
    | exact (termTy_dtsel _ _ _ _).symm
    | exact (termTy_forall_nil _).symm
    | exact (termTy_exists_nil _).symm
    | exact (termTy_seq_empty _).symm
    | exact (termTy_set_empty _).symm
    | exact (termTy_list_cons _ _).symm
    | exact (termTy_binary _ _).symm
    | exact termTy_stuck.symm
    | (rename_i ih; rw [ih]; exact (termTy_bvsize _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_tuple_select _ _).symm)
    | (rename_i h ih; rw [ih]; exact (idx1Ty_sound _ _ _ _ h).symm)
    | (rename_i h ih; rw [ih]; exact (idx2Ty_sound _ _ _ _ _ h).symm)
    | (rename_i ih; rw [ih]; exact (termTy_skolemize _ _ _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_set_choose _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_set_is_empty _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_set_is_singleton _).symm)
    | (rename_i iha ihb; rw [iha, ihb]; exact (termTy_array_deq_diff _ _).symm)
    | (rename_i iha ihb; rw [iha, ihb]; exact (termTy_sets_deq_diff _ _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_comp _ _ _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_sel _ _ _ _ _).symm)
    | (rename_i ih; rw [ih]; exact (termTy_tester _ _ _ _).symm)
    | (rename_i h ih; rw [ih]; exact (termTy_forall _ _ h).symm)
    | (rename_i h ih; rw [ih]; exact (termTy_exists _ _ h).symm)
    | (rename_i h; exact (nullTy_sound _ _ h).symm)
    | (rename_i h ih; rw [ih]; exact (unTy_sound _ _ _ h).symm)
    | (rename_i h iha ihb; rw [iha, ihb]; exact (binTy_sound _ _ _ _ h).symm)
    | (rename_i h iha ihb ihc; rw [iha, ihb, ihc]; exact (terTy_sound _ _ _ _ _ h).symm)
    | (rename_i h iha ihb ihc ihd; rw [iha, ihb, ihc, ihd]; exact (quaTy_sound _ _ _ _ _ _ h).symm)
    | (rename_i h ihf ihx; rw [ihf, ihx]; exact typeof_apply_isUHead h _)

theorem typedNil_eq (op : UserOp) (x : Term) : typedNil op x = typedNilOfType op (termTy x) := rfl


theorem map_one {l : List Node} {x : SmtType} (h : l.map smtType = [x]) : ∃ a, l = [a] ∧ a.smtType = x := by
  match l, h with | [a], h => exact ⟨a, rfl, by simpa using h⟩
theorem map_two {l : List Node} {x y : SmtType} (h : l.map smtType = [x, y]) :
    ∃ a b, l = [a, b] ∧ a.smtType = x ∧ b.smtType = y := by
  match l, h with | [a, b], h => simp at h; exact ⟨a, b, rfl, h.1, h.2⟩
theorem map_three {l : List Node} {x y z : SmtType} (h : l.map smtType = [x, y, z]) :
    ∃ a b c, l = [a, b, c] ∧ a.smtType = x ∧ b.smtType = y ∧ c.smtType = z := by
  match l, h with | [a, b, c], h => simp at h; exact ⟨a, b, c, rfl, h.1, h.2.1, h.2.2⟩
theorem map_ge2 {l : List Node} {x y : SmtType} {r : List SmtType} (h : l.map smtType = x :: y :: r) :
    ∃ a b rest, l = a :: b :: rest ∧ a.smtType = x := by
  match l, h with | a :: b :: rest, h => simp at h; exact ⟨a, b, rest, rfl, h.1⟩

theorem app_NOT (a : Term) : termTy (Kind.NOT.eoShape.toEo [a]) = boolTy1 (termTy a) := by
  show termTy (Term.Apply (Term.UOp UserOp.not) a) = _; exact termTy_not a

theorem app_NEG (a : Term) : termTy (Kind.NEG.eoShape.toEo [a]) = __smtx_typeof_arith_overload_op_1 (termTy a) := by
  show termTy (Term.Apply (Term.UOp UserOp.__eoo_neg_2) a) = _; exact termTy_eoo_neg_2 a

theorem app_TO_REAL (a : Term) : termTy (Kind.TO_REAL.eoShape.toEo [a]) = native_ite (native_Teq (termTy a) .Int) .Real .None := by
  show termTy (Term.Apply (Term.UOp UserOp.to_real) a) = _; exact termTy_to_real a

theorem app_IMPLIES (a b : Term) : termTy (Kind.IMPLIES.eoShape.toEo [a, b]) = boolTy2 (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.imp) a) b) = _; exact termTy_imp a b

theorem app_XOR (a b : Term) : termTy (Kind.XOR.eoShape.toEo [a, b]) = boolTy2 (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.xor) a) b) = _; exact termTy_xor a b

theorem app_EQUAL (a b : Term) : termTy (Kind.EQUAL.eoShape.toEo [a, b]) = __smtx_typeof_eq (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.eq) a) b) = _; exact termTy_eq a b

theorem app_SUB (a b : Term) : termTy (Kind.SUB.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2 (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.neg) a) b) = _; exact termTy_neg a b

theorem app_LT (a b : Term) : termTy (Kind.LT.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.lt) a) b) = _; exact termTy_lt a b

theorem app_LEQ (a b : Term) : termTy (Kind.LEQ.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.leq) a) b) = _; exact termTy_leq a b

theorem app_GT (a b : Term) : termTy (Kind.GT.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.gt) a) b) = _; exact termTy_gt a b

theorem app_GEQ (a b : Term) : termTy (Kind.GEQ.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.geq) a) b) = _; exact termTy_geq a b

theorem termTy_qdiv_total (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) a) b) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Real := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) a) b) = SmtTerm.qdiv_total (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def] <;> rfl

theorem app_DIVISION_TOTAL (a b : Term) : termTy (Kind.DIVISION_TOTAL.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Real := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv_total) a) b) = _; exact termTy_qdiv_total a b

theorem app_DIVISION (a b : Term) : termTy (Kind.DIVISION.eoShape.toEo [a, b]) = __smtx_typeof_arith_overload_op_2_ret (termTy a) (termTy b) .Real := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.qdiv) a) b) = _; exact termTy_qdiv a b

theorem app_ITE (c a b : Term) : termTy (Kind.ITE.eoShape.toEo [c, a, b]) = __smtx_typeof_ite (termTy c) (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.ite) c) a) b) = _; exact termTy_ite c a b

theorem app_AND (a b : Term) (r : List Term) : termTy (Kind.AND.eoShape.toEo (a :: b :: r)) = ((a :: b :: r).map termTy).foldr boolTy2 .Bool := by
  show termTy (eoRightAssocNil .and (Term.Boolean true) (a :: b :: r)) = _
  rw [termTy_ra .and boolTy2 termTy_and, termTy_true]
theorem app_OR (a b : Term) (r : List Term) : termTy (Kind.OR.eoShape.toEo (a :: b :: r)) = ((a :: b :: r).map termTy).foldr boolTy2 .Bool := by
  show termTy (eoRightAssocNil .or (Term.Boolean false) (a :: b :: r)) = _
  rw [termTy_ra .or boolTy2 termTy_or, termTy_false]
theorem app_ADD (a b : Term) (r : List Term) : termTy (Kind.ADD.eoShape.toEo (a :: b :: r)) =
    ((a :: b :: r).map termTy).foldr __smtx_typeof_arith_overload_op_2 (arithNilTy (termTy a)) := by
  show termTy (eoRightAssocNil .plus (typedNil .plus a) (a :: b :: r)) = _
  rw [typedNil_eq]
  rw [termTy_ra .plus _ termTy_plus, termTy_nil_plus]
theorem app_MULT (a b : Term) (r : List Term) : termTy (Kind.MULT.eoShape.toEo (a :: b :: r)) =
    ((a :: b :: r).map termTy).foldr __smtx_typeof_arith_overload_op_2 (arithNilTy (termTy a)) := by
  show termTy (eoRightAssocNil .mult (typedNil .mult a) (a :: b :: r)) = _
  rw [typedNil_eq]
  rw [termTy_ra .mult _ termTy_mult, termTy_nil_mult]

private theorem termTy_bvNil (op : UserOp) (T : SmtType)
    (h : op = .bvadd ∨ op = .bvmul ∨ op = .bvand ∨ op = .bvor ∨ op = .bvxor) :
    termTy (typedNilOfType op T) = bvNilTy T := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    cases T <;> simp only [typedNilOfType, bvNilTy, termTy_stuck, termTy_binary]
  all_goals rename_i w
  all_goals
    have hp : 0 < (2 : Int) ^ w := Int.pow_pos (by decide)
    have hmax := Int.emod_eq_of_lt (show 0 ≤ (2 : Int) ^ w - 1 by omega)
      (show (2 : Int) ^ w - 1 < (2 : Int) ^ w by omega)
    simp [native_ite, native_and, native_zeq, native_zleq, native_mod_total, native_int_pow2,
      native_zexp_total, native_int_to_nat, show ¬ (w : Int) < 0 by omega, hmax]

private theorem app_bvNary (k : Kind) (op : UserOp) (a b : Term) (r : List Term)
    (shape : k.eoShape = .rightAssocNil op .typed)
    (hop : ∀ x y, termTy (eoApp2 op x y) = __smtx_typeof_bv_op_2 (termTy x) (termTy y))
    (nil : op = .bvadd ∨ op = .bvmul ∨ op = .bvand ∨ op = .bvor ∨ op = .bvxor) :
    termTy (k.eoShape.toEo (a :: b :: r)) =
      ((a :: b :: r).map termTy).foldr __smtx_typeof_bv_op_2 (bvNilTy (termTy a)) := by
  rw [shape]
  change termTy (eoRightAssocNil op (typedNil op a) (a :: b :: r)) = _
  rw [typedNil_eq, termTy_ra op _ hop, termTy_bvNil op _ nil]

theorem app_STRING_LENGTH (a : Term) : termTy (Kind.STRING_LENGTH.eoShape.toEo [a]) = __smtx_typeof_seq_op_1_ret (termTy a) .Int := by
  show termTy (Term.Apply (Term.UOp UserOp.str_len) a) = _; exact termTy_str_len a

theorem app_STRING_SUBSTR (a b c : Term) : termTy (Kind.STRING_SUBSTR.eoShape.toEo [a, b, c]) = __smtx_typeof_str_substr (termTy a) (termTy b) (termTy c) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_substr) a) b) c) = _; exact termTy_str_substr a b c

theorem app_STRING_CONCAT (a b : Term) (r : List Term) (h : termTy a = .Seq .Char) :
    termTy (Kind.STRING_CONCAT.eoShape.toEo (a :: b :: r)) =
      ((a :: b :: r).map termTy).foldr __smtx_typeof_seq_op_2 (.Seq .Char) := by
  show termTy (eoRightAssocNil .str_concat (typedNil .str_concat a) (a :: b :: r)) = _
  rw [typedNil_eq]
  rw [termTy_ra .str_concat _ termTy_str_concat, h, termTy_nil_str_concat]

theorem map_toEo_ty (l : List Node) : (l.map toEo).map termTy = l.map smtType := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map, termTy_toEo, ih]

theorem termTy_abs (a : Term) : termTy (Term.Apply (Term.UOp UserOp.abs) a) =
    __smtx_typeof_arith_overload_op_1 (termTy a) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.abs) a) = SmtTerm.abs (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_ABS (a : Term) : termTy (Kind.ABS.eoShape.toEo [a]) =
    __smtx_typeof_arith_overload_op_1 (termTy a) := by
  show termTy (Term.Apply (Term.UOp UserOp.abs) a) = _; exact termTy_abs a

theorem termTy_to_int (a : Term) : termTy (Term.Apply (Term.UOp UserOp.to_int) a) =
    native_ite (native_Teq (termTy a) .Real) .Int .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.to_int) a) = SmtTerm.to_int (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_TO_INTEGER (a : Term) : termTy (Kind.TO_INTEGER.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .Real) .Int .None := by
  show termTy (Term.Apply (Term.UOp UserOp.to_int) a) = _; exact termTy_to_int a

theorem termTy_is_int (a : Term) : termTy (Term.Apply (Term.UOp UserOp.is_int) a) =
    native_ite (native_Teq (termTy a) .Real) .Bool .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.is_int) a) = SmtTerm.is_int (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_IS_INTEGER (a : Term) : termTy (Kind.IS_INTEGER.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .Real) .Bool .None := by
  show termTy (Term.Apply (Term.UOp UserOp.is_int) a) = _; exact termTy_is_int a

theorem termTy_div (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div) a) b) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div) a) b) = SmtTerm.div (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_INTS_DIVISION (a b : Term) : termTy (Kind.INTS_DIVISION.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div) a) b) = _; exact termTy_div a b

theorem termTy_mod (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod) a) b) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod) a) b) = SmtTerm.mod (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_INTS_MODULUS (a b : Term) : termTy (Kind.INTS_MODULUS.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod) a) b) = _; exact termTy_mod a b

theorem termTy_div_total (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) a) b) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) a) b) = SmtTerm.div_total (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_INTS_DIVISION_TOTAL (a b : Term) : termTy (Kind.INTS_DIVISION_TOTAL.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.div_total) a) b) = _; exact termTy_div_total a b

theorem termTy_mod_total (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) a) b) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) a) b) = SmtTerm.mod_total (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_INTS_MODULUS_TOTAL (a b : Term) : termTy (Kind.INTS_MODULUS_TOTAL.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Int .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.mod_total) a) b) = _; exact termTy_mod_total a b

theorem termTy_divisible (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) a) b) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Bool .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) a) b) = SmtTerm.divisible (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_DIVISIBLE (a b : Term) : termTy (Kind.DIVISIBLE.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) .Int) (native_ite (native_Teq (termTy b) .Int) .Bool .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.divisible) a) b) = _; exact termTy_divisible a b

theorem termTy_str_update (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) a) b) c) =
    __smtx_typeof_str_update (termTy a) (termTy b) (termTy c) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) a) b) c) = SmtTerm.str_update (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_UPDATE (a b c : Term) : termTy (Kind.STRING_UPDATE.eoShape.toEo [a, b, c]) =
    __smtx_typeof_str_update (termTy a) (termTy b) (termTy c) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_update) a) b) c) = _; exact termTy_str_update a b c

theorem termTy_select (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.select) a) b) =
    __smtx_typeof_select (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.select) a) b) = (SmtTerm.select (__eo_to_smt a) (__eo_to_smt b)) from rfl, __smtx_typeof.eq_def]

theorem termTy_store (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) a) b) c) =
    __smtx_typeof_store (termTy a) (termTy b) (termTy c) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) a) b) c) = (SmtTerm.store (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c)) from rfl, __smtx_typeof.eq_def]

theorem app_SELECT (a b : Term) : termTy (Kind.SELECT.eoShape.toEo [a, b]) =
    __smtx_typeof_select (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.select) a) b) = _; exact termTy_select a b

theorem app_STORE (a b c : Term) : termTy (Kind.STORE.eoShape.toEo [a, b, c]) =
    __smtx_typeof_store (termTy a) (termTy b) (termTy c) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.store) a) b) c) = _; exact termTy_store a b c

theorem app_STRING_CHARAT (a b : Term) : termTy (Kind.STRING_CHARAT.eoShape.toEo [a, b]) =
    __smtx_typeof_str_at (termTy a) (termTy b) := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_at) a) b) = _; exact termTy_str_at a b

theorem app_STRING_CONTAINS (a b : Term) : termTy (Kind.STRING_CONTAINS.eoShape.toEo [a, b]) =
    __smtx_typeof_seq_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_contains) a) b) = _; exact termTy_str_contains a b

theorem app_STRING_PREFIX (a b : Term) : termTy (Kind.STRING_PREFIX.eoShape.toEo [a, b]) =
    __smtx_typeof_seq_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_prefixof) a) b) = _; exact termTy_str_prefixof a b

theorem app_STRING_SUFFIX (a b : Term) : termTy (Kind.STRING_SUFFIX.eoShape.toEo [a, b]) =
    __smtx_typeof_seq_op_2_ret (termTy a) (termTy b) .Bool := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_suffixof) a) b) = _; exact termTy_str_suffixof a b

theorem termTy_str_lt (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) a) b) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) (.Seq .Char)) .Bool .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) a) b) = SmtTerm.str_lt (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_LT (a b : Term) : termTy (Kind.STRING_LT.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) (.Seq .Char)) .Bool .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_lt) a) b) = _; exact termTy_str_lt a b

theorem termTy_str_leq (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) a) b) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) (.Seq .Char)) .Bool .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) a) b) = SmtTerm.str_leq (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_LEQ (a b : Term) : termTy (Kind.STRING_LEQ.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) (.Seq .Char)) .Bool .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_leq) a) b) = _; exact termTy_str_leq a b

theorem app_STRING_INDEXOF (a b c : Term) : termTy (Kind.STRING_INDEXOF.eoShape.toEo [a, b, c]) =
    __smtx_typeof_str_indexof (termTy a) (termTy b) (termTy c) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof) a) b) c) = _; exact termTy_str_indexof a b c

theorem termTy_str_indexof_re (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) a) b) c) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) (native_ite (native_Teq (termTy c) .Int) .Int .None) .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) a) b) c) = SmtTerm.str_indexof_re (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_INDEXOF_RE (a b c : Term) : termTy (Kind.STRING_INDEXOF_RE.eoShape.toEo [a, b, c]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) (native_ite (native_Teq (termTy c) .Int) .Int .None) .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_indexof_re) a) b) c) = _; exact termTy_str_indexof_re a b c

theorem app_STRING_REPLACE (a b c : Term) : termTy (Kind.STRING_REPLACE.eoShape.toEo [a, b, c]) =
    __smtx_typeof_seq_op_3 (termTy a) (termTy b) (termTy c) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace) a) b) c) = _; exact termTy_str_replace a b c

theorem app_STRING_REPLACE_ALL (a b c : Term) : termTy (Kind.STRING_REPLACE_ALL.eoShape.toEo [a, b, c]) =
    __smtx_typeof_seq_op_3 (termTy a) (termTy b) (termTy c) := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_all) a) b) c) = _; exact termTy_str_replace_all a b c

theorem termTy_str_replace_re (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) a) b) c) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) (native_ite (native_Teq (termTy c) (.Seq .Char)) ((.Seq .Char)) .None) .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) a) b) c) = SmtTerm.str_replace_re (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_REPLACE_RE (a b c : Term) : termTy (Kind.STRING_REPLACE_RE.eoShape.toEo [a, b, c]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) (native_ite (native_Teq (termTy c) (.Seq .Char)) ((.Seq .Char)) .None) .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re) a) b) c) = _; exact termTy_str_replace_re a b c

theorem termTy_str_replace_re_all (a b c : Term) : termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) a) b) c) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) (native_ite (native_Teq (termTy c) (.Seq .Char)) ((.Seq .Char)) .None) .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) a) b) c) = SmtTerm.str_replace_re_all (__eo_to_smt a) (__eo_to_smt b) (__eo_to_smt c) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_REPLACE_RE_ALL (a b c : Term) : termTy (Kind.STRING_REPLACE_RE_ALL.eoShape.toEo [a, b, c]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) (native_ite (native_Teq (termTy c) (.Seq .Char)) ((.Seq .Char)) .None) .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp.str_replace_re_all) a) b) c) = _; exact termTy_str_replace_re_all a b c

theorem app_STRING_IS_DIGIT (a : Term) : termTy (Kind.STRING_IS_DIGIT.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .Bool .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_is_digit) a) = _; exact termTy_str_is_digit a

theorem app_STRING_ITOS (a : Term) : termTy (Kind.STRING_ITOS.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .Int) ((.Seq .Char)) .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_from_int) a) = _; exact termTy_str_from_int a

theorem app_STRING_STOI (a : Term) : termTy (Kind.STRING_STOI.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .Int .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_to_int) a) = _; exact termTy_str_to_int a

theorem app_STRING_TO_CODE (a : Term) : termTy (Kind.STRING_TO_CODE.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .Int .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_to_code) a) = _; exact termTy_str_to_code a

theorem app_STRING_FROM_CODE (a : Term) : termTy (Kind.STRING_FROM_CODE.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .Int) ((.Seq .Char)) .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_from_code) a) = _; exact termTy_str_from_code a

theorem termTy_str_to_lower (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_lower) a) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) ((.Seq .Char)) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_lower) a) = SmtTerm.str_to_lower (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_TO_LOWER (a : Term) : termTy (Kind.STRING_TO_LOWER.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) ((.Seq .Char)) .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_to_lower) a) = _; exact termTy_str_to_lower a

theorem termTy_str_to_upper (a : Term) : termTy (Term.Apply (Term.UOp UserOp.str_to_upper) a) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) ((.Seq .Char)) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.str_to_upper) a) = SmtTerm.str_to_upper (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_STRING_TO_UPPER (a : Term) : termTy (Kind.STRING_TO_UPPER.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) ((.Seq .Char)) .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_to_upper) a) = _; exact termTy_str_to_upper a

theorem app_STRING_REV (a : Term) : termTy (Kind.STRING_REV.eoShape.toEo [a]) =
    __smtx_typeof_seq_op_1 (termTy a) := by
  show termTy (Term.Apply (Term.UOp UserOp.str_rev) a) = _; exact termTy_str_rev a

theorem app_STRING_TO_REGEXP (a : Term) : termTy (Kind.STRING_TO_REGEXP.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) .RegLan .None := by
  show termTy (Term.Apply (Term.UOp UserOp.str_to_re) a) = _; exact termTy_str_to_re a

theorem app_STRING_IN_REGEXP (a b : Term) : termTy (Kind.STRING_IN_REGEXP.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) .RegLan) .Bool .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.str_in_re) a) b) = _; exact termTy_str_in_re a b

theorem termTy_re_none : termTy (Term.UOp UserOp.re_none) =
    .RegLan := by
  unfold termTy; rw [show __eo_to_smt (Term.UOp UserOp.re_none) = SmtTerm.re_none from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_NONE : termTy (Kind.REGEXP_NONE.eoShape.toEo []) =
    .RegLan := by
  show termTy (Term.UOp UserOp.re_none) = _; exact termTy_re_none

theorem termTy_re_all : termTy (Term.UOp UserOp.re_all) =
    .RegLan := by
  unfold termTy; rw [show __eo_to_smt (Term.UOp UserOp.re_all) = SmtTerm.re_all from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_ALL : termTy (Kind.REGEXP_ALL.eoShape.toEo []) =
    .RegLan := by
  show termTy (Term.UOp UserOp.re_all) = _; exact termTy_re_all

theorem termTy_re_allchar : termTy (Term.UOp UserOp.re_allchar) =
    .RegLan := by
  unfold termTy; rw [show __eo_to_smt (Term.UOp UserOp.re_allchar) = SmtTerm.re_allchar from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_ALLCHAR : termTy (Kind.REGEXP_ALLCHAR.eoShape.toEo []) =
    .RegLan := by
  show termTy (Term.UOp UserOp.re_allchar) = _; exact termTy_re_allchar

theorem termTy_re_diff (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) a) b) =
    native_ite (native_Teq (termTy a) .RegLan) (native_ite (native_Teq (termTy b) .RegLan) .RegLan .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) a) b) = SmtTerm.re_diff (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_DIFF (a b : Term) : termTy (Kind.REGEXP_DIFF.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) .RegLan) (native_ite (native_Teq (termTy b) .RegLan) .RegLan .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_diff) a) b) = _; exact termTy_re_diff a b

theorem termTy_re_mult (a : Term) : termTy (Term.Apply (Term.UOp UserOp.re_mult) a) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_mult) a) = SmtTerm.re_mult (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_STAR (a : Term) : termTy (Kind.REGEXP_STAR.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  show termTy (Term.Apply (Term.UOp UserOp.re_mult) a) = _; exact termTy_re_mult a

theorem termTy_re_plus (a : Term) : termTy (Term.Apply (Term.UOp UserOp.re_plus) a) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_plus) a) = SmtTerm.re_plus (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_PLUS (a : Term) : termTy (Kind.REGEXP_PLUS.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  show termTy (Term.Apply (Term.UOp UserOp.re_plus) a) = _; exact termTy_re_plus a

theorem termTy_re_opt (a : Term) : termTy (Term.Apply (Term.UOp UserOp.re_opt) a) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_opt) a) = SmtTerm.re_opt (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_OPT (a : Term) : termTy (Kind.REGEXP_OPT.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  show termTy (Term.Apply (Term.UOp UserOp.re_opt) a) = _; exact termTy_re_opt a

theorem termTy_re_range (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) a) b) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) (.Seq .Char)) .RegLan .None) .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) a) b) = SmtTerm.re_range (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_RANGE (a b : Term) : termTy (Kind.REGEXP_RANGE.eoShape.toEo [a, b]) =
    native_ite (native_Teq (termTy a) (.Seq .Char)) (native_ite (native_Teq (termTy b) (.Seq .Char)) .RegLan .None) .None := by
  show termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_range) a) b) = _; exact termTy_re_range a b

theorem termTy_re_comp (a : Term) : termTy (Term.Apply (Term.UOp UserOp.re_comp) a) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.re_comp) a) = SmtTerm.re_comp (__eo_to_smt a) from rfl, __smtx_typeof.eq_def]

theorem app_REGEXP_COMPLEMENT (a : Term) : termTy (Kind.REGEXP_COMPLEMENT.eoShape.toEo [a]) =
    native_ite (native_Teq (termTy a) .RegLan) .RegLan .None := by
  show termTy (Term.Apply (Term.UOp UserOp.re_comp) a) = _; exact termTy_re_comp a

theorem termTy_re_concat (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) b) = reTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_concat) a) b) = SmtTerm.re_concat (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]; rfl

theorem app_REGEXP_CONCAT (a b : Term) (r : List Term) : termTy (Kind.REGEXP_CONCAT.eoShape.toEo (a :: b :: r)) =
    ((a :: b :: r).map termTy).foldr reTy2 .RegLan := by
  show termTy (eoRightAssocNil .re_concat (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) (a :: b :: r)) = _
  rw [termTy_ra .re_concat reTy2 termTy_re_concat, show termTy (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) = SmtType.RegLan by rw [termTy_str_to_re, termTy_string]; rfl]

theorem termTy_re_inter (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) a) b) = reTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_inter) a) b) = SmtTerm.re_inter (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]; rfl

theorem app_REGEXP_INTER (a b : Term) (r : List Term) : termTy (Kind.REGEXP_INTER.eoShape.toEo (a :: b :: r)) =
    ((a :: b :: r).map termTy).foldr reTy2 .RegLan := by
  show termTy (eoRightAssocNil .re_inter (Term.UOp UserOp.re_all) (a :: b :: r)) = _
  rw [termTy_ra .re_inter reTy2 termTy_re_inter, termTy_re_all]

theorem termTy_re_union (a b : Term) : termTy (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) a) b) = reTy2 (termTy a) (termTy b) := by
  unfold termTy; rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.re_union) a) b) = SmtTerm.re_union (__eo_to_smt a) (__eo_to_smt b) from rfl, __smtx_typeof.eq_def]; rfl

theorem app_REGEXP_UNION (a b : Term) (r : List Term) : termTy (Kind.REGEXP_UNION.eoShape.toEo (a :: b :: r)) =
    ((a :: b :: r).map termTy).foldr reTy2 .RegLan := by
  show termTy (eoRightAssocNil .re_union (Term.UOp UserOp.re_none) (a :: b :: r)) = _
  rw [termTy_ra .re_union reTy2 termTy_re_union, termTy_re_none]

theorem map_zero {l : List Node} (h : l.map smtType = []) : l = [] := by simpa using h

set_option maxHeartbeats 2000000 in
/-! ### `distinct`: its typed list, ended by the nil of the first element's type -/

theorem typeof_not (a : SmtTerm) : __smtx_typeof (SmtTerm.not a) =
    native_ite (native_Teq (__smtx_typeof a) .Bool) .Bool .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_eq (a b : SmtTerm) : __smtx_typeof (SmtTerm.eq a b) =
    __smtx_typeof_eq (__smtx_typeof a) (__smtx_typeof b) := by
  rw [__smtx_typeof.eq_def]

theorem simpleTy_ne {T : SmtType} (h : simpleTy T = true) : T ≠ .None := by
  intro e; subst e; simp [simpleTy] at h

theorem simpleTy_rt : ∀ (T : SmtType), simpleTy T = true →
    ∃ U, TypeNode.ofSmt T = some U ∧ __eo_to_smt_type U.toEo = T
  | .Bool, _ => ⟨.boolean, by simp [TypeNode.ofSmt], rfl⟩
  | .Int, _ => ⟨.integer, by simp [TypeNode.ofSmt], rfl⟩
  | .Real, _ => ⟨.real, by simp [TypeNode.ofSmt], rfl⟩
  | .RegLan, _ => ⟨.regExp, by simp [TypeNode.ofSmt], rfl⟩
  | .USort i, _ => ⟨.sort i, by simp [TypeNode.ofSmt], rfl⟩
  | .BitVec w, _ => ⟨.bitVector w, by simp [TypeNode.ofSmt], by
      simp [TypeNode.toEo, __eo_to_smt_type, native_ite, native_zleq, native_int_to_nat]⟩
  | .Seq e, h => by
    by_cases hc : e = .Char
    · subst hc; exact ⟨.string, by simp [TypeNode.ofSmt], rfl⟩
    have he : simpleTy e = true := by cases e <;> simp_all [simpleTy]
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    refine ⟨.sequence U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; split <;> simp_all
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he]
  | .Set e, h => by
    have he : simpleTy e = true := by simpa [simpleTy] using h
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    refine ⟨.set U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; simp_all
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he]
  | .Map i e, h => by
    have hi : simpleTy i = true := by simp_all [simpleTy]
    have he : simpleTy e = true := by simp_all [simpleTy]
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    obtain ⟨V, hV, hI⟩ := simpleTy_rt i hi
    refine ⟨.array V U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; simp_all [Seq.seq]
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, hI, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he, simpleTy_ne hi]
  | .FunType i e, h => by
    have hi : simpleTy i = true := by simp_all [simpleTy]
    have he : simpleTy e = true := by simp_all [simpleTy]
    obtain ⟨U, hU, hT⟩ := simpleTy_rt e he
    obtain ⟨V, hV, hI⟩ := simpleTy_rt i hi
    refine ⟨.function V U, ?_, ?_⟩
    · rw [TypeNode.ofSmt.eq_def]; simp_all [Seq.seq]
    · simp [TypeNode.toEo, __eo_to_smt_type, hT, hI, __smtx_typeof_guard, native_ite, native_Teq, simpleTy_ne he, simpleTy_ne hi]


theorem eoOfSmt_simple {T : SmtType} (h : simpleTy T = true) :
    __eo_to_smt_type (TypeNode.eoOfSmt T) = T := by
  obtain ⟨U, hU, hT⟩ := simpleTy_rt T h
  simp [TypeNode.eoOfSmt, hU, hT]

theorem app_SEQ_CONCAT (a b : Term) (r : List Term) {E : SmtType} (h : termTy a = .Seq E)
    (hc : E ≠ .Char) (hs : simpleTy (.Seq E) = true) :
    termTy (Kind.STRING_CONCAT.eoShape.toEo (a :: b :: r)) =
      ((a :: b :: r).map termTy).foldr __smtx_typeof_seq_op_2 (seqEmptyTy (.Seq E)) := by
  show termTy (eoRightAssocNil .str_concat (typedNil .str_concat a) (a :: b :: r)) = _
  rw [typedNil_eq, termTy_ra .str_concat _ termTy_str_concat, h]
  have hn : typedNilOfType .str_concat (.Seq E) = Term.UOp1 UserOp1.seq_empty (TypeNode.eoOfSmt (.Seq E)) := by
    cases E <;> first | rfl | exact absurd rfl hc
  rw [hn, termTy_seq_empty, eoOfSmt_simple hs]

theorem seqCatTy_sound {l : List Node} {E T : SmtType} {a b : Node} {rest : List Node}
    (hl : l = a :: b :: rest) (ha : a.smtType = .Seq E) (h : seqCatTy E (l.map smtType) = some T) :
    termTy (Kind.STRING_CONCAT.eoShape.toEo (l.map toEo)) = T := by
  subst hl
  simp only [seqCatTy] at h
  split at h
  · rename_i hcs
    obtain rfl := Option.some.inj h
    rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl,
      app_SEQ_CONCAT _ _ _ (by rw [termTy_toEo]; exact ha) hcs.1 hcs.2, ← map_toEo_ty]; rfl
  · cases h

theorem app_SET_CHOOSE (a : Term) : termTy (Kind.SET_CHOOSE.eoShape.toEo [a]) = setChooseTy (termTy a) :=
  termTy_set_choose a
theorem app_SET_IS_EMPTY (a : Term) : termTy (Kind.SET_IS_EMPTY.eoShape.toEo [a]) = setIsEmptyTy (termTy a) :=
  termTy_set_is_empty a
theorem app_SET_IS_SINGLETON (a : Term) :
    termTy (Kind.SET_IS_SINGLETON.eoShape.toEo [a]) = setIsSingletonTy (termTy a) :=
  termTy_set_is_singleton a

/-- The element type of the typed list of `xs`, ended by `nil`. -/
theorem elem_ra (nil : Term) : ∀ xs : List Term,
    __eo_to_smt_typed_list_elem_type (eoRightAssocNil UserOp._at__at_TypedList_cons nil xs) =
      listElemTy (xs.map termTy) (__eo_to_smt_typed_list_elem_type nil)
  | [] => rfl
  | x :: xs => by
    simp only [eoRightAssocNil, eoApp2, List.map, listElemTy, List.foldr]
    rw [__eo_to_smt_typed_list_elem_type.eq_def]
    simp only [termTy]
    rw [elem_ra nil xs]; rfl

theorem typeof_and2 (a b : SmtTerm) : __smtx_typeof (SmtTerm.and a b) =
    native_ite (native_Teq (__smtx_typeof a) .Bool)
      (native_ite (native_Teq (__smtx_typeof b) .Bool) .Bool .None) .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_true : __smtx_typeof (SmtTerm.Boolean true) = .Bool := by
  rw [__smtx_typeof.eq_def]

theorem elem_cons {x xs : Term} {E : SmtType} (hE : E ≠ .None)
    (h : __eo_to_smt_typed_list_elem_type (Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) xs) = E) :
    __smtx_typeof (__eo_to_smt x) = E ∧ __eo_to_smt_typed_list_elem_type xs = E := by
  rw [__eo_to_smt_typed_list_elem_type.eq_def] at h
  simp only [native_ite, native_Teq] at h
  by_cases hc : __smtx_typeof (__eo_to_smt x) = __eo_to_smt_typed_list_elem_type xs
  · simp only [hc, decide_true, ↓reduceIte] at h; exact ⟨hc ▸ h, h⟩
  · simp only [hc, decide_false] at h; exact absurd h.symm hE

theorem elem_shape {xs : Term} {E : SmtType} (hE : E ≠ .None)
    (h : __eo_to_smt_typed_list_elem_type xs = E) :
    (∃ x ys, xs = Term.Apply (Term.Apply (Term.UOp UserOp._at__at_TypedList_cons) x) ys) ∨
      (∃ T, xs = Term.Apply (Term.UOp UserOp._at__at_TypedList_nil) T) := by
  rw [__eo_to_smt_typed_list_elem_type.eq_def] at h
  split at h
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact absurd h.symm hE

theorem typeof_pairs {s : SmtTerm} {E : SmtType} (hE : E ≠ .None) (hs : __smtx_typeof s = E) (xs : Term)
    (h : __eo_to_smt_typed_list_elem_type xs = E) :
    __smtx_typeof (__eo_to_smt_distinct_pairs s xs) = .Bool := by
  rcases elem_shape hE h with ⟨x, ys, hxs⟩ | ⟨T, rfl⟩
  · rw [hxs] at h ⊢
    obtain ⟨hx, hys⟩ := elem_cons hE h
    have ih := typeof_pairs hE hs ys hys
    rw [__eo_to_smt_distinct_pairs.eq_def]; simp only
    rw [typeof_and2, typeof_not, typeof_eq, hs, hx, ih]
    simp [__smtx_typeof_eq, __smtx_typeof_guard, native_ite, native_Teq, hE]
  · rw [__eo_to_smt_distinct_pairs.eq_def]; exact typeof_true
termination_by sizeOf xs
decreasing_by rw [hxs]; simp; omega

theorem typeof_distinct {E : SmtType} (hE : E ≠ .None) (xs : Term)
    (h : __eo_to_smt_typed_list_elem_type xs = E) :
    __smtx_typeof (__eo_to_smt_distinct xs) = .Bool := by
  rcases elem_shape hE h with ⟨x, ys, hxs⟩ | ⟨T, rfl⟩
  · rw [hxs] at h ⊢
    obtain ⟨hx, hys⟩ := elem_cons hE h
    have ih := typeof_distinct hE ys hys
    rw [__eo_to_smt_distinct.eq_def]; simp only
    rw [typeof_and2, typeof_pairs hE hx ys hys, ih]
    simp [native_ite, native_Teq]
  · rw [__eo_to_smt_distinct.eq_def]; exact typeof_true
termination_by sizeOf xs
decreasing_by rw [hxs]; simp; omega

/-- The type of `distinct` of a typed list. -/
theorem termTy_distinct (xs : Term) :
    termTy (Term.Apply (Term.UOp UserOp.distinct) xs) =
      native_ite (native_Teq (__eo_to_smt_typed_list_elem_type xs) .None) .None .Bool := by
  unfold termTy
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp.distinct) xs) =
    native_ite (native_Teq (__eo_to_smt_typed_list_elem_type xs) SmtType.None) SmtTerm.None
      (__eo_to_smt_distinct xs) from rfl]
  by_cases hE : __eo_to_smt_typed_list_elem_type xs = .None
  · simp [hE, native_ite, native_Teq, typeof_none]
  · simp [hE, native_ite, native_Teq, typeof_distinct hE xs rfl]


theorem app_DISTINCT (a b : Term) (r : List Term) {T : SmtType} (hT : termTy a = T) (hs : simpleTy T = true) :
    termTy (Kind.DISTINCT.eoShape.toEo (a :: b :: r)) =
      native_ite (native_Teq (listElemTy ((a :: b :: r).map termTy) (native_ite (__smtx_type_wf T) T .None)) .None)
        .None .Bool := by
  show termTy (if 2 ≤ (a :: b :: r).length then eoApp1 UserOp.distinct (eoRightAssocNil UserOp._at__at_TypedList_cons
    (typedNil UserOp._at__at_TypedList_cons a) (a :: b :: r)) else Term.Stuck) = _
  simp only [show 2 ≤ (a :: b :: r).length from by simp, ↓reduceIte]
  rw [eoApp1, termTy_distinct, elem_ra, typedNil_eq, hT]
  simp only [typedNilOfType, simpleTy_ne hs, ↓reduceIte]
  rw [__eo_to_smt_typed_list_elem_type.eq_def]; simp only [eoOfSmt_simple hs]

theorem distinctTy_sound {l : List Node} {T : SmtType} (h : distinctTy (l.map smtType) = some T) :
    termTy (Kind.DISTINCT.eoShape.toEo (l.map toEo)) = T := by
  match l, h with
  | a :: b :: rest, h =>
    simp only [List.map, distinctTy] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl,
        app_DISTINCT _ _ _ (termTy_toEo a) hs]
      simp only [List.map, map_toEo_ty, termTy_toEo]
    · cases h

/-! ### The kinds typed by the rule of their operator (`kindTyOp`) -/

theorem kindOp_shape {k : Kind} {op : UserOp} {n : Nat} (h : kindOp k = some (op, n)) :
    k.eoShape = .spine (Term.UOp op) (.exactly n) := by
  -- (by reduction of each kind, without `kindOp`'s equation lemmas)
  cases k <;> first
    | (cases h; done)
    | (injection h with h1; injection h1 with h2 h3; subst h2; subst h3; rfl)

theorem spineTy_sound (op : UserOp) : ∀ (xs : List Term) (T : SmtType),
    spineTy op (xs.map termTy) = some T → termTy (xs.foldl Term.Apply (Term.UOp op)) = T
  | [], T, h => nullTy_sound op T h
  | [a], T, h => by
    simp only [List.map, spineTy, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h; exact unTy_sound op r a hr
  | [a, b], T, h => by
    simp only [List.map, spineTy, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h; exact binTy_sound op r a b hr
  | [a, b, c], T, h => by
    simp only [List.map, spineTy, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h; exact terTy_sound op r a b c hr
  | [a, b, c, d], T, h => by
    simp only [List.map, spineTy, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h; exact quaTy_sound op r a b c d hr
  | _ :: _ :: _ :: _ :: _ :: _, T, h => by simp [spineTy] at h

theorem kindTyOp_sound {k : Kind} {l : List Node} {T : SmtType} (h : kindTyOp k (l.map smtType) = some T) :
    termTy (k.eoShape.toEo (l.map toEo)) = T := by
  unfold kindTyOp at h
  split at h
  · rename_i op n hk
    split at h
    · rename_i hlen
      rw [kindOp_shape hk]
      have hl : Arity.accepts (.exactly n) (l.map toEo).length = true := by simpa [Arity.accepts] using hlen
      simp only [AppShape.toEo, hl, ↓reduceIte]
      exact spineTy_sound op _ T (by rw [map_toEo_ty]; exact h)
    · simp at h
  · simp at h

theorem kindTy_sound {k : Kind} {l : List Node} {T : SmtType} (h : kindTy k (l.map smtType) = some T) :
    termTy (k.eoShape.toEo (l.map toEo)) = T := by
  unfold kindTy at h
  split at h
  all_goals first
    | (rename_i heq
       obtain ⟨a, rfl, rfl⟩ := map_one heq
       obtain rfl := Option.some.inj h
       simp only [List.map_cons, List.map_nil, ← termTy_toEo]
       first | with_reducible exact app_NOT _ | with_reducible exact app_NEG _ | with_reducible exact app_TO_REAL _ | with_reducible exact app_STRING_LENGTH _ | with_reducible exact app_ABS _ | with_reducible exact app_TO_INTEGER _ | with_reducible exact app_IS_INTEGER _ | with_reducible exact app_STRING_IS_DIGIT _ | with_reducible exact app_STRING_ITOS _ | with_reducible exact app_STRING_STOI _ | with_reducible exact app_STRING_TO_CODE _ | with_reducible exact app_STRING_FROM_CODE _ | with_reducible exact app_STRING_TO_LOWER _ | with_reducible exact app_STRING_TO_UPPER _ | with_reducible exact app_STRING_REV _ | with_reducible exact app_STRING_TO_REGEXP _ | with_reducible exact app_REGEXP_STAR _ | with_reducible exact app_REGEXP_PLUS _ | with_reducible exact app_REGEXP_OPT _ | with_reducible exact app_REGEXP_COMPLEMENT _ | with_reducible exact app_SET_CHOOSE _ | with_reducible exact app_SET_IS_EMPTY _ | with_reducible exact app_SET_IS_SINGLETON _)
    | (rename_i heq
       obtain ⟨a, b, rfl, rfl, rfl⟩ := map_two heq
       obtain rfl := Option.some.inj h
       simp only [List.map_cons, List.map_nil, ← termTy_toEo]
       first | with_reducible exact app_IMPLIES _ _ | with_reducible exact app_XOR _ _ | with_reducible exact app_EQUAL _ _ | with_reducible exact app_SUB _ _ | with_reducible exact app_LT _ _ | with_reducible exact app_LEQ _ _ | with_reducible exact app_GT _ _ | with_reducible exact app_GEQ _ _ | with_reducible exact app_DIVISION _ _ | with_reducible exact app_DIVISION_TOTAL _ _ | with_reducible exact app_INTS_DIVISION _ _ | with_reducible exact app_INTS_MODULUS _ _ | with_reducible exact app_INTS_DIVISION_TOTAL _ _ | with_reducible exact app_INTS_MODULUS_TOTAL _ _ | with_reducible exact app_DIVISIBLE _ _ | with_reducible exact app_STRING_CHARAT _ _ | with_reducible exact app_STRING_CONTAINS _ _ | with_reducible exact app_STRING_PREFIX _ _ | with_reducible exact app_STRING_SUFFIX _ _ | with_reducible exact app_STRING_LT _ _ | with_reducible exact app_STRING_LEQ _ _ | with_reducible exact app_STRING_IN_REGEXP _ _ | with_reducible exact app_REGEXP_DIFF _ _ | with_reducible exact app_REGEXP_RANGE _ _ | with_reducible exact app_SELECT _ _)
    | (rename_i heq
       obtain ⟨a, b, c, rfl, rfl, rfl, rfl⟩ := map_three heq
       obtain rfl := Option.some.inj h
       simp only [List.map_cons, List.map_nil, ← termTy_toEo]
       first | with_reducible exact app_ITE _ _ _ | with_reducible exact app_STRING_SUBSTR _ _ _ | with_reducible exact app_STRING_UPDATE _ _ _ | with_reducible exact app_STRING_INDEXOF _ _ _ | with_reducible exact app_STRING_INDEXOF_RE _ _ _ | with_reducible exact app_STRING_REPLACE _ _ _ | with_reducible exact app_STRING_REPLACE_ALL _ _ _ | with_reducible exact app_STRING_REPLACE_RE _ _ _ | with_reducible exact app_STRING_REPLACE_RE_ALL _ _ _ | with_reducible exact app_STORE _ _ _)
    | (rename_i heq
       obtain ⟨a, b, rest, rfl, rfl⟩ := map_ge2 heq
       obtain rfl := Option.some.inj h
       rw [← heq]
       first
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_AND, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_OR, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_ADD, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_REGEXP_CONCAT, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_REGEXP_INTER, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_REGEXP_UNION, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl, app_MULT, ← map_toEo_ty]; rfl)
         | (rw [show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl]
            first
            | rw [app_bvNary _ .bvadd _ _ _ rfl termTyG_bvadd (by simp)]
            | rw [app_bvNary _ .bvmul _ _ _ rfl termTyG_bvmul (by simp)]
            | rw [app_bvNary _ .bvand _ _ _ rfl termTyG_bvand (by simp)]
            | rw [app_bvNary _ .bvor _ _ _ rfl termTyG_bvor (by simp)]
            | rw [app_bvNary _ .bvxor _ _ _ rfl termTyG_bvxor (by simp)]
            rw [← map_toEo_ty]
            rfl))
    | (rename_i heq
       obtain ⟨a, b, rest, rfl, ha⟩ := map_ge2 heq
       obtain rfl := Option.some.inj h
       rw [← heq, show ((a :: b :: rest).map toEo) = a.toEo :: b.toEo :: rest.map toEo from rfl,
         app_STRING_CONCAT _ _ _ (by rw [termTy_toEo]; exact ha), ← map_toEo_ty]; rfl)
    | (rename_i heq
       have h0 : l = [] := map_zero heq
       subst h0
       obtain rfl := Option.some.inj h
       simp only [List.map_nil]
       first | with_reducible exact app_REGEXP_NONE | with_reducible exact app_REGEXP_ALL | with_reducible exact app_REGEXP_ALLCHAR)
    | (rename_i heq; rw [← heq] at h; exact distinctTy_sound h)
    | (rename_i heq
       obtain ⟨a, b, rest, hl, ha⟩ := map_ge2 heq
       rw [← heq] at h
       exact seqCatTy_sound hl ha h)
    | exact kindTyOp_sound h
    | (cases h; done)

theorem smtType_bool (b : Bool) : (Node.const (.boolean b)).smtType = .Bool := by
  simp only [smtType, toSmt, toEo, Const.toEo]
  rw [show __eo_to_smt (Term.Boolean b) = SmtTerm.Boolean b from rfl, __smtx_typeof.eq_def]
theorem smtType_int (n : Int) : (Node.const (.integer n)).smtType = .Int := by
  simp only [smtType, toSmt, toEo, Const.toEo]
  rw [show __eo_to_smt (Term.Numeral n) = SmtTerm.Numeral n from rfl, __smtx_typeof.eq_def]
theorem smtType_rat (q : Rat) : (Node.const (.rational q)).smtType = .Real := by
  simp only [smtType, toSmt, toEo, Const.toEo]
  rw [show __eo_to_smt (Term.Rational q) = SmtTerm.Rational q from rfl, __smtx_typeof.eq_def]
theorem smtType_var_integer (x : String) : (Node.var x .integer).smtType = .Int := by
  simp only [smtType, toSmt, toEo, TypeNode.toEo]
  rw [show __eo_to_smt (Term.UConst (constId x) (Term.UOp UserOp.Int)) = SmtTerm.UConst (native_uconst_id (constId x)) SmtType.Int from rfl, __smtx_typeof.eq_def]
  simp only
  rw [__smtx_typeof_guard_wf, __smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, __smtx_type_wf_rec] <;> first | rfl | (intros; contradiction) | simp
theorem smtType_var_boolean (x : String) : (Node.var x .boolean).smtType = .Bool := by
  simp only [smtType, toSmt, toEo, TypeNode.toEo]
  rw [show __eo_to_smt (Term.UConst (constId x) (Term.Bool)) = SmtTerm.UConst (native_uconst_id (constId x)) SmtType.Bool from rfl, __smtx_typeof.eq_def]
  simp only
  rw [__smtx_typeof_guard_wf, __smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, __smtx_type_wf_rec] <;> first | rfl | (intros; contradiction) | simp
theorem smtType_var_real (x : String) : (Node.var x .real).smtType = .Real := by
  simp only [smtType, toSmt, toEo, TypeNode.toEo]
  rw [show __eo_to_smt (Term.UConst (constId x) (Term.UOp UserOp.Real)) = SmtTerm.UConst (native_uconst_id (constId x)) SmtType.Real from rfl, __smtx_typeof.eq_def]
  simp only
  rw [__smtx_typeof_guard_wf, __smtx_type_wf, __smtx_type_wf_component, __smtx_inhabited_type, __smtx_type_wf_rec] <;> first | rfl | (intros; contradiction) | simp

theorem smtType_string (w : native_String) :
    (Node.const (.string w)).smtType = native_ite (native_string_valid w) (.Seq .Char) .None := by
  simp only [smtType, toSmt, toEo, Const.toEo]; exact termTy_string w
theorem smtType_var_string (x : String) : (Node.var x .string).smtType = .Seq .Char := by
  simp only [smtType, toSmt, toEo, TypeNode.toEo]
  rw [show __eo_to_smt (Term.UConst (constId x) (Term.Apply (Term.UOp UserOp.Seq) (Term.UOp UserOp.Char))) =
      SmtTerm.UConst (native_uconst_id (constId x)) (SmtType.Seq SmtType.Char) from rfl, __smtx_typeof.eq_def]
  simp only
  simp [__smtx_typeof_guard_wf, __smtx_type_wf, __smtx_type_wf_component, __smtx_type_wf_rec,
    __smtx_inhabited_type, native_ite, native_and]
theorem smtType_purify (t : Node) : (Node.skolem .PURIFY #[t]).smtType = t.smtType := by
  show termTy (Node.skolem .PURIFY #[t]).toEo = termTy t.toEo
  rw [Node.toEo]
  simp only [SkolemId.toEo]
  exact termTy_purify t.toEo

/-- A list of variables of types `Ts`, as translated. -/
inductive BinderOk : Term → List SmtType → Prop
  | nil : BinderOk Term.__eo_List_nil []
  | cons {s : native_String} {Ty vs : Term} {T : SmtType} {Ts : List SmtType} :
      __eo_to_smt_type Ty = T → __smtx_type_wf T = true → BinderOk vs Ts →
      BinderOk (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) Ty)) vs) (T :: Ts)

/-- A concatenation of (at least) `n` regular expressions. -/
def CatOk : SmtTerm → Nat → Prop
  | _, 0 => True
  | .re_concat a b, n + 1 => __smtx_typeof a = .RegLan ∧ __smtx_typeof b = .RegLan ∧ CatOk b n
  | _, _ + 1 => False

/-- What a node keeps is right: its type is that of its translation; a function
skolem, applied to an argument of its argument type, has its result type; and
the translation has the form that is kept. -/
def KeptOk (t : Node) : KeptTy → Prop
  | .none => True
  | .ty T => t.smtType = T
  | .fn A R => ∀ x : Term, termTy x = A → termTy ((nodeEoShape .APPLY_UF t.toEo).toEo [x]) = R
  | .uf F => (∃ i Ty, t.toEo = Term.UConst i Ty) ∧ t.smtType = F
  | .bvar T => (∃ s Ty, t.toEo = Term.Var (Term.String s) Ty ∧ __eo_to_smt_type Ty = T ∧ __smtx_type_wf T = true) ∧
      t.smtType = T
  | .binder Ts => BinderOk t.toEo Ts
  | .quant Ts => (∃ vs F, t.toEo = Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F ∧ BinderOk vs Ts ∧
      termTy F = .Bool) ∧ t.smtType = .Bool
  | .recat n => CatOk t.toSmt n ∧ t.smtType = .RegLan
  | .num i => t.toEo = Term.Numeral i ∧ t.smtType = .Int

theorem ty_ok' {t : Node} {k : KeptTy} {T : SmtType} (h : KeptOk t k) (ht : k.ty? = some T) : t.smtType = T := by
  cases k <;> simp only [KeptTy.ty?, Option.some.injEq, reduceCtorEq] at ht <;> subst ht
  · exact h
  · exact h.2
  · exact h.2
  · exact h.2
  · exact h.2
  · exact h.2

theorem ty_ok {t : Node} {T : SmtType} (h : KeptOk t t.kept) (ht : t.kept.ty? = some T) : t.smtType = T :=
  ty_ok' h ht

/-- What the children keep, as `kept` collects it. -/
def keptsOf (cs : List Node) : List KeptTy := cs.foldr (fun c acc => c.kept :: acc) []

theorem keptsOf_map (cs : List Node) : keptsOf cs = cs.map Node.kept := by
  induction cs with
  | nil => rfl
  | cons a l ih => simp only [keptsOf, List.foldr_cons, List.map_cons] at ih ⊢; rw [ih]

theorem keptTys_sound {cs : List Node} {ts : List SmtType}
    (hc : ∀ c ∈ cs, KeptOk c c.kept) (h : KeptTy.tys (cs.map Node.kept) = some ts) : ts = cs.map smtType := by
  induction cs generalizing ts with
  | nil => simp [KeptTy.tys] at h; simp [h]
  | cons a l ih =>
    simp only [List.map_cons, KeptTy.tys] at h
    cases hl : KeptTy.tys (l.map Node.kept) with
    | none => rw [hl] at h; cases h
    | some ts' =>
      rw [hl] at h
      cases ha : a.kept.ty? with
      | none => rw [ha] at h; cases h
      | some T =>
        rw [ha] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h; subst h
        have := ih (ts := ts') (fun c hm => hc c (by simp [hm])) hl
        rw [List.map_cons, ty_ok (hc a (by simp)) ha, this]

theorem bvars_sound {cs : List Node} {Ts : List SmtType}
    (hc : ∀ c ∈ cs, KeptOk c c.kept) (h : KeptTy.bvars (cs.map Node.kept) = some Ts) :
    BinderOk (eoList (cs.map Node.toEo)) Ts := by
  induction cs generalizing Ts with
  | nil => simp [KeptTy.bvars] at h; subst h; exact .nil
  | cons a l ih =>
    simp only [List.map_cons, KeptTy.bvars] at h
    cases hl : KeptTy.bvars (l.map Node.kept) with
    | none => rw [hl] at h; cases h
    | some Ts' =>
      rw [hl] at h
      have hak := hc a (by simp)
      cases ha : a.kept <;> rw [ha] at h hak <;> simp only [KeptTy.bvar?, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
      subst h
      obtain ⟨⟨s, Ty, he, hT, hwf⟩, -⟩ := hak
      simp only [List.map_cons, eoList]
      rw [he]
      exact .cons hT hwf (ih (fun c hm => hc c (by simp [hm])) hl)

theorem smtTyOf_sound : ∀ (T : TypeNode) {S : SmtType}, smtTyOf T = some S →
    __eo_to_smt_type T.toEo = S ∧ S ≠ .None := by
  intro T
  induction T using smtTyOf.induct with
  | case1 | case2 | case3 | case4 | case5 | case6 =>
    intro S h
    simp only [smtTyOf, Option.some.injEq] at h
    subst h
    refine ⟨?_, by simp⟩
    simp only [TypeNode.toEo]
    first | rfl | simp [__eo_to_smt_type, __smtx_typeof_guard, native_ite, native_Teq]
  | case7 e ih =>
    intro S h
    simp only [smtTyOf, Option.map_eq_some_iff] at h
    obtain ⟨E, hE, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hE
    refine ⟨?_, by simp⟩
    simp only [TypeNode.toEo]
    rw [show __eo_to_smt_type (Term.Apply (Term.UOp UserOp.Seq) e.toEo) =
      __smtx_typeof_guard (__eo_to_smt_type e.toEo) (SmtType.Seq (__eo_to_smt_type e.toEo)) from rfl, h1]
    simp [__smtx_typeof_guard, native_ite, native_Teq, h2]
  | case8 e ih =>
    intro S h
    simp only [smtTyOf, Option.map_eq_some_iff] at h
    obtain ⟨E, hE, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hE
    refine ⟨?_, by simp⟩
    simp only [TypeNode.toEo]
    rw [show __eo_to_smt_type (Term.Apply (Term.UOp UserOp.Set) e.toEo) =
      __smtx_typeof_guard (__eo_to_smt_type e.toEo) (SmtType.Set (__eo_to_smt_type e.toEo)) from rfl, h1]
    simp [__smtx_typeof_guard, native_ite, native_Teq, h2]
  | case9 a r iha ihr =>
    intro S h
    simp only [smtTyOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, R, hR, rfl⟩ := h
    obtain ⟨h1, h2⟩ := iha hA
    obtain ⟨h3, h4⟩ := ihr hR
    refine ⟨?_, by simp⟩
    simp only [TypeNode.toEo]
    rw [show __eo_to_smt_type (Term.Apply (Term.Apply Term.FunType a.toEo) r.toEo) =
      __smtx_typeof_guard (__eo_to_smt_type a.toEo) (__smtx_typeof_guard (__eo_to_smt_type r.toEo)
        (SmtType.FunType (__eo_to_smt_type a.toEo) (__eo_to_smt_type r.toEo))) from rfl, h1, h3]
    simp [__smtx_typeof_guard, native_ite, native_Teq, h2, h4]
  | case10 | case11 =>
    intro S h
    unfold smtTyOf at h
    split at h
    all_goals first
      | (simp_all; done)
      | (simp_all; obtain ⟨h1, h2⟩ := h; exact h2 ▸ h1)

theorem varTy_sound {T : TypeNode} {S : SmtType} (h : varTy T = some S) :
    __eo_to_smt_type T.toEo = S ∧ __smtx_type_wf S = true := by
  unfold varTy at h
  split at h
  · rename_i U hU
    split at h
    · rename_i hwf
      obtain rfl := Option.some.inj h
      exact ⟨(smtTyOf_sound T hU).1, hwf⟩
    · cases h
  · cases h

theorem smtType_var {x : String} {T : TypeNode} {S : SmtType} (h : varTy T = some S) : (Node.var x T).smtType = S := by
  obtain ⟨h1, h2⟩ := varTy_sound h
  simp only [smtType, toSmt, toEo]
  rw [show __eo_to_smt (Term.UConst (constId x) T.toEo) = SmtTerm.UConst (native_uconst_id (constId x)) (__eo_to_smt_type T.toEo)
    from rfl, h1, __smtx_typeof.eq_def]
  simp [__smtx_typeof_guard_wf, h2, native_ite]

theorem smtType_boundVar {x : String} {T : TypeNode} {S : SmtType} (h : varTy T = some S) :
    (Node.boundVar x T).smtType = S := by
  obtain ⟨h1, h2⟩ := varTy_sound h
  simp only [smtType, toSmt, toEo]
  rw [show __eo_to_smt (Term.Var (Term.String (native_string_lit x)) T.toEo) =
    SmtTerm.Var (native_string_lit x) (__eo_to_smt_type T.toEo) from rfl, h1, __smtx_typeof.eq_def]
  simp [__smtx_typeof_guard_wf, h2, native_ite]

/-- An existential formula over well-formed variables is a Boolean. -/
theorem typeof_exists {vs : Term} {Ts : List SmtType} (h : BinderOk vs Ts) {F : SmtTerm}
    (hF : __smtx_typeof F = .Bool) : __smtx_typeof (__eo_to_smt_exists vs F) = .Bool := by
  induction h with
  | nil => exact hF
  | cons hT hwf _ ih =>
    simp only [__eo_to_smt_exists]
    rw [__smtx_typeof.eq_def]
    simp [ih, hT, __smtx_typeof_guard_wf, hwf, native_ite, native_Teq]

theorem typeof_choice {s : native_String} {T : SmtType} {F : SmtTerm} (hwf : __smtx_type_wf T = true)
    (hF : __smtx_typeof F = .Bool) : __smtx_typeof (SmtTerm.choice s T F) = T := by
  rw [__smtx_typeof.eq_def]
  simp [hF, __smtx_typeof_guard_wf, hwf, native_ite, native_Teq]

/-- The skolem of the `n`-th variable has its type. -/
theorem typeof_skolemize {vs : Term} {Ts : List SmtType} (h : BinderOk vs Ts) :
    ∀ {G : SmtTerm} {n : Nat} {T : SmtType}, __smtx_typeof G = .Bool → Ts[n]? = some T →
      __smtx_typeof (__eo_to_smt_quantifiers_skolemize vs G n) = T := by
  induction h with
  | nil => intro G n T _ hn; simp at hn
  | @cons s Ty vs T' Ts hT hwf hvs ih =>
    intro G n T hG hn
    have hc : __smtx_typeof (SmtTerm.choice s T' (__eo_to_smt_exists vs G)) = T' :=
      typeof_choice hwf (typeof_exists hvs hG)
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      simp only [__eo_to_smt_quantifiers_skolemize, hT]
      exact hc
    | succ n =>
      simp only [List.getElem?_cons_succ] at hn
      simp only [__eo_to_smt_quantifiers_skolemize, hT]
      refine ih ?_ hn
      rw [__smtx_typeof.eq_def]
      simp [hc, hG, __smtx_typeof_bindings, __smtx_typeof_guard_wf, hwf, native_ite, native_Teq]

/-- A component of a concatenation of regular expressions is a string. -/
theorem compTy_string : ∀ (n : Nat) {R : SmtTerm} {m : Nat}, CatOk R m → n < m →
    compTy (.Seq .Char) R n = .Seq .Char := by
  intro n
  induction n with
  | zero =>
    intro R m h hm
    cases m with
    | zero => omega
    | succ m =>
      cases R <;> simp only [CatOk] at h
      simp only [compTy, splitTy, h.1, h.2.1]
      decide
  | succ n ih =>
    intro R m h hm
    cases m with
    | zero => omega
    | succ m =>
      cases R <;> simp only [CatOk] at h
      simp only [compTy, splitTy, h.1, h.2.1]
      have : __smtx_typeof_str_substr (.Seq .Char)
          (native_ite (native_Teq (.Seq .Char) (.Seq .Char)) (native_ite (native_Teq SmtType.RegLan .RegLan)
            (native_ite (native_Teq SmtType.RegLan .RegLan) .Int .None) .None) .None)
          (__smtx_typeof_arith_overload_op_2 (__smtx_typeof_seq_op_1_ret (.Seq .Char) .Int)
            (native_ite (native_Teq (.Seq .Char) (.Seq .Char)) (native_ite (native_Teq SmtType.RegLan .RegLan)
              (native_ite (native_Teq SmtType.RegLan .RegLan) .Int .None) .None) .None)) = .Seq .Char := by decide
      rw [this]
      exact ih h.2.2 (by omega)

theorem reTy2_inv {T U : SmtType} (h : reTy2 T U = .RegLan) : T = .RegLan ∧ U = .RegLan := by
  by_cases h1 : T = .RegLan <;> by_cases h2 : U = .RegLan <;> simp_all [reTy2, native_ite, native_Teq]

theorem kepts_one {l : List Node} {x : KeptTy} (h : l.map Node.kept = [x]) : ∃ a, l = [a] ∧ a.kept = x := by
  match l, h with | [a], h => exact ⟨a, rfl, by simpa using h⟩
theorem kepts_two {l : List Node} {x y : KeptTy} (h : l.map Node.kept = [x, y]) :
    ∃ a b, l = [a, b] ∧ a.kept = x ∧ b.kept = y := by
  match l, h with | [a, b], h => simp at h; exact ⟨a, b, rfl, h.1, h.2⟩
theorem kepts_three {l : List Node} {x y z : KeptTy} (h : l.map Node.kept = [x, y, z]) :
    ∃ a b c, l = [a, b, c] ∧ a.kept = x ∧ b.kept = y ∧ c.kept = z := by
  match l, h with | [a, b, c], h => simp at h; exact ⟨a, b, c, rfl, h.1, h.2.1, h.2.2⟩

/-- The translation of a concatenation of regular expressions. -/
theorem catOk_chain : ∀ (l : List Node),
    (l.map smtType).foldr reTy2 .RegLan = .RegLan →
    CatOk (__eo_to_smt (eoRightAssocNil UserOp.re_concat
      (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) (l.map toEo))) l.length ∧
    __smtx_typeof (__eo_to_smt (eoRightAssocNil UserOp.re_concat
      (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) (l.map toEo))) = .RegLan := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨trivial, ?_⟩
    simp only [List.map_nil, eoRightAssocNil]
    show termTy _ = _
    rw [termTy_str_to_re, termTy_string]
    decide
  | cons a l ih =>
    intro h
    simp only [List.map_cons, List.foldr_cons] at h
    obtain ⟨ha, hl⟩ := reTy2_inv h
    obtain ⟨i1, i2⟩ := ih hl
    simp only [List.map_cons, eoRightAssocNil, List.length_cons]
    rw [show ∀ x y, __eo_to_smt (eoApp2 UserOp.re_concat x y) = SmtTerm.re_concat (__eo_to_smt x) (__eo_to_smt y)
      from fun _ _ => rfl]
    refine ⟨⟨ha, i2, i1⟩, ?_⟩
    rw [__smtx_typeof.eq_def]
    have ha' : __smtx_typeof (__eo_to_smt a.toEo) = .RegLan := ha
    simp [ha', i2, native_ite, native_Teq]

theorem termTy_foldl_uhead : ∀ (xs : List Term) {f : Term}, UHead f →
    termTy (xs.foldl Term.Apply f) = (xs.map termTy).foldl __smtx_typeof_apply (termTy f)
  | [], _, _ => rfl
  | x :: xs, f, hf => by
    simp only [List.foldl, List.map]
    rw [termTy_foldl_uhead xs (UHead.app x hf), typeof_apply_uhead hf]

theorem skolem_toEo (id : SkolemId) (cs : Array Node) :
    (Node.skolem id cs).toEo = id.toEo (cs.toList.map Node.toEo) := by
  rw [Node.toEo]; simp

theorem termTy_stoi_non_digit (a : Term) (h : termTy a = .Seq .Char) :
    termTy (Term.Apply (Term.UOp UserOp._at_strings_stoi_non_digit) a) = .Int := by
  unfold termTy at h ⊢
  rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_strings_stoi_non_digit) a) = (SmtTerm.str_indexof_re (__eo_to_smt a) (SmtTerm.re_inter SmtTerm.re_allchar (SmtTerm.re_comp (SmtTerm.re_range (SmtTerm.String (native_string_lit "0")) (SmtTerm.String (native_string_lit "9"))))) (SmtTerm.Numeral 0)) from rfl]
  simp only [__smtx_typeof.eq_def (SmtTerm.str_indexof_re _ _ _), h, __smtx_typeof.eq_def (SmtTerm.re_inter _ _),
    __smtx_typeof.eq_def SmtTerm.re_allchar, __smtx_typeof.eq_def (SmtTerm.re_comp _),
    __smtx_typeof.eq_def (SmtTerm.re_range _ _), __smtx_typeof.eq_def (SmtTerm.String _),
    __smtx_typeof.eq_def (SmtTerm.Numeral _)]
  decide

theorem typeof_replace_all (a b c : SmtTerm) : __smtx_typeof (SmtTerm.str_replace_all a b c) =
    __smtx_typeof_seq_op_3 (__smtx_typeof a) (__smtx_typeof b) (__smtx_typeof c) := by
  rw [__smtx_typeof.eq_def]

theorem typeof_replace_re_all (a b c : SmtTerm) : __smtx_typeof (SmtTerm.str_replace_re_all a b c) =
    native_ite (native_Teq (__smtx_typeof a) (.Seq .Char)) (native_ite (native_Teq (__smtx_typeof b) .RegLan)
      (native_ite (native_Teq (__smtx_typeof c) (.Seq .Char)) (.Seq .Char) .None) .None) .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_occur (a b c : SmtTerm) : __smtx_typeof (SmtTerm._at_strings_occur_index a b c) =
    __smtx_typeof_str_indexof (__smtx_typeof a) (__smtx_typeof b) (__smtx_typeof c) := by
  rw [__smtx_typeof.eq_def]

theorem typeof_occur_re (a b c : SmtTerm) : __smtx_typeof (SmtTerm._at_strings_occur_index_re a b c) =
    native_ite (native_Teq (__smtx_typeof a) (.Seq .Char)) (native_ite (native_Teq (__smtx_typeof b) .RegLan)
      (native_ite (native_Teq (__smtx_typeof c) .Int) .Int .None) .None) .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_ite (a b c : SmtTerm) : __smtx_typeof (SmtTerm.ite a b c) =
    __smtx_typeof_ite (__smtx_typeof a) (__smtx_typeof b) (__smtx_typeof c) := by
  rw [__smtx_typeof.eq_def]

theorem typeof_to_int (a : SmtTerm) : __smtx_typeof (SmtTerm.str_to_int a) =
    native_ite (native_Teq (__smtx_typeof a) (.Seq .Char)) .Int .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_from_int (a : SmtTerm) : __smtx_typeof (SmtTerm.str_from_int a) =
    native_ite (native_Teq (__smtx_typeof a) .Int) (.Seq .Char) .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_div (a b : SmtTerm) : __smtx_typeof (SmtTerm.div a b) =
    native_ite (native_Teq (__smtx_typeof a) .Int) (native_ite (native_Teq (__smtx_typeof b) .Int) .Int .None) .None := by
  rw [__smtx_typeof.eq_def]

theorem typeof_mod (a b : SmtTerm) : __smtx_typeof (SmtTerm.mod a b) =
    native_ite (native_Teq (__smtx_typeof a) .Int) (native_ite (native_Teq (__smtx_typeof b) .Int) .Int .None) .None := by
  rw [__smtx_typeof.eq_def]

/-- Types the translation of a skolem, whose arguments have the types `hs`. -/
macro "skolem_ty" t:term : tactic =>
  `(tactic| (
    simp only [termTy] at *
    rw [show __eo_to_smt _ = $t from rfl]
    simp only [typeof_replace_all, typeof_replace_re_all, typeof_occur, typeof_occur_re, typeof_ite, typeof_eq,
      typeof_to_int, typeof_from_int, typeof_div, typeof_mod, typeof_substr, typeof_neg, typeof_len,
      typeof_numeral, *]
    decide))

theorem skolemTy_sound {id : SkolemId} {cs : Array Node} :
    KeptOk (.skolem id cs) (skolemTy id (cs.toList.map smtType)) := by
  obtain ⟨l⟩ := cs
  simp only
  unfold skolemTy
  split
  all_goals rename_i heq
  · obtain ⟨a, rfl, rfl⟩ := map_one heq
    exact smtType_purify a
  · obtain rfl := map_zero heq
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.UOp UserOp._at_int_div_by_zero) x) = _
    skolem_ty (SmtTerm.div (__eo_to_smt x) (SmtTerm.Numeral 0))
  · obtain rfl := map_zero heq
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.UOp UserOp._at_mod_by_zero) x) = _
    skolem_ty (SmtTerm.mod (__eo_to_smt x) (SmtTerm.Numeral 0))
  · obtain rfl := map_zero heq
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.UOp UserOp._at_div_by_zero) x) = _
    unfold termTy at hx ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp UserOp._at_div_by_zero) x) =
      SmtTerm.qdiv (__eo_to_smt x) (SmtTerm.Rational (native_mk_rational 0 1)) from rfl]
    have hq : ∀ a b, __smtx_typeof (SmtTerm.qdiv a b) =
        __smtx_typeof_arith_overload_op_2_ret (__smtx_typeof a) (__smtx_typeof b) .Real := by
      intro a b; rw [__smtx_typeof.eq_def]
    have hr : ∀ r, __smtx_typeof (SmtTerm.Rational r) = .Real := by intro r; rw [__smtx_typeof.eq_def]
    rw [hq, hx, hr]
    rfl
  · obtain ⟨a, rfl, ha⟩ := map_one heq
    show termTy (Node.toEo _) = _
    rw [skolem_toEo]
    exact termTy_stoi_non_digit a.toEo ha
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    show termTy (Node.toEo _) = _
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur) a.toEo) b.toEo) = _
    skolem_ty (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_all (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))))
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    show termTy (Node.toEo _) = _
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_num_occur_re) a.toEo) b.toEo) = _
    skolem_ty (SmtTerm.neg (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm.Numeral 0) (SmtTerm.Numeral 1)))) (SmtTerm.str_len (SmtTerm.str_replace_re_all (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm.Numeral 0) (SmtTerm.Numeral 0)))))
  · obtain ⟨a, rfl, ha⟩ := map_one heq
    rw [← termTy_toEo] at ha
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_stoi_result) a.toEo) x) = _
    skolem_ty (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm.Numeral 0) (__eo_to_smt x))))
  · obtain ⟨a, rfl, ha⟩ := map_one heq
    rw [← termTy_toEo] at ha
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_itos_result) a.toEo) x) = _
    skolem_ty (SmtTerm.ite (SmtTerm.eq (__eo_to_smt x) (SmtTerm.Numeral 0)) (SmtTerm.Numeral 0) (SmtTerm.str_to_int (SmtTerm.str_substr (SmtTerm.str_from_int (__eo_to_smt a.toEo)) (SmtTerm.Numeral 0) (__eo_to_smt x))))
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index) a.toEo) b.toEo) x) = _
    skolem_ty (SmtTerm._at_strings_occur_index (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (__eo_to_smt x))
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_occur_index_re) a.toEo) b.toEo) x) = _
    skolem_ty (SmtTerm._at_strings_occur_index_re (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (__eo_to_smt x))
  · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := map_three heq
    rw [← termTy_toEo] at ha hb hc
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_all_result) a.toEo) b.toEo) c.toEo) x) = _
    skolem_ty (SmtTerm.str_replace_all (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm._at_strings_occur_index (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (__eo_to_smt x)) (SmtTerm.str_len (__eo_to_smt a.toEo))) (__eo_to_smt b.toEo) (__eo_to_smt c.toEo))
  · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := map_three heq
    rw [← termTy_toEo] at ha hb hc
    intro x hx
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_replace_re_all_result) a.toEo) b.toEo) c.toEo) x) = _
    skolem_ty (SmtTerm.str_replace_re_all (SmtTerm.str_substr (__eo_to_smt a.toEo) (SmtTerm._at_strings_occur_index_re (__eo_to_smt a.toEo) (__eo_to_smt b.toEo) (__eo_to_smt x)) (SmtTerm.str_len (__eo_to_smt a.toEo))) (__eo_to_smt b.toEo) (__eo_to_smt c.toEo))
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    subst ha hb
    show termTy (Node.toEo _) = _
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_sets_deq_diff) a.toEo) b.toEo) = _
    exact termTy_sets_deq_diff _ _
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    subst ha hb
    show termTy (Node.toEo _) = _
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_strings_deq_diff) a.toEo) b.toEo) = _
    exact termTyG__at_strings_deq_diff _ _
  · obtain ⟨a, b, rfl, ha, hb⟩ := map_two heq
    rw [← termTy_toEo] at ha hb
    subst ha hb
    show termTy (Node.toEo _) = _
    rw [skolem_toEo]
    show termTy (Term.Apply (Term.Apply (Term.UOp UserOp._at_array_deq_diff) a.toEo) b.toEo) = _
    exact termTy_array_deq_diff _ _
  · trivial

theorem indexedTy_sound {k : Kind} {is : Array Int} {l : List Node} {T : SmtType}
    (h : indexedTy k is.toList (l.map smtType) = some T) :
    termTy ((Op.indexed k is).eoShape.toEo (l.map toEo)) = T := by
  obtain ⟨is⟩ := is
  simp only at h
  unfold indexedTy at h
  split at h
  · rename_i i heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    split at h
    · rename_i hi
      obtain rfl := Option.some.inj h
      show termTy (Term.Apply (Term.UOp1 UserOp1.re_exp (Term.Numeral i)) a.toEo) = _
      rw [← termTy_toEo] at ha
      unfold termTy at ha ⊢
      rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.re_exp (Term.Numeral i)) a.toEo) =
        SmtTerm.re_exp (SmtTerm.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
      simp [ha, __smtx_typeof_re_exp, native_ite, native_zleq, hi]
    · cases h
  · rename_i i j heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    split at h
    · rename_i hi
      obtain rfl := Option.some.inj h
      show termTy (Term.Apply (Term.UOp2 UserOp2.re_loop (Term.Numeral i) (Term.Numeral j)) a.toEo) = _
      rw [← termTy_toEo] at ha
      unfold termTy at ha ⊢
      rw [show __eo_to_smt (Term.Apply (Term.UOp2 UserOp2.re_loop (Term.Numeral i) (Term.Numeral j)) a.toEo) =
        SmtTerm.re_loop (SmtTerm.Numeral i) (SmtTerm.Numeral j) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
      simp [ha, __smtx_typeof_re_loop, native_ite, native_zleq, hi.1, hi.2]
    · cases h
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.tuple_select (Term.Numeral i)) a.toEo) = _
    rw [termTy_tuple_select, termTy_toEo, ha]; rfl
  · rename_i hi lo X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp2 UserOp2.extract (Term.Numeral hi) (Term.Numeral lo)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp2 UserOp2.extract (Term.Numeral hi) (Term.Numeral lo)) a.toEo) =
      SmtTerm.extract (.Numeral hi) (.Numeral lo) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_extract (.Numeral hi) (.Numeral lo)) ha
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.repeat (Term.Numeral i)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.repeat (Term.Numeral i)) a.toEo) =
      SmtTerm.repeat (.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_repeat (.Numeral i)) ha
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.zero_extend (Term.Numeral i)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.zero_extend (Term.Numeral i)) a.toEo) =
      SmtTerm.zero_extend (.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_zero_extend (.Numeral i)) ha
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.sign_extend (Term.Numeral i)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.sign_extend (Term.Numeral i)) a.toEo) =
      SmtTerm.sign_extend (.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_sign_extend (.Numeral i)) ha
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.rotate_left (Term.Numeral i)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.rotate_left (Term.Numeral i)) a.toEo) =
      SmtTerm.rotate_left (.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_rotate_left (.Numeral i)) ha
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.rotate_right (Term.Numeral i)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.rotate_right (Term.Numeral i)) a.toEo) =
      SmtTerm.rotate_right (.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_rotate_right (.Numeral i)) ha
  · rename_i i X heq
    obtain ⟨a, rfl, ha⟩ := map_one heq
    obtain rfl := Option.some.inj h
    show termTy (Term.Apply (Term.UOp1 UserOp1.int_to_bv (Term.Numeral i)) a.toEo) = _
    rw [← termTy_toEo] at ha
    unfold termTy at ha ⊢
    rw [show __eo_to_smt (Term.Apply (Term.UOp1 UserOp1.int_to_bv (Term.Numeral i)) a.toEo) =
      SmtTerm.int_to_bv (.Numeral i) (__eo_to_smt a.toEo) from rfl, __smtx_typeof.eq_def]
    exact congrArg (__smtx_typeof_int_to_bv (.Numeral i)) ha
  · cases h

theorem ofOption_ok {t : Node} {o : Option SmtType} (h : ∀ T, o = some T → t.smtType = T) :
    KeptOk t (.ofOption o) := by
  cases o with
  | none => trivial
  | some T => exact h T rfl

theorem forall_ok {t : Node} {vs F : Term} {T : SmtType} {Ts : List SmtType}
    (he : t.toEo = Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F) (hb : BinderOk vs (T :: Ts))
    (hF : termTy F = .Bool) : KeptOk t (.quant (T :: Ts)) := by
  refine ⟨⟨vs, F, he, hb, hF⟩, ?_⟩
  show termTy t.toEo = _
  rw [he]
  unfold termTy
  have hF' : __smtx_typeof (__eo_to_smt F) = .Bool := hF
  have hx : __smtx_typeof (__eo_to_smt_exists vs (SmtTerm.not (__eo_to_smt F))) = .Bool :=
    typeof_exists hb (by rw [typeof_not, hF']; decide)
  cases hb with
  | @cons s Ty vs' _ _ hT hwf hvs =>
    rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.forall)
        (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) Ty)) vs')) F) =
      SmtTerm.not (__eo_to_smt_exists (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) Ty)) vs')
        (SmtTerm.not (__eo_to_smt F))) from rfl, typeof_not, hx]
    decide

theorem exists_ok {t : Node} {vs F : Term} {T : SmtType} {Ts : List SmtType}
    (he : t.toEo = Term.Apply (Term.Apply (Term.UOp UserOp.exists) vs) F) (hb : BinderOk vs (T :: Ts))
    (hF : termTy F = .Bool) : KeptOk t (.ty .Bool) := by
  show termTy t.toEo = _
  rw [he]
  unfold termTy
  have hx : __smtx_typeof (__eo_to_smt_exists vs (__eo_to_smt F)) = .Bool := typeof_exists hb hF
  cases hb with
  | @cons s Ty vs' _ _ hT hwf hvs =>
    rw [show __eo_to_smt (Term.Apply (Term.Apply (Term.UOp UserOp.exists)
        (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) Ty)) vs')) F) =
      __eo_to_smt_exists (Term.Apply (Term.Apply Term.__eo_List_cons (Term.Var (Term.String s) Ty)) vs')
        (__eo_to_smt F) from rfl, hx]

theorem skolemKept_sound {id : SkolemId} {cs : Array Node} (hc : ∀ c ∈ cs.toList, KeptOk c c.kept) :
    KeptOk (.skolem id cs) (skolemKept id (cs.toList.map Node.kept)) := by
  have gen : KeptOk (.skolem id cs) (match KeptTy.tys (cs.toList.map Node.kept) with
      | some ts => skolemTy id ts | none => .none) := by
    cases hk : KeptTy.tys (cs.toList.map Node.kept) with
    | none => trivial
    | some ts =>
      have hts := keptTys_sound hc hk
      subst hts
      exact skolemTy_sound
  unfold skolemKept
  split
  · -- `@quantifiers_skolemize`
    rename_i Ts i heq
    obtain ⟨q, n, hl, hq, hn⟩ := kepts_two heq
    have kq := hc q (by simp [hl])
    have kn := hc n (by simp [hl])
    rw [hq] at kq; rw [hn] at kn
    obtain ⟨⟨vs, F, he, hb, hF⟩, -⟩ := kq
    split
    · rename_i hi
      split
      · rename_i T hT
        show termTy (Node.toEo _) = T
        rw [skolem_toEo, hl]
        simp only [List.map_cons, List.map_nil, SkolemId.toEo, he, kn.1]
        unfold termTy
        rw [show __eo_to_smt (Term.UOp2 UserOp2._at_quantifiers_skolemize
          (Term.Apply (Term.Apply (Term.UOp UserOp.forall) vs) F) (Term.Numeral i)) =
          native_ite (native_zleq 0 i)
            (__eo_to_smt_quantifiers_skolemize vs (SmtTerm.not (__eo_to_smt F)) (native_int_to_nat i)) SmtTerm.None from rfl]
        simp only [native_zleq, hi, decide_true, native_ite, ↓reduceIte]
        refine typeof_skolemize hb ?_ hT
        have hF' : __smtx_typeof (__eo_to_smt F) = .Bool := hF
        rw [typeof_not, hF']; decide
      · trivial
    · trivial
  · -- `@re_unfold_pos_component`
    rename_i k n i heq
    obtain ⟨a, r, m, hl, ha, hr, hm⟩ := kepts_three heq
    have ka := hc a (by simp [hl])
    have kr := hc r (by simp [hl])
    have km := hc m (by simp [hl])
    rw [hr] at kr; rw [hm] at km
    split
    · rename_i hcond
      have hta := ty_ok ka (by rw [ha]; exact hcond.1)
      show termTy (Node.toEo _) = _
      rw [skolem_toEo, hl]
      simp only [List.map_cons, List.map_nil, SkolemId.toEo, km.1]
      rw [termTy_comp, termTy_toEo, hta]
      simp only [__eo_to_smt_nat_is_valid, native_zleq, hcond.2.1, decide_true, native_ite, ↓reduceIte, __eo_to_smt_nat]
      exact compTy_string _ kr.1 hcond.2.2
    · trivial
  · exact gen

theorem appKept_sound {k : Kind} {cs : Array Node} (hc : ∀ c ∈ cs.toList, KeptOk c c.kept) :
    KeptOk (.app (.kind k) cs) (appKept k (cs.toList.map Node.kept)) := by
  unfold appKept
  split
  · split
    · rename_i Ts hT
      show BinderOk (Node.toEo _) Ts
      rw [toEo_app]
      exact bvars_sound hc hT
    · trivial
  · rename_i T Ts b heq
    obtain ⟨v, body, hl, hv, hb⟩ := kepts_two heq
    have kv := hc v (by simp [hl])
    have kb := hc body (by simp [hl])
    rw [hv] at kv
    split
    · rename_i hB
      have hF := ty_ok kb (by rw [hb]; exact hB)
      have he : (Node.app (.kind .FORALL) cs).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.forall) v.toEo) body.toEo := by
        rw [toEo_app, hl]; rfl
      exact forall_ok he kv hF
    · trivial
  · rename_i T Ts b p heq
    obtain ⟨v, body, pat, hl, hv, hb, -⟩ := kepts_three heq
    have kv := hc v (by simp [hl])
    have kb := hc body (by simp [hl])
    rw [hv] at kv
    split
    · rename_i hB
      have hF := ty_ok kb (by rw [hb]; exact hB)
      have he : (Node.app (.kind .FORALL) cs).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.forall) v.toEo) body.toEo := by
        rw [toEo_app, hl]; rfl
      exact forall_ok he kv hF
    · trivial
  · rename_i T Ts b heq
    obtain ⟨v, body, hl, hv, hb⟩ := kepts_two heq
    have kv := hc v (by simp [hl])
    have kb := hc body (by simp [hl])
    rw [hv] at kv
    split
    · rename_i hB
      have hF := ty_ok kb (by rw [hb]; exact hB)
      have he : (Node.app (.kind .EXISTS) cs).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.exists) v.toEo) body.toEo := by
        rw [toEo_app, hl]; rfl
      exact exists_ok he kv hF
    · trivial
  · rename_i T Ts b p heq
    obtain ⟨v, body, pat, hl, hv, hb, -⟩ := kepts_three heq
    have kv := hc v (by simp [hl])
    have kb := hc body (by simp [hl])
    rw [hv] at kv
    split
    · rename_i hB
      have hF := ty_ok kb (by rw [hb]; exact hB)
      have he : (Node.app (.kind .EXISTS) cs).toEo = Term.Apply (Term.Apply (Term.UOp UserOp.exists) v.toEo) body.toEo := by
        rw [toEo_app, hl]; rfl
      exact exists_ok he kv hF
    · trivial
  · rename_i k ks _ _ _ _ _
    split
    · rename_i ts hts'
      have hts := keptTys_sound hc hts'
      subst hts
      split
      · rename_i hcat
        simp only [Bool.and_eq_true, beq_iff_eq] at hcat
        obtain ⟨rfl, hkt⟩ := hcat
        have hty : (Node.app (.kind .REGEXP_CONCAT) cs).smtType = .RegLan := by
          show termTy (Node.toEo _) = _
          rw [toEo_app]; exact kindTy_sound hkt
        refine ⟨?_, hty⟩
        match hl : cs.toList, hkt with
        | a :: b :: rest, hkt =>
          simp only [List.map_cons, kindTy, Option.some.injEq] at hkt
          have := (catOk_chain (a :: b :: rest) (by simpa using hkt)).1
          unfold toSmt
          rw [toEo_app, hl]
          simp only [List.map_cons] at this ⊢
          show CatOk (__eo_to_smt (eoRightAssocNil UserOp.re_concat
            (Term.Apply (Term.UOp UserOp.str_to_re) (Term.String [])) (a.toEo :: b.toEo :: rest.map toEo))) _
          simpa only [List.length_cons, List.length_map] using this
      · refine ofOption_ok fun T h => ?_
        show termTy (Node.app (.kind _) cs).toEo = T
        rw [toEo_app]; exact kindTy_sound h
    · trivial

/-- **What a node keeps is right.** -/
theorem kept_sound : ∀ t : Node, KeptOk t t.kept
  | .const (.integer n) => by
    rw [Node.kept]
    exact ⟨by simp [Node.toEo, Const.toEo], smtType_int n⟩
  | .const (.boolean b) => by
    rw [Node.kept.eq_def]
    exact smtType_bool b
  | .const (.rational q) => by
    rw [Node.kept.eq_def]
    exact smtType_rat q
  | .const (.string w) => by
    rw [Node.kept.eq_def]
    exact smtType_string w
  | .const (.bitVector w v) => by
    rw [Node.kept.eq_def]
    show termTy (Node.const _).toEo = _
    rw [Node.toEo]; exact termTy_binary w v
  | .const (.emptySet T) => by
    rw [Node.kept.eq_def]
    show termTy (Node.const _).toEo = _
    rw [Node.toEo]; exact termTy_set_empty _
  | .const (.emptySeq T) => by
    rw [Node.kept.eq_def]
    show termTy (Node.const _).toEo = _
    rw [Node.toEo]; exact termTy_seq_empty _
  | .const (.dtCons T i) => by
    rw [Node.kept.eq_def]
    cases T
    case datatype s d =>
      show termTy (Node.const _).toEo = _
      rw [Node.toEo]; exact termTy_dtcons _ _ _
    all_goals trivial
  | .const (.dtSel T i j) => by
    rw [Node.kept.eq_def]
    cases T
    case datatype s d =>
      show termTy (Node.const _).toEo = _
      rw [Node.toEo]; exact termTy_dtsel _ _ _ _
    all_goals trivial
  | .var x T' => by
    rw [Node.kept]
    split
    · rename_i S hS
      exact ⟨⟨_, _, by rw [Node.toEo]⟩, smtType_var hS⟩
    · trivial
  | .boundVar x T' => by
    rw [Node.kept]
    split
    · rename_i S hS
      exact ⟨⟨_, _, by rw [Node.toEo], varTy_sound hS⟩, smtType_boundVar hS⟩
    · trivial
  | .skolem id cs => by
    rw [Node.kept, ← Array.foldr_toList]
    change KeptOk _ (skolemKept id (keptsOf cs.toList))
    rw [keptsOf_map]
    exact skolemKept_sound fun c hm => kept_sound c
  | .app op cs => by
    rw [Node.kept.eq_def]
    dsimp only
    rw [← Array.foldr_toList]
    change KeptOk _ (match op with
      | .kind k => appKept k (keptsOf cs.toList)
      | .indexed k is => match KeptTy.tys (keptsOf cs.toList) with
        | some ts => .ofOption (indexedTy k is.toList ts) | none => .none
      | .node k f =>
        if k == .APPLY_UF then f.kept.apply (keptsOf cs.toList)
        else
          let fk := f.kept
          match k, f, keptsOf cs.toList with
          | .APPLY_CONSTRUCTOR, .const (.dtCons (.datatype _ _) _), ks =>
            match KeptTy.tys ks, fk with
            | some ts, .ty C => .ty (ts.foldl __smtx_typeof_apply C)
            | _, _ => .none
          | .APPLY_SELECTOR, .const (.dtSel (.datatype s d) i j), [k₁] =>
            match k₁.ty? with
            | some X => .ty (selTy (native_string_lit s) d.toEo i j X)
            | none => .none
          | .APPLY_TESTER, .const (.dtCons (.datatype s d) i), [k₁] =>
            match k₁.ty? with
            | some X => .ty (testerTy (native_string_lit s) d.toEo i X)
            | none => .none
          | _, _, _ => .none)
    rw [keptsOf_map]
    cases op with
    | kind k => exact appKept_sound fun c hm => kept_sound c
    | indexed k is =>
      simp only
      split
      · rename_i ts hts'
        have hts := keptTys_sound (fun c hm => kept_sound c) hts'
        subst hts
        refine ofOption_ok fun T h => ?_
        show termTy (Node.app (.indexed k is) cs).toEo = T
        rw [toEo_app]; exact indexedTy_sound h
      · trivial
    | node k f =>
      simp only
      split
      · rename_i hk
        simp only [beq_iff_eq] at hk
        subst hk
        have hf := kept_sound f
        generalize f.kept = K at hf
        unfold KeptTy.apply
        split
        · rename_i A R k' heq
          obtain ⟨a, hl, ha⟩ := kepts_one heq
          split
          · rename_i hT
            show termTy (Node.app (.node .APPLY_UF f) cs).toEo = R
            rw [toEo_app, hl]
            have hm : a ∈ cs.toList := by simp [hl]
            exact hf a.toEo (by rw [termTy_toEo]; exact ty_ok (kept_sound a) (by rw [ha]; exact hT))
          · trivial
        · rename_i F k' ks heq
          obtain ⟨⟨i, Ty, he⟩, hF⟩ := hf
          split
          · rename_i ts hts'
            rw [← heq] at hts'
            have hts := keptTys_sound (fun c hm => kept_sound c) hts'
            subst hts
            show termTy (Node.app (.node .APPLY_UF f) cs).toEo = _
            have hne : 1 ≤ cs.toList.length := by
              have := congrArg List.length heq
              simp at this; simp; omega
            rw [toEo_app]
            simp only [Op.eoShape, nodeEoShape, he, isFnSkolemTerm, Bool.false_eq_true, ↓reduceIte, AppShape.toEo,
              Arity.accepts, List.length_map, hne, decide_true]
            rw [termTy_foldl_uhead _ (UHead.uconst i Ty), map_toEo_ty]
            have : termTy (Term.UConst i Ty) = F := by rw [← hF, ← termTy_toEo, he]
            rw [this]
          · trivial
        · trivial
      · -- the datatype operators
        have hc : ∀ c ∈ cs.toList, KeptOk c c.kept := fun c hm => kept_sound c
        split
        · rename_i s d i ks
          have hk : (Node.const (.dtCons (.datatype s d) i)).kept = .ty (dtConsTy (native_string_lit s) d.toEo i) := by
            rw [Node.kept.eq_def]; rfl
          rw [hk]
          split
          · rename_i ts C hts' hC
            cases hC
            have hts := keptTys_sound hc hts'
            subst hts
            show termTy (Node.app (.node .APPLY_CONSTRUCTOR (.const (.dtCons (.datatype s d) i))) cs).toEo = _
            rw [toEo_app]
            simp only [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, Nat.zero_le, decide_true, ↓reduceIte]
            rw [show (Node.const (.dtCons (.datatype s d) i)).toEo = Term.DtCons (native_string_lit s) d.toEo i by
              rw [Node.toEo]; rfl]
            rw [termTy_foldl_uhead _ (UHead.dtcons _ _ _), map_toEo_ty, termTy_dtcons]
          · trivial
        · rename_i s d i j k₁ heq _
          split
          · rename_i X hX
            obtain ⟨a, hl, ha⟩ := kepts_one heq
            have hX' : a.smtType = X := ty_ok (hc a (by rw [hl]; exact List.mem_singleton_self a)) (by rw [ha]; exact hX)
            show termTy (Node.app (.node .APPLY_SELECTOR (.const (.dtSel (.datatype s d) i j))) cs).toEo = _
            rw [toEo_app, hl]
            simp only [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, List.map, List.length_singleton,
              beq_self_eq_true, ↓reduceIte, List.foldl]
            rw [show (Node.const (.dtSel (.datatype s d) i j)).toEo = Term.DtSel (native_string_lit s) d.toEo i j by
              rw [Node.toEo]; rfl]
            rw [termTy_sel, termTy_toEo, hX']
          · trivial
        · rename_i s d i k₁ heq _
          split
          · rename_i X hX
            obtain ⟨a, hl, ha⟩ := kepts_one heq
            have hX' : a.smtType = X := ty_ok (hc a (by rw [hl]; exact List.mem_singleton_self a)) (by rw [ha]; exact hX)
            show termTy (Node.app (.node .APPLY_TESTER (.const (.dtCons (.datatype s d) i))) cs).toEo = _
            rw [toEo_app, hl]
            simp only [Op.eoShape, nodeEoShape, AppShape.toEo, Arity.accepts, List.map, List.length_singleton,
              beq_self_eq_true, ↓reduceIte, List.foldl]
            rw [show (Node.const (.dtCons (.datatype s d) i)).toEo = Term.DtCons (native_string_lit s) d.toEo i by
              rw [Node.toEo]; rfl]
            rw [termTy_tester, termTy_toEo, hX']
          · trivial
        · trivial
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp hm); simp_all; omega)
    | (have := Array.sizeOf_lt_of_mem hm; simp_all; omega)
    | omega
    | (simp_all; omega)

/-- **The kept type of a node is Logos's type of its translation.** -/
theorem fastTy_sound (t : Node) (T : SmtType) (h : t.fastTy = some T) : t.smtType = T :=
  ty_ok (kept_sound t) h

theorem smtTypeR_eq (t : Node) : t.smtTypeR = t.smtType := by
  match t with
  | .const (.boolean b) => rw [smtType_bool, smtTypeR]
  | .const (.integer n) => rw [smtType_int, smtTypeR]
  | .const (.rational q) => rw [smtType_rat, smtTypeR]
  | .const (.bitVector _ _) | .const (.string _) | .const (.emptySet _) | .const (.emptySeq _) | .const (.dtCons _ _)
  | .const (.dtSel _ _ _) => rw [smtTypeR] <;> first | exact termTyF_eq _ | (intros; simp_all)
  | .var x T =>
    cases T
    case boolean => rw [smtType_var_boolean, smtTypeR]
    case integer => rw [smtType_var_integer, smtTypeR]
    case real => rw [smtType_var_real, smtTypeR]
    all_goals (rw [smtTypeR] <;> first | exact termTyF_eq _ | (intros; simp_all))
  | .boundVar _ _ | .skolem _ _ | .app (.node _ _) _ => rw [smtTypeR] <;> first | exact termTyF_eq _ | (intros; simp_all)
  | .app (.indexed k is) cs =>
    have ih : cs.attach.toList.map (fun ⟨c, _⟩ => c.fastTy.getD c.smtTypeR) = cs.toList.map smtType := by
      have hc : ∀ c ∈ cs, c.fastTy.getD c.smtTypeR = c.smtType := fun c _ => by
        cases hf : c.fastTy with
        | none => exact smtTypeR_eq c
        | some T => exact (fastTy_sound c T hf).symm
      have key : ∀ (l : List Node) (H : ∀ x ∈ l, x ∈ cs),
          (l.attachWith (· ∈ cs) H).map (fun ⟨c, _⟩ => c.fastTy.getD c.smtTypeR) = l.map smtType := by
        intro l
        induction l with
        | nil => intro; rfl
        | cons a l ih =>
          intro H
          simp only [List.attachWith_cons, List.map_cons]
          rw [hc a (H a (by simp)), ih]
      rw [Array.toList_attach]
      exact key _ _
    rw [smtTypeR]
    rw [ih]
    split
    · rename_i T hT
      show _ = termTy (Node.app (.indexed k is) cs).toEo
      rw [toEo_app]
      exact (indexedTy_sound hT).symm
    · show _ = termTy (Node.app (.indexed k is) cs).toEo
      rw [nodeFallback_eq, termTyF_eq]
  | .app (.kind k) cs =>
    have ih : cs.attach.toList.map (fun ⟨c, _⟩ => c.fastTy.getD c.smtTypeR) = cs.toList.map smtType := by
      have hc : ∀ c ∈ cs, c.fastTy.getD c.smtTypeR = c.smtType := fun c _ => by
        cases hf : c.fastTy with
        | none => exact smtTypeR_eq c
        | some T => exact (fastTy_sound c T hf).symm
      have key : ∀ (l : List Node) (H : ∀ x ∈ l, x ∈ cs),
          (l.attachWith (· ∈ cs) H).map (fun ⟨c, _⟩ => c.fastTy.getD c.smtTypeR) = l.map smtType := by
        intro l
        induction l with
        | nil => intro; rfl
        | cons a l ih =>
          intro H
          simp only [List.attachWith_cons, List.map_cons]
          rw [hc a (H a (by simp)), ih]
      rw [Array.toList_attach]
      exact key _ _
    rw [smtTypeR]
    rw [ih]
    split
    · rename_i T hT
      show _ = termTy (Node.app (.kind k) cs).toEo
      rw [toEo_app]
      exact (kindTy_sound hT).symm
    · show _ = termTy (Node.app (.kind k) cs).toEo
      rw [toEo_app]
      show _ = termTy (k.eoShape.toEo (cs.toList.map toEo))
      split
      · rename_i hk
        rw [hk]
        show _ = termTy (eoList (cs.toList.map toEo))
        cases cs.toList.map toEo with
        | nil => unfold termTy; rw [show __eo_to_smt (eoList []) = SmtTerm.None from rfl, typeof_none]
        | cons x xs => exact (termTy_list_cons x (eoList xs)).symm
      · rename_i hk
        rw [hk]; exact termTy_stuck.symm
      · rw [nodeFallback_eq, termTyF_eq, toEo_app]; rfl

theorem smtTypeF_eq (t : Node) : t.smtTypeF = t.smtType := by
  unfold smtTypeF
  cases hf : t.fastTy with
  | none => exact smtTypeR_eq t
  | some T => exact (fastTy_sound t T hf).symm

/-- The type of an equation, from the types of its sides. -/
theorem typeof_eqFormula (a b : Node) :
    __smtx_typeof (__eo_to_smt (eqFormula a b)) = __smtx_typeof_eq a.smtType b.smtType :=
  termTy_eq a.toEo b.toEo

/-- `WellTyped`, decided by `smtTypeF` (`smtTypeF_eq`): no translation to Logos
for the kinds `kindTy` covers. -/
instance (priority := high) decWellTyped (t : Node) : Decidable t.WellTyped :=
  decidable_of_iff (t.smtTypeF ≠ SmtType.None) (by rw [smtTypeF_eq]; rfl)

/-- `getType`, by `smtTypeF`. -/
def getTypeF (t : Node) : Option TypeNode := TypeNode.ofSmt t.smtTypeF

theorem getTypeF_eq (t : Node) : t.getTypeF = t.getType := by
  rw [getTypeF, smtTypeF_eq]; rfl

/-! ## The translation, with the nils typed by `termTyF`

`Node.toEo` (the specification) types the first element of a list by
translating it (`typedNil`), which for a component skolem of an unfolding is
exponential (see `termTyF`). The copies below type it by `termTyF`, and are
proven equal to the originals: the compiler uses them in their place
(`@[csimp]`), in the code that imports this module. -/

def typedNilF (op : UserOp) (x : Term) : Term := typedNilOfType op (termTyF x)

def nilEvalF (op : UserOp) : Telos.Nil → Term → Term
  | .const t, _ => t
  | .typed, x => typedNilF op x

def shapeToEoF : AppShape → List Term → Term
  | .spine head arity, xs => if arity.accepts xs.length then xs.foldl Term.Apply head else Term.Stuck
  | .rightAssocNil op nil, xs =>
    if 2 ≤ xs.length then eoRightAssocNil op (nilEvalF op nil (xs.headD Term.Stuck)) xs
    else Term.Stuck
  | .typedList op, xs =>
    if 2 ≤ xs.length then
      eoApp1 op (eoRightAssocNil UserOp._at__at_TypedList_cons
        (typedNilF UserOp._at__at_TypedList_cons (xs.headD Term.Stuck)) xs)
    else Term.Stuck
  | .binderList, xs => eoList xs
  | .binder op, [vs, body] | .binder op, [vs, body, _] => eoApp2 op vs body
  | .binder _, _ => Term.Stuck
  | .none, _ => Term.Stuck

/-- The kept type of the first of the nodes, or its type computed from its
translation `x`. -/
def headTy (cs : Array Node) (xs : List Term) : SmtType :=
  match cs[0]? with
  | some c => match c.fastTy with
    | some T => T
    | none => termTyF (xs.headD Term.Stuck)
  | none => termTyF (xs.headD Term.Stuck)

theorem headTy_eq (cs : Array Node) (xs : List Term) (h : xs = cs.toList.map toEo) :
    headTy cs xs = termTy (xs.headD Term.Stuck) := by
  unfold headTy
  split
  · rename_i c hc
    split
    · rename_i T hT
      have : xs.headD Term.Stuck = c.toEo := by
        obtain ⟨l⟩ := cs
        subst h
        cases l with
        | nil => simp at hc
        | cons a l => simp at hc; subst hc; rfl
      rw [this, termTy_toEo]
      exact (fastTy_sound c T hT).symm
    · exact termTyF_eq _
  · exact termTyF_eq _

def toEoF : Node → Term
  | .const c => c.toEo
  | .var name T => Term.UConst (constId name) T.toEo
  | .boundVar name T => Term.Var (Term.String (native_string_lit name)) T.toEo
  | .skolem id cs => id.toEo (cs.attach.toList.map fun ⟨c, _⟩ => c.toEoF)
  | .app (.kind k) cs =>
      let xs := cs.attach.toList.map fun ⟨c, _⟩ => c.toEoF
      match k.eoShape with
      | .rightAssocNil op .typed =>
        if 2 ≤ xs.length then eoRightAssocNil op (typedNilOfType op (headTy cs xs)) xs else Term.Stuck
      | s => shapeToEoF s xs
  | .app (.indexed k is) cs =>
      shapeToEoF (indexedEoShape k is.toList) (cs.attach.toList.map fun ⟨c, _⟩ => c.toEoF)
  | .app (.node k f) cs =>
      shapeToEoF (nodeEoShape k f.toEoF) (cs.attach.toList.map fun ⟨c, _⟩ => c.toEoF)

@[csimp] theorem typedNil_csimp : @typedNil = @typedNilF := by
  funext op x; simp [typedNilF, typedNil, termTyF_eq, termTy]

@[csimp] theorem nilEval_csimp : @Telos.Nil.eval = @nilEvalF := by
  funext op n x; cases n <;> simp [nilEvalF, Telos.Nil.eval, typedNil_csimp]

@[csimp] theorem shapeToEo_csimp : @AppShape.toEo = @shapeToEoF := by
  funext s xs
  cases s <;> (try rfl) <;> (simp only [AppShape.toEo, shapeToEoF, nilEval_csimp, typedNil_csimp]) <;> rfl

theorem toEoF_eq : ∀ n : Node, n.toEoF = n.toEo
  | .const c => by rw [toEoF, toEo]
  | .var name T => by rw [toEoF, toEo]
  | .boundVar name T => by rw [toEoF, toEo]
  | .skolem id cs => by
    rw [toEoF, toEo]
    congr 1
    apply List.map_congr_left
    intro ⟨c, hc⟩ _
    exact toEoF_eq c
  | .app (.kind k) cs => by
    have hl : (cs.attach.toList.map fun ⟨c, _⟩ => c.toEoF) = cs.toList.map toEo := by
      have : (cs.attach.toList.map fun ⟨c, _⟩ => c.toEoF) = cs.attach.toList.map fun ⟨c, _⟩ => c.toEo := by
        apply List.map_congr_left
        intro ⟨c, hc⟩ _
        exact toEoF_eq c
      rw [this]; simp
    rw [toEoF, toEo_app]
    simp only [hl, Op.eoShape]
    split
    · rename_i op hs
      rw [hs, headTy_eq cs _ rfl]
      rfl
    · rw [← shapeToEo_csimp]
  | .app (.indexed k is) cs => by
    rw [toEoF, toEo, ← shapeToEo_csimp]
    congr 1
    apply List.map_congr_left
    intro ⟨c, hc⟩ _
    exact toEoF_eq c
  | .app (.node k f) cs => by
    rw [toEoF, toEo, ← shapeToEo_csimp, toEoF_eq f]
    congr 1
    apply List.map_congr_left
    intro ⟨c, hc⟩ _
    exact toEoF_eq c
termination_by n => sizeOf n
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Array.sizeOf_lt_of_mem hc; omega)
    | omega

private abbrev EoOf (n : Node) := { t : Term // t = n.toEo }
private abbrev EoListOf (ns : List Node) := { ts : List Term // ts = ns.map Node.toEo }
private abbrev EoM := StateM (Std.HashMap Key ((n : Node) × EoOf n))

private instance (n : Node) : Inhabited (EoOf n) := ⟨⟨n.toEo, rfl⟩⟩
private instance (ns : List Node) : Inhabited (EoListOf ns) := ⟨⟨ns.map Node.toEo, rfl⟩⟩

mutual

private partial def toEoM (n : Node) : EoM (EoOf n) := do
  if let some ⟨n', t⟩ := (← get).get? ⟨n⟩ then
    if h : n' = n then return h ▸ t
  let t ← match h : n with
    | .skolem id cs => do
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      pure ⟨id.toEo xs, by simp [h, hx, Node.toEo]⟩
    | .app (.node k f) cs => do
      let ⟨head, hf⟩ ← toEoM f
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      pure ⟨(nodeEoShape k head).toEo xs, by rw [h, Node.toEo_app, hx, hf]; rfl⟩
    | .app (.kind k) cs => do
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      let t := match k.eoShape with
        | .rightAssocNil op .typed =>
          if 2 ≤ xs.length then eoRightAssocNil op (typedNilOfType op (headTy cs xs)) xs else Term.Stuck
        | shape => shapeToEoF shape xs
      have hxs : (cs.attach.toList.map fun c => c.val.toEoF) = xs := by
        simp [hx, toEoF_eq]
      pure ⟨t, by rw [h, ← toEoF_eq, toEoF, hxs]⟩
    | .app op cs => do
      let ⟨xs, hx⟩ ← toEoListM cs.toList
      pure ⟨op.eoShape.toEo xs, by rw [h, Node.toEo_app, hx]⟩
    | _ => pure ⟨n.toEoF, toEoF_eq n⟩
  modify (·.insert ⟨n⟩ ⟨n, t⟩)
  return t

private partial def toEoListM : (ns : List Node) → EoM (EoListOf ns)
  | [] => pure ⟨[], rfl⟩
  | n :: ns => do
    let ⟨x, hx⟩ ← toEoM n
    let ⟨xs, hxs⟩ ← toEoListM ns
    return ⟨x :: xs, by simp [hx, hxs]⟩

end

/-- Translate a node while visiting each shared subterm only once. -/
def toEoShared (n : Node) : { t : Term // t = n.toEo } :=
  let hasSubterms := match n with
    | .app .. | .skolem .. => true
    | _ => false
  if hasSubterms then (toEoM n).run' {} else ⟨n.toEoF, toEoF_eq n⟩

/-- Translate an equation with one cache for both sides. -/
def eqFormulaShared (n m : Node) : { t : Term // t = eqFormula n m } :=
  (do
    let ⟨l, hl⟩ ← toEoM n
    let ⟨r, hr⟩ ← toEoM m
    pure ⟨eoApp2 UserOp.eq l r, by rw [hl, hr]; rfl⟩ : EoM _).run' {}

def toEoCached (n : Node) : Term := n.toEoShared.1

@[csimp] theorem toEo_csimp : @toEo = @toEoCached :=
  funext fun n => n.toEoShared.2.symm

/-- The other definitions of `ToEo.lean` that translate, by the fast copies
(their callers there are compiled before `toEo_csimp`). -/
def toSmtF (t : Node) : SmtTerm := __eo_to_smt t.toEoShared.1

@[csimp] theorem toSmt_csimp : @toSmt = @toSmtF := by
  funext t; simp [toSmt, toSmtF, t.toEoShared.2]

def smtTypeFF (t : Node) : SmtType := t.smtTypeF

@[csimp] theorem smtType_csimp : @smtType = @smtTypeFF := by
  funext t; simp [smtTypeFF, smtTypeF_eq]

def getTypeFF (t : Node) : Option TypeNode := TypeNode.ofSmt t.smtTypeF

@[csimp] theorem getType_csimp : @getType = @getTypeFF := by
  funext t; simp [getTypeFF, getType, smtTypeF_eq]

def eqFormulaF (t s : Node) : Term := (eqFormulaShared t s).1

@[csimp] theorem eqFormula_csimp : @eqFormula = @eqFormulaF := by
  funext t s; exact (eqFormulaShared t s).2.symm

end Node

end Telos
