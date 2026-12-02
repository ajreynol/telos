import Cpc.SmtTranslate
import Cpc.SmtTyping
import Telos.Core.Node.KindTy
import Telos.Core.Profile

/-!
# The type of a CPC term's translation, computed fast

The definitions of `termTy`, Logos's type of a CPC term's translation, and of
`termTyF`, which computes it without translating the component skolems of the
unfoldings of memberships (`@re_unfold_pos_component`), whose translations are
exponential as trees. They come before the translation of nodes (`Node.toEo`),
which types the first element of a list to find its nil (`typedNil`). The
proof that `termTyF` is `termTy` is `termTyF_eq`
(`Telos/Core/Node/SmtTypeFast.lean`).
-/

open Eo
open Smtm
open SmtEval

namespace Telos.Node

/-- The SMT type of a Logos term's translation. -/
def termTy (t : Term) : SmtType := __smtx_typeof (__eo_to_smt t)

/-- The type of `str.indexof_re_split` of arguments of these types. -/
def splitTy (s r₁ r₂ : SmtType) : SmtType :=
  native_ite (native_Teq s (.Seq .Char))
    (native_ite (native_Teq r₁ .RegLan) (native_ite (native_Teq r₂ .RegLan) .Int .None) .None) .None

/-- The type of the translation of the `n`-th component of a string of type
`T` in the concatenation `R` (`__eo_to_smt_re_unfold_pos_component`). -/
def compTy (T : SmtType) : SmtTerm → Nat → SmtType
  | .re_concat r₁ r₂, 0 => __smtx_typeof_str_substr T .Int (splitTy T (__smtx_typeof r₁) (__smtx_typeof r₂))
  | .re_concat r₁ r₂, n + 1 =>
    let v := splitTy T (__smtx_typeof r₁) (__smtx_typeof r₂)
    compTy (__smtx_typeof_str_substr T v (__smtx_typeof_arith_overload_op_2 (__smtx_typeof_seq_op_1_ret T .Int) v))
      r₂ n
  | _, _ => .None

/-- The term is a declared constant or a datatype constructor, applied to
arguments: its application is typed as that of a function. -/
def isUHead : Term → Bool
  | .UConst _ _ => true
  | .DtCons _ _ _ => true
  | .Apply f _ => isUHead f
  | _ => false

/-- The head of a term, to name the terms that `termTyF` types by Logos's
typing (`types: Logos fallback` in a profile). -/
def headName : Term → String
  | .Apply f _ => headName f
  | .UOp op => s!"{repr op}"
  | .UOp1 op _ => s!"{repr op}"
  | .UOp2 op _ _ => s!"{repr op}"
  | .UOp3 op _ _ _ => s!"{repr op}"
  | .UConst .. => "constant"
  | .Var .. => "variable"
  | .DtCons .. => "constructor"
  | .DtSel .. => "selector"
  | .Numeral _ => "numeral"
  | .Rational _ => "rational"
  | .String _ => "string"
  | .Boolean _ => "Boolean"
  | .Binary .. => "binary"
  | .__eo_List => "list type"
  | .__eo_List_nil => "list nil"
  | .__eo_List_cons => "list cons"
  | .Bool => "type Bool"
  | .Type => "type Type"
  | .Stuck => "stuck"
  | .FunType => "function type"
  | .DatatypeType .. => "datatype type"
  | .DatatypeTypeRef .. => "datatype type reference"
  | .DtcAppType .. => "datatype application type"
  | .USort .. => "uninterpreted sort"

/-- Logos's typing of a term's translation, for the terms `termTyF` has no rule
for: a probe names them in a profile (`types: Logos fallback`), as the terms
to give rules. -/
def termTyFallback (t : Term) : SmtType :=
  Profile.time "types: Logos fallback" (fun _ => s!"term {headName t}") fun _ => termTy t

/-! ### Datatypes and binders -/

/-- The type of `__eo_to_smt_exists vs F`, from the type `T` of `F`: Boolean if
`T` is and each variable has a well-formed type. -/
def existsTy : Term → SmtType → SmtType
  | .__eo_List_nil, T => T
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) Ty)) vs, T =>
    native_ite (native_Teq (existsTy vs T) SmtType.Bool)
      (__smtx_typeof_guard_wf (__eo_to_smt_type Ty) SmtType.Bool) SmtType.None
  | _, _ => SmtType.None

/-- The type of `(@array_deq_diff a b)` for `a`, `b` of types `A`, `B`: their
index type, if both are arrays (`map_diff` of two maps). -/
def arrDeqTy : SmtType → SmtType → SmtType
  | A@(.Map _ _), B@(.Map _ _) => __smtx_typeof_map_diff A B
  | _, _ => .None

/-- The type of `(@sets_deq_diff a b)`: their element type, if both are sets. -/
def setDeqTy : SmtType → SmtType → SmtType
  | A@(.Set _), B@(.Set _) => __smtx_typeof_map_diff A B
  | _, _ => .None

/-- The type of the empty set of the elements of a set of type `A`. -/
def emptyOfTy (A : SmtType) : SmtType :=
  let E := __eo_to_smt_set_elem_type A
  __smtx_typeof_guard_wf (.Set E) (.Set E)

/-- `(set.choose a)`, for `a` of type `A`: `map_diff` of `a` and the empty set. -/
def setChooseTy (A : SmtType) : SmtType := __smtx_typeof_map_diff A (emptyOfTy A)

/-- `(set.is_empty a)`: the equality of `a` and the empty set. -/
def setIsEmptyTy (A : SmtType) : SmtType := __smtx_typeof_eq A (emptyOfTy A)

/-- `(set.is_singleton a)`: the equality of `a` and the singleton of its choice. -/
def setIsSingletonTy (A : SmtType) : SmtType :=
  __smtx_typeof_eq A (let S := SmtType.Set (setChooseTy A); __smtx_typeof_guard_wf S S)

/-- The type of `(choice s T (exists vs G))` for `G` of type `GT`. -/
def choiceTy (T : SmtType) (vs : Term) (GT : SmtType) : SmtType :=
  native_ite (native_Teq (existsTy vs GT) SmtType.Bool) (__smtx_typeof_guard_wf T T) SmtType.None

/-- The type of `__eo_to_smt_quantifiers_skolemize vs G n` for `G` of type
`GT`: the `n`-th variable's skolem, a `choice` under the `bind`s of the
skolems before it. -/
def skTy : Term → SmtType → Nat → SmtType
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) T)) vs, GT, 0 => choiceTy (__eo_to_smt_type T) vs GT
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) T)) vs, GT, n + 1 =>
    let T' := __eo_to_smt_type T
    skTy vs (native_ite (native_Teq (choiceTy T' vs GT) T') (__smtx_typeof_guard_wf T' GT) SmtType.None) n
  | _, _, _ => SmtType.None

/-- The type of a selector application `((DtSel s dd i j) t)` for `t` of type `X`
(Logos's rule of `SmtTerm.Apply (SmtTerm.DtSel …)`). -/
def selAppTy (s : native_String) (dd : SmtDatatypeDecl) (i j : native_Nat) (X : SmtType) : SmtType :=
  let R := __smtx_ret_typeof_sel s dd i j
  __smtx_typeof_guard_wf R (__smtx_typeof_apply (SmtType.FunType (SmtType.Datatype s dd) R) X)

/-- The type of `((_ tuple.select i) t)`, for `t` of type `X` and the index `I`
(`__eo_to_smt_tuple_select`). -/
def tupleSelTy : SmtType → SmtTerm → SmtType
  | X@(.Datatype s (.cons s2 d .nil)), .Numeral n =>
    native_ite (native_and (native_and (native_streq s (native_string_lit "@Tuple"))
        (native_streq s2 (native_string_lit "@Tuple"))) (native_zleq 0 n))
      (selAppTy (native_string_lit "@Tuple") (__eo_to_smt_tuple_decl d) native_nat_zero (native_int_to_nat n) X)
      .None
  | _, _ => .None

/-- **The type of a term's translation** (`termTyF_eq`), by telos's typing
rules: the type of each operator's application from the types of its arguments
(`nullTy`, `unTy`, `binTy`, `terTy`, `quaTy`), and of the component skolems of the
unfoldings of memberships without translating them. A term with no rule is
typed by Logos's typing of its translation (`termTyFallback`). -/
def termTyF (t : Term) : SmtType :=
  match t with
  -- (a constant's name, whose translation is long, does not matter)
  | .UConst _ T => termTy (.UConst 0 T)
  | .UOp3 UserOp3._at_re_unfold_pos_component x₁ x₂ x₃ =>
    native_ite (__eo_to_smt_nat_is_valid x₃) (compTy (termTyF x₁) (__eo_to_smt x₂) (__eo_to_smt_nat x₃)) .None
  | .Numeral _ => .Int
  | .Rational _ => .Real
  | .Boolean _ => .Bool
  | .String s => native_ite (native_string_valid s) (.Seq .Char) .None
  | .Var (.String _) T => __smtx_typeof_guard_wf (__eo_to_smt_type T) (__eo_to_smt_type T)
  | .DtCons s dd i => dtConsTy s dd i
  | .DtSel _ _ _ _ => .None
  | .Apply (.DtSel s dd i j) x => selTy s dd i j (termTyF x)
  | .Apply (.UOp1 UserOp1.is (.DtCons s dd i)) x => testerTy s dd i (termTyF x)
  | .Apply (.Apply (.UOp UserOp.forall) .__eo_List_nil) _ => .None
  | .Apply (.Apply (.UOp UserOp.forall) vs) F => boolTy1 (existsTy vs (boolTy1 (termTyF F)))
  | .Apply (.Apply (.UOp UserOp.exists) .__eo_List_nil) _ => .None
  | .Apply (.Apply (.UOp UserOp.exists) vs) F => existsTy vs (termTyF F)
  | .UOp1 UserOp1.seq_empty T => seqEmptyTy (__eo_to_smt_type T)
  | .UOp1 UserOp1.set_empty T => setEmptyTy (__eo_to_smt_type T)
  -- (a list, such as the variables of a binder, has no SMT type)
  | .Apply (.Apply .__eo_List_cons _) _ => .None
  | .Apply (.Apply (.UOp UserOp._at_array_deq_diff) a) b => arrDeqTy (termTyF a) (termTyF b)
  | .Apply (.Apply (.UOp UserOp._at_sets_deq_diff) a) b => setDeqTy (termTyF a) (termTyF b)
  | .Apply (.UOp UserOp.set_choose) a => setChooseTy (termTyF a)
  | .Apply (.UOp UserOp.set_is_empty) a => setIsEmptyTy (termTyF a)
  | .Apply (.UOp UserOp.set_is_singleton) a => setIsSingletonTy (termTyF a)
  | .UOp2 UserOp2._at_quantifiers_skolemize (.Apply (.Apply (.UOp UserOp.forall) vs) F) i =>
    native_ite (__eo_to_smt_nat_is_valid i) (skTy vs (boolTy1 (termTyF F)) (__eo_to_smt_nat i)) .None
  | .Binary w n =>
    native_ite (native_and (native_zleq 0 w) (native_zeq n (native_mod_total n (native_int_pow2 w))))
      (.BitVec (native_int_to_nat w)) .None
  | .Stuck => .None
  | .Apply (.UOp UserOp._at_bvsize) a =>
    native_ite (native_zleq 0 (__eo_to_smt_bv_size (termTyF a))) .Int .None
  | .Apply (.UOp1 UserOp1.tuple_select i) a => tupleSelTy (termTyF a) (__eo_to_smt i)
  | .Apply (.UOp1 op i) a =>
    match idx1Ty op with
    | some r => r (__eo_to_smt i) (termTyF a)
    | none => termTyFallback (.Apply (.UOp1 op i) a)
  | .Apply (.UOp2 op i j) a =>
    match idx2Ty op with
    | some r => r (__eo_to_smt i) (__eo_to_smt j) (termTyF a)
    | none => termTyFallback (.Apply (.UOp2 op i j) a)
  | .UOp op =>
    match nullTy op with
    | some T => T
    | none => termTyFallback (.UOp op)
  | .Apply (.UOp op) a =>
    match unTy op with
    | some r => r (termTyF a)
    | none => termTyFallback (.Apply (.UOp op) a)
  | .Apply (.Apply (.UOp op) a) b =>
    match binTy op with
    | some r => r (termTyF a) (termTyF b)
    | none => termTyFallback (.Apply (.Apply (.UOp op) a) b)
  | .Apply (.Apply (.Apply (.UOp op) a) b) c =>
    match terTy op with
    | some r => r (termTyF a) (termTyF b) (termTyF c)
    | none => termTyFallback (.Apply (.Apply (.Apply (.UOp op) a) b) c)
  | .Apply (.Apply (.Apply (.Apply (.UOp op) a) b) c) d =>
    match quaTy op with
    | some r => r (termTyF a) (termTyF b) (termTyF c) (termTyF d)
    | none => termTyFallback (.Apply (.Apply (.Apply (.Apply (.UOp op) a) b) c) d)
  | .Apply f x => if isUHead f then __smtx_typeof_apply (termTyF f) (termTyF x) else termTyFallback (.Apply f x)
  | t => termTyFallback t


end Telos.Node
