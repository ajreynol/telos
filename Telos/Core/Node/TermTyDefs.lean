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

/-- Logos's typing rule of an operator alone, from the types of the arguments: for
each operator whose translation is made of SMT operators and of the translations
of its arguments, the composition of their typing rules. -/
def nullTy : UserOp → Option SmtType
  | .re_allchar => some (SmtType.RegLan)
  | .re_none => some (SmtType.RegLan)
  | .re_all => some (SmtType.RegLan)
  | .tuple_unit => some (let _v0 := (SmtType.Datatype (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)); (__smtx_typeof_guard_wf _v0 (__smtx_typeof_dt_cons_rec _v0 (__smtx_dt_resolve (__smtx_dd_lookup (native_string_lit "@Tuple") (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) (SmtDatatypeDecl.cons (native_string_lit "@Tuple") (SmtDatatype.sum SmtDatatypeCons.unit SmtDatatype.null) SmtDatatypeDecl.nil)) native_nat_zero)))
  | _ => none

/-- Logos's typing rule of an operator applied to one argument, from the types of the arguments: for
each operator whose translation is made of SMT operators and of the translations
of its arguments, the composition of their typing rules. -/
def unTy : UserOp → Option (SmtType → SmtType)
  | .not => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Bool) SmtType.Bool SmtType.None)
  | ._at_purify => some fun T1 => ((T1))
  | .to_real => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) SmtType.Real SmtType.None)
  | .to_int => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Real) SmtType.Int SmtType.None)
  | .is_int => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Real) SmtType.Bool SmtType.None)
  | .abs => some fun T1 => (__smtx_typeof_arith_overload_op_1 ((T1)))
  | .__eoo_neg_2 => some fun T1 => (__smtx_typeof_arith_overload_op_1 ((T1)))
  | .int_pow2 => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) SmtType.Int SmtType.None)
  | .int_log2 => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) SmtType.Int SmtType.None)
  | .int_ispow2 => some fun T1 => (native_ite (native_Teq (((__smtx_typeof_arith_overload_op_2_ret ((T1)) ((SmtType.Int)) SmtType.Bool))) SmtType.Bool) (native_ite (native_Teq (((__smtx_typeof_eq ((T1)) (((native_ite (native_Teq (((native_ite (native_Teq ((T1)) SmtType.Int) SmtType.Int SmtType.None))) SmtType.Int) SmtType.Int SmtType.None)))))) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None)
  | ._at_int_div_by_zero => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None)
  | ._at_mod_by_zero => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None)
  | .bvnot => some fun T1 => (__smtx_typeof_bv_op_1 ((T1)))
  | .bvneg => some fun T1 => (__smtx_typeof_bv_op_1 ((T1)))
  | .bvnego => some fun T1 => (__smtx_typeof_bv_op_1_ret ((T1)) SmtType.Bool)
  | .str_len => some fun T1 => (__smtx_typeof_seq_op_1_ret ((T1)) SmtType.Int)
  | .str_rev => some fun T1 => (__smtx_typeof_seq_op_1 ((T1)))
  | .str_to_lower => some fun T1 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) _v0 SmtType.None)
  | .str_to_upper => some fun T1 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) _v0 SmtType.None)
  | .str_to_code => some fun T1 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None)
  | .str_from_code => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None)
  | .str_is_digit => some fun T1 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) SmtType.Bool SmtType.None)
  | .str_to_int => some fun T1 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None)
  | .str_from_int => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None)
  | .str_to_re => some fun T1 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) SmtType.RegLan SmtType.None)
  | .re_mult => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.RegLan) SmtType.RegLan SmtType.None)
  | .re_plus => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.RegLan) SmtType.RegLan SmtType.None)
  | .re_opt => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.RegLan) SmtType.RegLan SmtType.None)
  | .re_comp => some fun T1 => (native_ite (native_Teq ((T1)) SmtType.RegLan) SmtType.RegLan SmtType.None)
  | .seq_unit => some fun T1 => let _v0 := (SmtType.Seq ((T1))); (__smtx_typeof_guard_wf _v0 _v0)
  | ._at_strings_stoi_non_digit => some fun T1 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq (((native_ite (native_Teq ((SmtType.RegLan)) SmtType.RegLan) (native_ite (native_Teq (((native_ite (native_Teq ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((native_ite (native_string_valid (native_string_lit "0")) (SmtType.Seq SmtType.Char) SmtType.None))) _v0) (native_ite (native_Teq (((native_ite (native_string_valid (native_string_lit "9")) (SmtType.Seq SmtType.Char) SmtType.None))) _v0) SmtType.RegLan SmtType.None) SmtType.None))) SmtType.RegLan) SmtType.RegLan SmtType.None))) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None))) SmtType.RegLan) (native_ite (native_Teq ((SmtType.Int)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None)
  | .set_singleton => some fun T1 => let _v0 := (SmtType.Set ((T1))); (__smtx_typeof_guard_wf _v0 _v0)
  | ._at_div_by_zero => some fun T1 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((SmtType.Real)) SmtType.Real)
  | .ubv_to_int => some fun T1 => (__smtx_typeof_bv_op_1_ret ((T1)) SmtType.Int)
  | .sbv_to_int => some fun T1 => (__smtx_typeof_bv_op_1_ret ((T1)) SmtType.Int)
  | _ => none

/-- Logos's typing rule of an operator applied to two arguments, from the types of the arguments: for
each operator whose translation is made of SMT operators and of the translations
of its arguments, the composition of their typing rules. -/
def binTy : UserOp → Option (SmtType → SmtType → SmtType)
  | .or => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Bool) (native_ite (native_Teq ((T2)) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None)
  | .and => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Bool) (native_ite (native_Teq ((T2)) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None)
  | .imp => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Bool) (native_ite (native_Teq ((T2)) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None)
  | .xor => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Bool) (native_ite (native_Teq ((T2)) SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None)
  | .eq => some fun T1 T2 => (__smtx_typeof_eq ((T1)) ((T2)))
  | .plus => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2 ((T1)) ((T2)))
  | .neg => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2 ((T1)) ((T2)))
  | .mult => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2 ((T1)) ((T2)))
  | .lt => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .leq => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .gt => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .geq => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .div => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((T2)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None)
  | .mod => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((T2)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None)
  | .divisible => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((T2)) SmtType.Int) SmtType.Bool SmtType.None) SmtType.None)
  | .div_total => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((T2)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None)
  | .mod_total => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.Int) (native_ite (native_Teq ((T2)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None)
  | .select => some fun T1 T2 => (__smtx_typeof_select ((T1)) ((T2)))
  | .concat => some fun T1 T2 => (__smtx_typeof_concat ((T1)) ((T2)))
  | .bvand => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvor => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvnand => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvnor => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvxor => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvxnor => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvcomp => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) (SmtType.BitVec (native_nat_succ native_nat_zero)))
  | .bvadd => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvmul => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvudiv => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvurem => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvsub => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvsdiv => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvsrem => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvsmod => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvult => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvule => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvugt => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvuge => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvslt => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvsle => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvsgt => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvsge => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvshl => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvlshr => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvashr => some fun T1 T2 => (__smtx_typeof_bv_op_2 ((T1)) ((T2)))
  | .bvuaddo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvsaddo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvumulo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvsmulo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvusubo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvssubo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvsdivo => some fun T1 T2 => (__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .bvultbv => some fun T1 T2 => (__smtx_typeof_ite (((__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))))
  | .bvsltbv => some fun T1 T2 => (__smtx_typeof_ite (((__smtx_typeof_bv_op_2_ret ((T1)) ((T2)) SmtType.Bool))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))))
  | ._at_from_bools => some fun T1 T2 => (__smtx_typeof_concat ((T2)) (((__smtx_typeof_ite ((T1)) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None))) (((native_ite (native_and (native_zleq 0 1) (native_zeq 0 (native_mod_total 0 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))))))
  | .str_concat => some fun T1 T2 => (__smtx_typeof_seq_op_2 ((T1)) ((T2)))
  | .str_contains => some fun T1 T2 => (__smtx_typeof_seq_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .str_at => some fun T1 T2 => (__smtx_typeof_str_at ((T1)) ((T2)))
  | .str_prefixof => some fun T1 T2 => (__smtx_typeof_seq_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .str_suffixof => some fun T1 T2 => (__smtx_typeof_seq_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .str_lt => some fun T1 T2 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) _v0) SmtType.Bool SmtType.None) SmtType.None)
  | .str_leq => some fun T1 T2 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) _v0) SmtType.Bool SmtType.None) SmtType.None)
  | .re_range => some fun T1 T2 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) _v0) SmtType.RegLan SmtType.None) SmtType.None)
  | .re_concat => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.RegLan) (native_ite (native_Teq ((T2)) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None)
  | .re_inter => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.RegLan) (native_ite (native_Teq ((T2)) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None)
  | .re_union => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.RegLan) (native_ite (native_Teq ((T2)) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None)
  | .re_diff => some fun T1 T2 => (native_ite (native_Teq ((T1)) SmtType.RegLan) (native_ite (native_Teq ((T2)) SmtType.RegLan) SmtType.RegLan SmtType.None) SmtType.None)
  | .str_in_re => some fun T1 T2 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((T2)) SmtType.RegLan) SmtType.Bool SmtType.None) SmtType.None)
  | .seq_nth => some fun T1 T2 => (__smtx_typeof_seq_nth ((T1)) ((T2)))
  | ._at_strings_deq_diff => some fun T1 T2 => (__smtx_typeof_seq_diff ((T1)) ((T2)))
  | ._at_strings_stoi_result => some fun T1 T2 => (__smtx_typeof_ite (((__smtx_typeof_eq ((T2)) ((SmtType.Int))))) ((SmtType.Int)) (((native_ite (native_Teq (((__smtx_typeof_str_substr ((T1)) ((SmtType.Int)) ((T2))))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None))))
  | ._at_strings_itos_result => some fun T1 T2 => (__smtx_typeof_ite (((__smtx_typeof_eq ((T2)) ((SmtType.Int))))) ((SmtType.Int)) (((native_ite (native_Teq (((__smtx_typeof_str_substr (((native_ite (native_Teq ((T1)) SmtType.Int) (SmtType.Seq SmtType.Char) SmtType.None))) ((SmtType.Int)) ((T2))))) (SmtType.Seq SmtType.Char)) SmtType.Int SmtType.None))))
  | ._at_strings_num_occur => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2 (((__smtx_typeof_seq_op_1_ret (((__smtx_typeof_seq_op_3 ((T1)) ((T2)) (((__smtx_typeof_str_substr ((T1)) ((SmtType.Int)) ((SmtType.Int)))))))) SmtType.Int))) (((__smtx_typeof_seq_op_1_ret (((__smtx_typeof_seq_op_3 ((T1)) ((T2)) (((__smtx_typeof_str_substr ((T1)) ((SmtType.Int)) ((SmtType.Int)))))))) SmtType.Int))))
  | ._at_strings_num_occur_re => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2 (((__smtx_typeof_seq_op_1_ret ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq (((__smtx_typeof_str_substr ((T1)) ((SmtType.Int)) ((SmtType.Int))))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None))) SmtType.Int))) (((__smtx_typeof_seq_op_1_ret ((let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq (((__smtx_typeof_str_substr ((T1)) ((SmtType.Int)) ((SmtType.Int))))) _v0) _v0 SmtType.None) SmtType.None) SmtType.None))) SmtType.Int))))
  | .set_union => some fun T1 T2 => (__smtx_typeof_sets_op_2 ((T1)) ((T2)))
  | .set_inter => some fun T1 T2 => (__smtx_typeof_sets_op_2 ((T1)) ((T2)))
  | .set_minus => some fun T1 T2 => (__smtx_typeof_sets_op_2 ((T1)) ((T2)))
  | .set_member => some fun T1 T2 => (__smtx_typeof_set_member ((T1)) ((T2)))
  | .set_subset => some fun T1 T2 => (__smtx_typeof_sets_op_2_ret ((T1)) ((T2)) SmtType.Bool)
  | .set_insert => some fun T1 T2 => (__smtx_typeof_sets_op_2 ((let _v0 := (SmtType.Set ((T1))); (__smtx_typeof_guard_wf _v0 _v0))) ((T2)))
  | .qdiv => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((T2)) SmtType.Real)
  | .qdiv_total => some fun T1 T2 => (__smtx_typeof_arith_overload_op_2_ret ((T1)) ((T2)) SmtType.Real)
  | _ => none

/-- Logos's typing rule of an operator applied to three arguments, from the types of the arguments: for
each operator whose translation is made of SMT operators and of the translations
of its arguments, the composition of their typing rules. -/
def terTy : UserOp → Option (SmtType → SmtType → SmtType → SmtType)
  | .ite => some fun T1 T2 T3 => (__smtx_typeof_ite ((T1)) ((T2)) ((T3)))
  | .store => some fun T1 T2 T3 => (__smtx_typeof_store ((T1)) ((T2)) ((T3)))
  | .bvite => some fun T1 T2 T3 => (__smtx_typeof_ite (((__smtx_typeof_eq ((T1)) (((native_ite (native_and (native_zleq 0 1) (native_zeq 1 (native_mod_total 1 (native_int_pow2 1)))) (SmtType.BitVec (native_int_to_nat 1)) SmtType.None)))))) ((T2)) ((T3)))
  | .str_substr => some fun T1 T2 T3 => (__smtx_typeof_str_substr ((T1)) ((T2)) ((T3)))
  | .str_replace => some fun T1 T2 T3 => (__smtx_typeof_seq_op_3 ((T1)) ((T2)) ((T3)))
  | .str_indexof => some fun T1 T2 T3 => (__smtx_typeof_str_indexof ((T1)) ((T2)) ((T3)))
  | .str_update => some fun T1 T2 T3 => (__smtx_typeof_str_update ((T1)) ((T2)) ((T3)))
  | .str_replace_all => some fun T1 T2 T3 => (__smtx_typeof_seq_op_3 ((T1)) ((T2)) ((T3)))
  | .str_replace_re => some fun T1 T2 T3 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq ((T3)) _v0) _v0 SmtType.None) SmtType.None) SmtType.None)
  | .str_replace_re_all => some fun T1 T2 T3 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq ((T1)) _v0) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq ((T3)) _v0) _v0 SmtType.None) SmtType.None) SmtType.None)
  | .str_indexof_re => some fun T1 T2 T3 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq ((T3)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None)
  | ._at_strings_occur_index => some fun T1 T2 T3 => (__smtx_typeof_str_indexof ((T1)) ((T2)) ((T3)))
  | ._at_strings_occur_index_re => some fun T1 T2 T3 => (native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq ((T3)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None)
  | _ => none

/-- Logos's typing rule of an operator applied to four arguments, from the types of the arguments: for
each operator whose translation is made of SMT operators and of the translations
of its arguments, the composition of their typing rules. -/
def quaTy : UserOp → Option (SmtType → SmtType → SmtType → SmtType → SmtType)
  | ._at_strings_replace_all_result => some fun T1 T2 T3 T4 => (__smtx_typeof_seq_op_3 (((__smtx_typeof_str_substr ((T1)) (((__smtx_typeof_str_indexof ((T1)) ((T2)) ((T4))))) (((__smtx_typeof_seq_op_1_ret ((T1)) SmtType.Int)))))) ((T2)) ((T3)))
  | ._at_strings_replace_re_all_result => some fun T1 T2 T3 T4 => let _v0 := (SmtType.Seq SmtType.Char); (native_ite (native_Teq (((__smtx_typeof_str_substr ((T1)) (((native_ite (native_Teq ((T1)) (SmtType.Seq SmtType.Char)) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq ((T4)) SmtType.Int) SmtType.Int SmtType.None) SmtType.None) SmtType.None))) (((__smtx_typeof_seq_op_1_ret ((T1)) SmtType.Int)))))) _v0) (native_ite (native_Teq ((T2)) SmtType.RegLan) (native_ite (native_Teq ((T3)) _v0) _v0 SmtType.None) SmtType.None) SmtType.None)
  | _ => none

/-! ### Datatypes and binders -/

/-- The type of a datatype constructor's translation (`(Term.DtCons s dd i)`):
none for a reserved name, else Logos's rule for the constructor of `s` in the
translated declaration. -/
def dtConsTy (s : native_String) (dd : DatatypeDecl) (i : native_Nat) : SmtType :=
  native_ite (__eo_to_smt_reserved_datatype_name s) SmtType.None
    (let D := __eo_to_smt_datatype_decl dd
     let T := SmtType.Datatype s D
     __smtx_typeof_guard_wf T (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s D) D) i))

/-- The type of a selector's application to an argument of type `X`. -/
def selTy (s : native_String) (dd : DatatypeDecl) (i j : native_Nat) (X : SmtType) : SmtType :=
  native_ite (__eo_to_smt_reserved_datatype_name s) (__smtx_typeof_apply SmtType.None X)
    (let D := __eo_to_smt_datatype_decl dd
     let R := __smtx_ret_typeof_sel s D i j
     __smtx_typeof_guard_wf R (__smtx_typeof_apply (SmtType.FunType (SmtType.Datatype s D) R) X))

/-- The type of a tester's application to an argument of type `X`. -/
def testerTy (s : native_String) (dd : DatatypeDecl) (i : native_Nat) (X : SmtType) : SmtType :=
  native_ite (__eo_to_smt_reserved_datatype_name s) (__smtx_typeof_apply SmtType.None X)
    (let D := __eo_to_smt_datatype_decl dd
     let T := SmtType.Datatype s D
     __smtx_typeof_guard (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s D) D) i)
       (__smtx_typeof_apply (SmtType.FunType T SmtType.Bool) X))

/-- The type of `__eo_to_smt_exists vs F`, from the type `T` of `F`: Boolean if
`T` is and each variable has a well-formed type. -/
def existsTy : Term → SmtType → SmtType
  | .__eo_List_nil, T => T
  | .Apply (.Apply .__eo_List_cons (.Var (.String _) Ty)) vs, T =>
    native_ite (native_Teq (existsTy vs T) SmtType.Bool)
      (__smtx_typeof_guard_wf (__eo_to_smt_type Ty) SmtType.Bool) SmtType.None
  | _, _ => SmtType.None

/-- The type of the empty sequence of the type `S` (`__eo_to_smt_seq_empty`). -/
def seqEmptyTy : SmtType → SmtType
  | .Seq E => __smtx_typeof_guard_wf (.Seq E) (.Seq E)
  | _ => .None

/-- The type of the empty set of the type `S` (`__eo_to_smt_set_empty`). -/
def setEmptyTy : SmtType → SmtType
  | .Set E => __smtx_typeof_guard_wf (.Set E) (.Set E)
  | _ => .None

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
