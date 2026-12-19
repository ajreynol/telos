import Telos.Core.Native.SmtGen
import Telos.Core.Node.Kind

/-!
# telos's typing rules of the operators

The type of an operator's application, from the types of its arguments, by
Logos's typing rules (`__smtx_typeof`) composed with its translation
(`__eo_to_smt`): for each operator whose translation is made of SMT operators
and of the translations of its arguments, the composition of their typing
rules. They type both the CPC terms (`Node.termTyF`,
`Telos/Core/Node/TermTyDefs.lean`) and the nodes (`kindTy`,
`Telos/Core/Node/KindTy.lean`, through `kindOp`), and each is proved to be
Logos's type of the translation (`Telos/Core/Node/SmtTypeFast.lean`:
`nullTy_sound`, …, `spineTy_sound`).

`Native.SmtGen` supplies proven compiler replacements for the SMT functions,
equalities and primitives, so these rules run telos's code even below `Node`.
-/

open Eo
open Smtm
open SmtEval

namespace Telos

/-- The type of a selector application `((DtSel s dd i j) t)` for `t` of type `X`
(Logos's rule of `SmtTerm.Apply (SmtTerm.DtSel …)`). -/
def selAppTy (s : native_String) (dd : SmtDatatypeDecl) (i j : native_Nat) (X : SmtType) : SmtType :=
  let R := __smtx_ret_typeof_sel s dd i j
  __smtx_typeof_guard_wf R (__smtx_typeof_apply (SmtType.FunType (SmtType.Datatype s dd) R) X)

/-- Type the constructor rebuilt by an updater. Field `j` takes the
replacement's type and every other field takes its selector's result type. -/
def updateFieldsTy (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat) (X Y : SmtType) :
    Nat → SmtType → SmtType
  | 0, A => A
  | k + 1, A => __smtx_typeof_apply (updateFieldsTy s dd i j X Y k A)
      (if native_nateq j k then Y else selAppTy s dd i k X)

/-- Type the test and both branches of an update from the two argument types.
The index check is needed even for a constructor with no selectors. -/
def updateTy (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat) (X Y : SmtType) : SmtType :=
  let n := __smtx_dt_num_sels (__smtx_dd_lookup s dd) i
  if native_zlt (native_nat_to_int j) (native_nat_to_int n) then
    let T := SmtType.Datatype s dd
    let C := __smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i
    let test := __smtx_typeof_guard C (__smtx_typeof_apply (.FunType T .Bool) X)
    __smtx_typeof_ite test (updateFieldsTy s dd i j X Y n (__smtx_typeof_guard_wf T C)) X
  else .None

/-- Tuple updates select a field of the unique constructor of `@Tuple`.
The reserved name is internal, so only an explicitly formed tuple can use it. -/
def tupleUpdateTy (i : Int) : SmtType → SmtType → SmtType
  | X@(.Datatype s (.cons s2 d .nil)), Y =>
    if native_and (native_and (native_streq s (native_string_lit "@Tuple"))
        (native_streq s2 (native_string_lit "@Tuple"))) (native_zleq 0 i) then
      updateTy (native_string_lit "@Tuple") (__eo_to_smt_tuple_decl d) 0 (native_int_to_nat i) X Y
    else .None
  | _, _ => .None

/-- Tuple selection with the integer index stored in the node. -/
def tupleIndexTy (n : Int) : SmtType → SmtType
  | X@(.Datatype s (.cons s2 d .nil)) =>
    native_ite (native_and (native_and (native_streq s (native_string_lit "@Tuple"))
        (native_streq s2 (native_string_lit "@Tuple"))) (native_zleq 0 n))
      (selAppTy (native_string_lit "@Tuple") (__eo_to_smt_tuple_decl d) native_nat_zero (native_int_to_nat n) X)
      .None
  | _ => .None

/-- The CPC typing rule also accepts arbitrary index terms. -/
def tupleSelTy (X : SmtType) : SmtTerm → SmtType
  | .Numeral n => tupleIndexTy n X
  | _ => .None

/-- The type of `__eo_to_smt_tuple_prepend_rec dd d tail n acc` for `tail` of
type `TT` and `acc` of type `A`: `A` applied to the types of the first `n`
selectors of `tail`. -/
def prepTy (dd : SmtDatatypeDecl) (TT : SmtType) : Nat → SmtType → SmtType
  | 0, A => A
  | n + 1, A => __smtx_typeof_apply (prepTy dd TT n A) (selAppTy (native_string_lit "@Tuple") dd native_nat_zero n TT)

/-- The type of `(tuple h t)` for `h`, `t` of types `H`, `TT` (`__eo_to_smt_tuple_prepend`). -/
def tupleTy (H : SmtType) : SmtType → SmtType
  | .Datatype s (.cons s2 (.sum c .null) .nil) =>
    let v1 := __eo_to_smt_tuple_decl (.sum (.cons H c) .null)
    let v3 := SmtDatatype.sum c .null
    let C := SmtType.Datatype (native_string_lit "@Tuple") v1
    native_ite (native_and (native_and (native_streq s (native_string_lit "@Tuple"))
        (native_streq s2 (native_string_lit "@Tuple"))) (__smtx_type_wf C))
      (prepTy (__eo_to_smt_tuple_decl v3) (.Datatype s (.cons s2 (.sum c .null) .nil)) (__smtx_dt_num_sels v3 native_nat_zero)
        (__smtx_typeof_apply
          (__smtx_typeof_guard_wf C (__smtx_typeof_dt_cons_rec C
            (__smtx_dt_resolve (__smtx_dd_lookup (native_string_lit "@Tuple") v1) v1) native_nat_zero)) H))
      .None
  | _ => .None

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
  | .bvredand | .bvredor => some fun T => __smtx_typeof_bv_op_1_ret T (.BitVec 1)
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
  | ._at_bvsize => some fun T1 => native_ite (native_zleq 0 (__eo_to_smt_bv_size T1)) SmtType.Int SmtType.None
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
  | .tuple => some tupleTy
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


/-- The rule of an indexed operator applied to an argument, from its index (as
an SMT term) and the type of the argument. -/
def idx1Ty : UserOp1 → Option (SmtTerm → SmtType → SmtType)
  | .repeat => some fun i A => __smtx_typeof_repeat i A
  | .zero_extend => some fun i A => __smtx_typeof_zero_extend i A
  | .sign_extend => some fun i A => __smtx_typeof_sign_extend i A
  | .rotate_left => some fun i A => __smtx_typeof_rotate_left i A
  | .rotate_right => some fun i A => __smtx_typeof_rotate_right i A
  | .re_exp => some fun i A => __smtx_typeof_re_exp i A
  | .int_to_bv => some fun i A => __smtx_typeof_int_to_bv i A
  | _ => none

/-- The rule of an operator with two indices applied to an argument. -/
def idx2Ty : UserOp2 → Option (SmtTerm → SmtTerm → SmtType → SmtType)
  | .extract => some fun i j A => __smtx_typeof_extract i j A
  | .re_loop => some fun i j A => __smtx_typeof_re_loop i j A
  | _ => none

/-! ### Leaves -/

/-- The type of a datatype constructor's translation (`(Term.DtCons s dd i)`):
none for a reserved name, else Logos's rule for the constructor of `s` in the
translated declaration. -/
def dtConsTy (s : native_String) (dd : DatatypeDecl) (i : native_Nat) : SmtType :=
  native_ite (__eo_to_smt_reserved_datatype_name s) SmtType.None
    (let D := __eo_to_smt_datatype_decl dd
     let T := SmtType.Datatype s D
     __smtx_typeof_guard_wf T (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s D) D) i))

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

/-- The type of the empty sequence of the type `S` (`__eo_to_smt_seq_empty`). -/
def seqEmptyTy : SmtType → SmtType
  | .Seq E => __smtx_typeof_guard_wf (.Seq E) (.Seq E)
  | _ => .None

/-- The type of the empty set of the type `S` (`__eo_to_smt_set_empty`). -/
def setEmptyTy : SmtType → SmtType
  | .Set E => __smtx_typeof_guard_wf (.Set E) (.Set E)
  | _ => .None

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

/-- The rule of an operator applied to arguments of the types `ts`. -/
def spineTy (op : UserOp) : List SmtType → Option SmtType
  | [] => nullTy op
  | [A] => (unTy op).map fun r => r A
  | [A, B] => (binTy op).map fun r => r A B
  | [A, B, C] => (terTy op).map fun r => r A B C
  | [A, B, C, D] => (quaTy op).map fun r => r A B C D
  | _ => none

/-- The operator and arity of the kinds whose CPC form is an operator applied to
a fixed number of arguments (`Kind.eoShape` is `.spine (Term.UOp op) (.exactly
n)`: `kindOp_shape`). -/
def kindOp : Kind → Option (UserOp × Nat)
  | .EQUAL => some (.eq, 2)
  | .NOT => some (.not, 1)
  | .TUPLE => some (.tuple, 2)
  | .TUPLE_UNIT => some (.tuple_unit, 0)
  | .IMPLIES => some (.imp, 2)
  | .XOR => some (.xor, 2)
  | .ITE => some (.ite, 3)
  | .SUB => some (.neg, 2)
  | .NEG => some (.__eoo_neg_2, 1)
  | .DIVISION => some (.qdiv, 2)
  | .INTS_DIVISION => some (.div, 2)
  | .INTS_MODULUS => some (.mod, 2)
  | .DIVISION_TOTAL => some (.qdiv_total, 2)
  | .INTS_DIVISION_TOTAL => some (.div_total, 2)
  | .INTS_MODULUS_TOTAL => some (.mod_total, 2)
  | .ABS => some (.abs, 1)
  | .LT => some (.lt, 2)
  | .LEQ => some (.leq, 2)
  | .GT => some (.gt, 2)
  | .GEQ => some (.geq, 2)
  | .TO_REAL => some (.to_real, 1)
  | .TO_INTEGER => some (.to_int, 1)
  | .IS_INTEGER => some (.is_int, 1)
  | .DIVISIBLE => some (.divisible, 2)
  | .POW2 => some (.int_pow2, 1)
  | .INTS_LOG2 => some (.int_log2, 1)
  | .INTS_ISPOW2 => some (.int_ispow2, 1)
  | .SELECT => some (.select, 2)
  | .STRING_LENGTH => some (.str_len, 1)
  | .STRING_SUBSTR => some (.str_substr, 3)
  | .STRING_UPDATE => some (.str_update, 3)
  | .STRING_CHARAT => some (.str_at, 2)
  | .STRING_CONTAINS => some (.str_contains, 2)
  | .STRING_LT => some (.str_lt, 2)
  | .STRING_LEQ => some (.str_leq, 2)
  | .STRING_INDEXOF => some (.str_indexof, 3)
  | .STRING_INDEXOF_RE => some (.str_indexof_re, 3)
  | .STRING_REPLACE => some (.str_replace, 3)
  | .STRING_REPLACE_ALL => some (.str_replace_all, 3)
  | .STRING_REPLACE_RE => some (.str_replace_re, 3)
  | .STRING_REPLACE_RE_ALL => some (.str_replace_re_all, 3)
  | .STRING_PREFIX => some (.str_prefixof, 2)
  | .STRING_SUFFIX => some (.str_suffixof, 2)
  | .STRING_IS_DIGIT => some (.str_is_digit, 1)
  | .STRING_ITOS => some (.str_from_int, 1)
  | .STRING_STOI => some (.str_to_int, 1)
  | .STRING_TO_CODE => some (.str_to_code, 1)
  | .STRING_FROM_CODE => some (.str_from_code, 1)
  | .STRING_TO_LOWER => some (.str_to_lower, 1)
  | .STRING_TO_UPPER => some (.str_to_upper, 1)
  | .STRING_REV => some (.str_rev, 1)
  | .SEQ_UNIT => some (.seq_unit, 1)
  | .SEQ_NTH => some (.seq_nth, 2)
  | .STRING_TO_REGEXP => some (.str_to_re, 1)
  | .STRING_IN_REGEXP => some (.str_in_re, 2)
  | .REGEXP_NONE => some (.re_none, 0)
  | .REGEXP_ALL => some (.re_all, 0)
  | .REGEXP_ALLCHAR => some (.re_allchar, 0)
  | .REGEXP_DIFF => some (.re_diff, 2)
  | .REGEXP_STAR => some (.re_mult, 1)
  | .REGEXP_PLUS => some (.re_plus, 1)
  | .REGEXP_OPT => some (.re_opt, 1)
  | .REGEXP_RANGE => some (.re_range, 2)
  | .REGEXP_COMPLEMENT => some (.re_comp, 1)
  | .STORE => some (.store, 3)
  | .SET_SINGLETON => some (.set_singleton, 1)
  | .SET_UNION => some (.set_union, 2)
  | .SET_INTER => some (.set_inter, 2)
  | .SET_MINUS => some (.set_minus, 2)
  | .SET_MEMBER => some (.set_member, 2)
  | .SET_SUBSET => some (.set_subset, 2)
  | .SET_CHOOSE => some (.set_choose, 1)
  | .SET_IS_EMPTY => some (.set_is_empty, 1)
  | .SET_IS_SINGLETON => some (.set_is_singleton, 1)
  | .SET_INSERT => some (.set_insert, 2)
  | .BITVECTOR_UBV_TO_INT => some (.ubv_to_int, 1)
  | .BITVECTOR_SBV_TO_INT => some (.sbv_to_int, 1)
  | .BITVECTOR_NOT => some (.bvnot, 1)
  | .BITVECTOR_NEG => some (.bvneg, 1)
  | .BITVECTOR_REDOR => some (.bvredor, 1)
  | .BITVECTOR_REDAND => some (.bvredand, 1)
  | .BITVECTOR_NEGO => some (.bvnego, 1)
  | .BITVECTOR_SIZE => some (._at_bvsize, 1)
  | .BITVECTOR_NAND => some (.bvnand, 2)
  | .BITVECTOR_NOR => some (.bvnor, 2)
  | .BITVECTOR_XNOR => some (.bvxnor, 2)
  | .BITVECTOR_COMP => some (.bvcomp, 2)
  | .BITVECTOR_SUB => some (.bvsub, 2)
  | .BITVECTOR_UDIV => some (.bvudiv, 2)
  | .BITVECTOR_UREM => some (.bvurem, 2)
  | .BITVECTOR_SDIV => some (.bvsdiv, 2)
  | .BITVECTOR_SREM => some (.bvsrem, 2)
  | .BITVECTOR_SMOD => some (.bvsmod, 2)
  | .BITVECTOR_SHL => some (.bvshl, 2)
  | .BITVECTOR_LSHR => some (.bvlshr, 2)
  | .BITVECTOR_ASHR => some (.bvashr, 2)
  | .BITVECTOR_ULT => some (.bvult, 2)
  | .BITVECTOR_ULE => some (.bvule, 2)
  | .BITVECTOR_UGT => some (.bvugt, 2)
  | .BITVECTOR_UGE => some (.bvuge, 2)
  | .BITVECTOR_SLT => some (.bvslt, 2)
  | .BITVECTOR_SLE => some (.bvsle, 2)
  | .BITVECTOR_SGT => some (.bvsgt, 2)
  | .BITVECTOR_SGE => some (.bvsge, 2)
  | .BITVECTOR_ULTBV => some (.bvultbv, 2)
  | .BITVECTOR_SLTBV => some (.bvsltbv, 2)
  | .BITVECTOR_UADDO => some (.bvuaddo, 2)
  | .BITVECTOR_SADDO => some (.bvsaddo, 2)
  | .BITVECTOR_UMULO => some (.bvumulo, 2)
  | .BITVECTOR_SMULO => some (.bvsmulo, 2)
  | .BITVECTOR_USUBO => some (.bvusubo, 2)
  | .BITVECTOR_SSUBO => some (.bvssubo, 2)
  | .BITVECTOR_SDIVO => some (.bvsdivo, 2)
  | .BITVECTOR_ITE => some (.bvite, 3)
  | _ => none

/-- The type of an application of the kind `k` to children of types `ts`, by
the rule of its operator (`kindOp`). -/
def kindTyOp (k : Kind) (ts : List SmtType) : Option SmtType :=
  match kindOp k with
  | some (op, n) => if ts.length == n then spineTy op ts else none
  | none => none

end Telos
