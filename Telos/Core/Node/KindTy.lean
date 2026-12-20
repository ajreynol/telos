import Telos.Core.Node.Node
import Cpc.SmtTyping
import Telos.Core.Node.TypeRules
import Telos.Core.Node.TypeToEo

/-!
# Logos's typing rules, on the types of the children

The SMT type of an application, from the SMT types of its children, by the
rules of Logos's `__smtx_typeof`, for the kinds they cover (`kindTy`), and the
type of a free constant (`varTy`). `Node.kept` applies these rules to nodes on
demand. `SmtTypeFast` proves that the result agrees with the specification.
-/


open Smtm
open SmtEval

namespace Telos

/-! Keep the typing interface here; its implementations and compiler
replacement proofs are shared with the rest of telos through `LogosNative`. -/

abbrev smtTypeEq := LogosNative.native_Teq

theorem native_Teq_csimp : @native_Teq = @smtTypeEq := LogosNative.native_Teq_csimp

abbrev smtTypeApply := LogosNative.smtTypeApply

theorem smtTypeApply_csimp : @__smtx_typeof_apply = @smtTypeApply :=
  LogosNative.smtTypeApply_csimp

abbrev smtEqualityTy := LogosNative.smtEqualityTy

theorem smtEqualityTy_csimp : @__smtx_typeof_eq = @smtEqualityTy :=
  LogosNative.smtEqualityTy_csimp

/-- `T` is `Bool`, and then `Bool`. -/
def boolTy1 (T : SmtType) : SmtType :=
  native_ite (native_Teq T SmtType.Bool) SmtType.Bool SmtType.None

/-- `T` and `U` are `Bool`, and then `Bool` (`and`, `or`, `=>`, `xor`). -/
def boolTy2 (T U : SmtType) : SmtType :=
  native_ite (native_Teq T SmtType.Bool)
    (native_ite (native_Teq U SmtType.Bool) SmtType.Bool SmtType.None) SmtType.None

/-- `T` and `U` are regular expressions, and then a regular expression. -/
def reTy2 (T U : SmtType) : SmtType :=
  native_ite (native_Teq T .RegLan) (native_ite (native_Teq U .RegLan) .RegLan .None) .None

/-- The type of the nil of `+` or `*` for a first element of type `T`
(`typedNilOfType`): `0` or `1` of type `T` if it is arithmetic. -/
def arithNilTy : SmtType → SmtType
  | .Int => .Int
  | .Real => .Real
  | _ => .None

/-- The type of a bit-vector operator's typed nil. -/
def bvNilTy : SmtType → SmtType
  | .BitVec w => .BitVec w
  | _ => .None

/-- Datatype names must survive conversion from code points to a Lean string.
Names beginning with `@` are reserved by the CPC translation (including tuples). -/
def simpleName (s : native_String) : Bool :=
  !__eo_to_smt_reserved_datatype_name s && s.all fun n => (Char.ofNat n).toNat == n

/-- For a single constructor in a singleton block, `TypeNode.ofSmt` uses the
type name for the declaration too. -/
def simpleBlockName (s : native_String) : SmtDatatypeDecl → Bool
  | .cons t (.sum _ .null) .nil => s == t
  | _ => true

mutual

/-- A type whose CPC term (`TypeNode.eoOfSmt`) translates back to it
(`eoOfSmt_simple`). For recursive datatypes, check the fields of each
declaration once and check references by name. -/
def simpleTy : SmtType → Bool
  | .Bool | .Int | .Real | .RegLan | .BitVec _ | .USort _ => true
  | .Seq .Char => true
  | .Seq e | .Set e => simpleTy e
  | .Map i e | .FunType i e => simpleTy i && simpleTy e
  | .Datatype s d =>
    if s = native_string_lit "@Tuple" then simpleTuple d
    else simpleName s && simpleBlockName s d && simpleDecl d
  | .TypeRef s => simpleName s
  | _ => false

def simpleDecl : SmtDatatypeDecl → Bool
  | .nil => true
  | .cons s d ds => simpleName s && simpleDt d && simpleDecl ds

def simpleDt : SmtDatatype → Bool
  | .null => true
  | .sum c d => simpleFields c && simpleDt d

def simpleFields : SmtDatatypeCons → Bool
  | .unit => true
  | .cons t c => simpleTy t && simpleFields c

/-- CPC treats `@Tuple` specially and checks each field as a component type. -/
def simpleTuple : SmtDatatypeDecl → Bool
  | .cons s (.sum c .null) .nil => s == native_string_lit "@Tuple" && simpleTupleFields c
  | _ => false

def simpleTupleFields : SmtDatatypeCons → Bool
  | .unit => true
  | .cons t c => simpleTy t && __smtx_type_wf_component t && simpleTupleFields c

end

/-- The element type of a typed list whose elements have types `ts`, ended by
a nil of element type `N` (`__eo_to_smt_typed_list_elem_type`): the type they
all have, if they do. -/
def listElemTy (ts : List SmtType) (N : SmtType) : SmtType :=
  ts.foldr (fun t acc => native_ite (native_Teq t acc) t .None) N

/-- The type of `(distinct x₁ … xₙ)`, n ≥ 2, for `xᵢ` of types `ts`: Boolean
if all have the type of `x₁`, the nil's (`typedNilOfType`), when it is simple. -/
def distinctTy : List SmtType → Option SmtType
  | ts@(T :: _ :: _) =>
    if simpleTy T then
      some (native_ite (native_Teq (listElemTy ts (native_ite (__smtx_type_wf T) T .None)) .None)
        .None .Bool)
    else none
  | _ => none

/-- The type of `(str.++ x₁ … xₙ)`, n ≥ 2, for `xᵢ` of types `ts`, the first a
sequence of elements of type `E` other than characters: ended by the empty
sequence of its type (`typedNilOfType`), when that type is simple. -/
def seqCatTy (E : SmtType) (ts : List SmtType) : Option SmtType :=
  if E ≠ .Char ∧ simpleTy (.Seq E) then some (ts.foldr __smtx_typeof_seq_op_2 (seqEmptyTy (.Seq E))) else none

/-- The type of an application of the kind `k` to children of types `ts`, by
Logos's typing rules, for the kinds it covers. -/
def kindTy : Kind → List SmtType → Option SmtType
  | .NOT, [T] => some (boolTy1 T)
  | .IMPLIES, [T, U] | .XOR, [T, U] => some (boolTy2 T U)
  | .AND, ts@(_ :: _ :: _) | .OR, ts@(_ :: _ :: _) => some (ts.foldr boolTy2 .Bool)
  | .EQUAL, [T, U] => some (__smtx_typeof_eq T U)
  | .ITE, [C, T, U] => some (__smtx_typeof_ite C T U)
  | .ADD, ts@(T :: _ :: _) | .MULT, ts@(T :: _ :: _) =>
    some (ts.foldr __smtx_typeof_arith_overload_op_2 (arithNilTy T))
  | .BITVECTOR_ADD, ts@(T :: _ :: _) | .BITVECTOR_MULT, ts@(T :: _ :: _)
  | .BITVECTOR_AND, ts@(T :: _ :: _) | .BITVECTOR_OR, ts@(T :: _ :: _)
  | .BITVECTOR_XOR, ts@(T :: _ :: _) =>
    some (ts.foldr __smtx_typeof_bv_op_2 (bvNilTy T))
  | .SUB, [T, U] => some (__smtx_typeof_arith_overload_op_2 T U)
  | .NEG, [T] => some (__smtx_typeof_arith_overload_op_1 T)
  | .LT, [T, U] | .LEQ, [T, U] | .GT, [T, U] | .GEQ, [T, U] =>
    some (__smtx_typeof_arith_overload_op_2_ret T U .Bool)
  | .DIVISION, [T, U] | .DIVISION_TOTAL, [T, U] => some (__smtx_typeof_arith_overload_op_2_ret T U .Real)
  | .TO_REAL, [T] => some (native_ite (native_Teq T .Int) .Real .None)
  | .STRING_LENGTH, [T] => some (__smtx_typeof_seq_op_1_ret T .Int)
  | .STRING_SUBSTR, [S, I, J] => some (__smtx_typeof_str_substr S I J)
  -- (strings end with the empty string; other sequences with the empty
  -- sequence of their type, `seqCatTy`)
  | .BITVECTOR_CONCAT, ts@(.BitVec _ :: _ :: _) => some (ts.foldr __smtx_typeof_concat (.BitVec 0))
  | .STRING_CONCAT, ts@(.Seq .Char :: _ :: _) => some (ts.foldr __smtx_typeof_seq_op_2 (.Seq .Char))
  | .STRING_CONCAT, ts@(.Seq E :: _ :: _) => seqCatTy E ts
  | .ABS, [T] => some (__smtx_typeof_arith_overload_op_1 T)
  | .TO_INTEGER, [T] => some (native_ite (native_Teq T .Real) .Int .None)
  | .IS_INTEGER, [T] => some (native_ite (native_Teq T .Real) .Bool .None)
  | .INTS_DIVISION, [T, U] => some (native_ite (native_Teq T .Int) (native_ite (native_Teq U .Int) .Int .None) .None)
  | .INTS_MODULUS, [T, U] => some (native_ite (native_Teq T .Int) (native_ite (native_Teq U .Int) .Int .None) .None)
  | .INTS_DIVISION_TOTAL, [T, U] => some (native_ite (native_Teq T .Int) (native_ite (native_Teq U .Int) .Int .None) .None)
  | .INTS_MODULUS_TOTAL, [T, U] => some (native_ite (native_Teq T .Int) (native_ite (native_Teq U .Int) .Int .None) .None)
  | .DIVISIBLE, [T, U] => some (native_ite (native_Teq T .Int) (native_ite (native_Teq U .Int) .Bool .None) .None)
  | .STRING_UPDATE, [T, U, W] => some (__smtx_typeof_str_update T U W)
  | .STRING_CHARAT, [T, U] => some (__smtx_typeof_str_at T U)
  | .STRING_CONTAINS, [T, U] => some (__smtx_typeof_seq_op_2_ret T U .Bool)
  | .STRING_PREFIX, [T, U] => some (__smtx_typeof_seq_op_2_ret T U .Bool)
  | .STRING_SUFFIX, [T, U] => some (__smtx_typeof_seq_op_2_ret T U .Bool)
  | .STRING_LT, [T, U] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U (.Seq .Char)) .Bool .None) .None)
  | .STRING_LEQ, [T, U] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U (.Seq .Char)) .Bool .None) .None)
  | .STRING_INDEXOF, [T, U, W] => some (__smtx_typeof_str_indexof T U W)
  | .STRING_INDEXOF_RE, [T, U, W] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U .RegLan) (native_ite (native_Teq W .Int) .Int .None) .None) .None)
  | .STRING_REPLACE, [T, U, W] => some (__smtx_typeof_seq_op_3 T U W)
  | .STRING_REPLACE_ALL, [T, U, W] => some (__smtx_typeof_seq_op_3 T U W)
  | .STRING_REPLACE_RE, [T, U, W] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U .RegLan) (native_ite (native_Teq W (.Seq .Char)) ((.Seq .Char)) .None) .None) .None)
  | .STRING_REPLACE_RE_ALL, [T, U, W] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U .RegLan) (native_ite (native_Teq W (.Seq .Char)) ((.Seq .Char)) .None) .None) .None)
  | .STRING_IS_DIGIT, [T] => some (native_ite (native_Teq T (.Seq .Char)) .Bool .None)
  | .STRING_ITOS, [T] => some (native_ite (native_Teq T .Int) ((.Seq .Char)) .None)
  | .STRING_STOI, [T] => some (native_ite (native_Teq T (.Seq .Char)) .Int .None)
  | .STRING_TO_CODE, [T] => some (native_ite (native_Teq T (.Seq .Char)) .Int .None)
  | .STRING_FROM_CODE, [T] => some (native_ite (native_Teq T .Int) ((.Seq .Char)) .None)
  | .STRING_TO_LOWER, [T] => some (native_ite (native_Teq T (.Seq .Char)) ((.Seq .Char)) .None)
  | .STRING_TO_UPPER, [T] => some (native_ite (native_Teq T (.Seq .Char)) ((.Seq .Char)) .None)
  | .STRING_REV, [T] => some (__smtx_typeof_seq_op_1 T)
  | .STRING_TO_REGEXP, [T] => some (native_ite (native_Teq T (.Seq .Char)) .RegLan .None)
  | .STRING_IN_REGEXP, [T, U] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U .RegLan) .Bool .None) .None)
  | .REGEXP_NONE, [] => some .RegLan
  | .REGEXP_ALL, [] => some .RegLan
  | .REGEXP_ALLCHAR, [] => some .RegLan
  | .REGEXP_DIFF, [T, U] => some (native_ite (native_Teq T .RegLan) (native_ite (native_Teq U .RegLan) .RegLan .None) .None)
  | .REGEXP_STAR, [T] => some (native_ite (native_Teq T .RegLan) .RegLan .None)
  | .REGEXP_PLUS, [T] => some (native_ite (native_Teq T .RegLan) .RegLan .None)
  | .REGEXP_OPT, [T] => some (native_ite (native_Teq T .RegLan) .RegLan .None)
  | .REGEXP_RANGE, [T, U] => some (native_ite (native_Teq T (.Seq .Char)) (native_ite (native_Teq U (.Seq .Char)) .RegLan .None) .None)
  | .REGEXP_COMPLEMENT, [T] => some (native_ite (native_Teq T .RegLan) .RegLan .None)
  | .REGEXP_CONCAT, ts@(_ :: _ :: _) | .REGEXP_INTER, ts@(_ :: _ :: _) | .REGEXP_UNION, ts@(_ :: _ :: _) =>
    some (ts.foldr reTy2 .RegLan)
  | .SET_CHOOSE, [A] => some (setChooseTy A)
  | .SET_IS_EMPTY, [A] => some (setIsEmptyTy A)
  | .SET_IS_SINGLETON, [A] => some (setIsSingletonTy A)
  | .DISTINCT, ts@(_ :: _ :: _) => distinctTy ts
  | .SELECT, [A, I] => some (__smtx_typeof_select A I)
  | .STORE, [A, I, E] => some (__smtx_typeof_store A I E)
  | k, ts => kindTyOp k ts

/-- The type a node keeps, and what its parents need to know of it to type
themselves:
- `ty T`: its type;
- `fn A R`: a skolem that is a function (it has no type of its own in Logos): the
  types of its argument and result;
- `uf F`: a declared constant, of type `F`;
- `bvar T`: a variable of type `T`;
- `binder Ts`: a list of variables of types `Ts`;
- `quant Ts`: a universal formula (a Boolean) over variables of types `Ts`;
- `recat n`: a concatenation of `n` regular expressions;
- `num i`: the integer `i`. -/
inductive KeptTy where
  | none
  | ty (T : SmtType)
  | fn (arg res : SmtType)
  | uf (T : SmtType)
  | bvar (T : SmtType)
  | binder (Ts : List SmtType)
  | quant (Ts : List SmtType)
  | recat (n : Nat)
  | num (i : Int)
  deriving Inhabited

namespace KeptTy

def ty? : KeptTy → Option SmtType
  | .ty T | .uf T | .bvar T => some T
  | .quant _ => some .Bool
  | .recat _ => some .RegLan
  | .num _ => some .Int
  | _ => Option.none

def bvar? : KeptTy → Option SmtType
  | .bvar T => some T
  | _ => Option.none

def ofOption : Option SmtType → KeptTy
  | some T => .ty T
  | Option.none => .none

/-- `tys`, with the types found so far in reverse: a loop (a tail call), so
that a node with many children does not overflow the stack. -/
def tysAux : List KeptTy → List SmtType → Option (List SmtType)
  | [], acc => some acc.reverse
  | k :: ks, acc =>
    match k.ty? with
    | some T => tysAux ks (T :: acc)
    | Option.none => Option.none

/-- The types of the children, if each keeps one. -/
def tys (ks : List KeptTy) : Option (List SmtType) := tysAux ks []

/-- `bvars`, with the types found so far in reverse (a loop, as `tysAux`). -/
def bvarsAux : List KeptTy → List SmtType → Option (List SmtType)
  | [], acc => some acc.reverse
  | k :: ks, acc =>
    match k.bvar? with
    | some T => bvarsAux ks (T :: acc)
    | Option.none => Option.none

/-- The types of variables, if the children are. -/
def bvars (ks : List KeptTy) : Option (List SmtType) := bvarsAux ks []

theorem tysAux_acc (ks : List KeptTy) (acc : List SmtType) :
    tysAux ks acc = (tysAux ks []).map (acc.reverse ++ ·) := by
  induction ks generalizing acc with
  | nil => simp [tysAux]
  | cons k ks ih =>
    simp only [tysAux]
    cases k.ty? with
    | none => rfl
    | some T => dsimp only; rw [ih (T :: acc), ih [T]]; simp [Option.map_map, Function.comp_def]

theorem bvarsAux_acc (ks : List KeptTy) (acc : List SmtType) :
    bvarsAux ks acc = (bvarsAux ks []).map (acc.reverse ++ ·) := by
  induction ks generalizing acc with
  | nil => simp [bvarsAux]
  | cons k ks ih =>
    simp only [bvarsAux]
    cases k.bvar? with
    | none => rfl
    | some T => dsimp only; rw [ih (T :: acc), ih [T]]; simp [Option.map_map, Function.comp_def]

@[simp] theorem tys_nil : tys [] = some [] := rfl

/-- `tys` by its children, last first (its definition before it became a loop). -/
theorem tys_cons (k : KeptTy) (ks : List KeptTy) :
    tys (k :: ks) = (tys ks).bind fun ts => k.ty?.map (· :: ts) := by
  simp only [tys, tysAux]
  cases k.ty? with
  | none => cases tysAux ks [] <;> rfl
  | some T => dsimp only; rw [tysAux_acc ks [T]]; cases tysAux ks [] <;> simp

@[simp] theorem bvars_nil : bvars [] = some [] := rfl

/-- `bvars` by its children, last first (its definition before it became a loop). -/
theorem bvars_cons (k : KeptTy) (ks : List KeptTy) :
    bvars (k :: ks) = (bvars ks).bind fun ts => k.bvar?.map (· :: ts) := by
  simp only [bvars, bvarsAux]
  cases k.bvar? with
  | none => cases bvarsAux ks [] <;> rfl
  | some T => dsimp only; rw [bvarsAux_acc ks [T]]; cases bvarsAux ks [] <;> simp

/-- The type of `(f t₁ … tₙ)`, from what `f` and the arguments keep. -/
def apply : KeptTy → List KeptTy → KeptTy
  | .fn A R, [k] => if k.ty? = some A then .ty R else .none
  | .uf F, k :: ks | .bvar F, k :: ks =>
    match tys (k :: ks) with
    | some ts => .ty (ts.foldl __smtx_typeof_apply F)
    | Option.none => .none
  | _, _ => .none

end KeptTy

/-- What a skolem keeps, from the types of its cache values. -/
def skolemTy : SkolemId → List SmtType → KeptTy
  -- the purification skolem `(@purify t)` has the type of `t`
  | .PURIFY, [T] => .ty T
  | .INT_DIV_BY_ZERO, [] | .MOD_BY_ZERO, [] => .fn .Int .Int
  | .DIV_BY_ZERO, [] => .fn .Real .Real
  | .STRINGS_STOI_NON_DIGIT, [.Seq .Char] => .ty .Int
  | .STRINGS_NUM_OCCUR, [.Seq E, .Seq F] => if E = F then .ty .Int else .none
  | .STRINGS_NUM_OCCUR_RE, [.Seq .Char, .RegLan] => .ty .Int
  | .STRINGS_STOI_RESULT, [.Seq .Char] => .fn .Int .Int
  | .STRINGS_ITOS_RESULT, [.Int] => .fn .Int .Int
  | .STRINGS_OCCUR_INDEX, [.Seq E, .Seq F] => if E = F then .fn .Int .Int else .none
  | .STRINGS_OCCUR_INDEX_RE, [.Seq .Char, .RegLan] => .fn .Int .Int
  | .STRINGS_REPLACE_ALL_RESULT, [.Seq E, .Seq F, .Seq G] =>
    if E = F ∧ F = G then .fn .Int (.Seq E) else .none
  | .STRINGS_REPLACE_RE_ALL_RESULT, [.Seq .Char, .RegLan, .Seq .Char] => .fn .Int (.Seq .Char)
  | .SETS_DEQ_DIFF, [A, B] => .ty (setDeqTy A B)
  | .STRINGS_DEQ_DIFF, [A, B] => .ty (__smtx_typeof_seq_diff A B)
  | .ARRAY_DEQ_DIFF, [A, B] => .ty (arrDeqTy A B)
  | _, _ => .none

/-- The indices of an indexed operator are already integers. Check their
bounds and compute widths directly, including on ill-typed inputs. -/
def bvExtractTy (hi lo : Int) : SmtType → SmtType
  | .BitVec w =>
    let width := hi + 1 - lo
    if 0 ≤ lo ∧ hi < w ∧ 0 < width then .BitVec width.toNat else .None
  | _ => .None

def bvRepeatTy (i : Int) : SmtType → SmtType
  | .BitVec w => if 1 ≤ i then .BitVec (i * w).toNat else .None
  | _ => .None

def bvExtendTy (i : Int) : SmtType → SmtType
  | .BitVec w => if 0 ≤ i then .BitVec (i + w).toNat else .None
  | _ => .None

def bvRotateTy (i : Int) : SmtType → SmtType
  | .BitVec w => if 0 ≤ i then .BitVec w else .None
  | _ => .None

def intToBvTy (i : Int) : SmtType → SmtType
  | .Int => if 0 ≤ i then .BitVec i.toNat else .None
  | _ => .None

/-- The type of an application of an indexed kind. -/
def indexedTy : Kind → List Int → List SmtType → Option SmtType
  | .REGEXP_REPEAT, [i], [.RegLan] => if 0 ≤ i then some .RegLan else none
  | .REGEXP_LOOP, [i, j], [.RegLan] => if 0 ≤ i ∧ 0 ≤ j then some .RegLan else none
  | .TUPLE_UPDATE, [i], [X, Y] => some (tupleUpdateTy i X Y)
  | .TUPLE_SELECT, [i], [X] => some (tupleIndexTy i X)
  | .BITVECTOR_EXTRACT, [hi, lo], [X] => some (bvExtractTy hi lo X)
  | .BITVECTOR_REPEAT, [i], [X] => some (bvRepeatTy i X)
  | .BITVECTOR_ZERO_EXTEND, [i], [X] => some (bvExtendTy i X)
  | .BITVECTOR_SIGN_EXTEND, [i], [X] => some (bvExtendTy i X)
  | .BITVECTOR_ROTATE_LEFT, [i], [X] => some (bvRotateTy i X)
  | .BITVECTOR_ROTATE_RIGHT, [i], [X] => some (bvRotateTy i X)
  | .INT_TO_BITVECTOR, [i], [X] => some (intToBvTy i X)
  | _, _, _ => none

/-- Validate a variable's declared type directly, including recursive datatypes. -/
def varTy (T : TypeNode) : Option SmtType :=
  let s := T.sortTyping
  if s.wellFormed then some s.type else none

/-- Type the constructor using its declaration as a shared block. -/
def constructorTy (s : String) (d : DtDecl) (i : Nat) : SmtType :=
  dtConsTy (native_string_lit s) d.toEo i

def constructorTyCached (s : String) (d : DtDecl) (i : Nat) : SmtType :=
  let name := native_string_lit s
  let block := d.smtLayout
  let T := SortTyping.datatype name block
  if T.wellFormed then
    __smtx_typeof_dt_cons_rec T.type (__smtx_dt_resolve (__smtx_dd_lookup name block.smt) block.smt) i
  else .None

@[csimp] theorem constructorTy_csimp : @constructorTy = @constructorTyCached := by
  funext s d i
  simp only [constructorTy, constructorTyCached, dtConsTy, TypeNode.datatypeTyping_eq,
    TypeNode.smtBlock_translation]
  by_cases h : __eo_to_smt_reserved_datatype_name (native_string_lit s) = true <;>
    simp [h, native_ite, __eo_to_smt_type, SortTyping.atomic, __smtx_typeof_guard_wf, __smtx_type_wf,
      __smtx_type_wf_component, __smtx_type_wf_rec, __smtx_inhabited_type, native_and]

/-- Type a selector using the translated block and its validation. -/
def selectorTy (s : String) (d : DtDecl) (i j : Nat) (X : SmtType) : SmtType :=
  selTy (native_string_lit s) d.toEo i j X

def selectorTyCached (s : String) (d : DtDecl) (i j : Nat) (X : SmtType) : SmtType :=
  let name := native_string_lit s
  let block := d.smtLayout
  let D := block.smt
  if __eo_to_smt_reserved_datatype_name name || !smtTypeEq (.Datatype name D) X then .None
  else
    let R := __smtx_ret_typeof_sel name D i j
    if TypeNode.blockRangeWf block R then R else .None

@[csimp] theorem selectorTy_csimp : @selectorTy = @selectorTyCached := by
  funext s d i j X
  simp only [selectorTy, selectorTyCached, selTy, TypeNode.smtBlock_translation,
    TypeNode.smtBlock_rangeWf, ← native_Teq_csimp]
  by_cases h : __eo_to_smt_reserved_datatype_name (native_string_lit s) = true <;>
    simp [h, native_ite, __smtx_typeof_guard_wf, __smtx_typeof_apply, __smtx_typeof_guard, native_Teq]
  split <;> simp_all

/-- The tester uses the same declaration as an update. -/
def testerType (s : native_String) (b : DatatypeBlock) (i : Nat) (X : SmtType) : SmtType :=
  if __eo_to_smt_reserved_datatype_name s then .None
  else
    let T := SmtType.Datatype s b.smt
    __smtx_typeof_guard (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s b.smt) b.smt) i)
      (__smtx_typeof_apply (.FunType T .Bool) X)

/-- Type an update with the selector's datatype declaration. -/
def updaterTy (s : String) (d : DtDecl) (i j : Nat) (X Y : SmtType) : SmtType :=
  let name := native_string_lit s
  if __eo_to_smt_reserved_datatype_name name then .None
  else updateTy name d.smtLayout.smt i j X Y

/-- What a skolem keeps, from what its cache values keep. -/
def skolemKept (id : SkolemId) (ks : List KeptTy) : KeptTy :=
  match id, ks with
  -- `(@quantifiers_skolemize q i)`: the type of the `i`-th variable of `q`
  | .QUANTIFIERS_SKOLEMIZE, [.quant Ts, .num i] =>
    if 0 ≤ i then
      match Ts[i.toNat]? with
      | some T => .ty T
      | none => .none
    else .none
  -- `(@re_unfold_pos_component s r i)`: a string, if `r` has component `i`
  | .RE_UNFOLD_POS_COMPONENT, [k, .recat n, .num i] =>
    if k.ty? = some (.Seq .Char) ∧ 0 ≤ i ∧ i.toNat < n then .ty (.Seq .Char) else .none
  | id, ks =>
    match KeptTy.tys ks with
    | some ts => skolemTy id ts
    | none => .none

/-- What an application of the kind `k` keeps, from what its children keep. -/
def appKept (k : Kind) (ks : List KeptTy) : KeptTy :=
  match k, ks with
  | .BOUND_VAR_LIST, ks =>
    match KeptTy.bvars ks with
    | some Ts => .binder Ts
    | none => .none
  | .FORALL, [.binder (T :: Ts), b] | .FORALL, [.binder (T :: Ts), b, _] =>
    if b.ty? = some .Bool then .quant (T :: Ts) else .none
  | .EXISTS, [.binder (_ :: _), b] | .EXISTS, [.binder (_ :: _), b, _] =>
    if b.ty? = some .Bool then .ty .Bool else .none
  | k, ks =>
    match KeptTy.tys ks with
    | some ts =>
      if k == .REGEXP_CONCAT && kindTy k ts == some .RegLan then .recat ts.length else .ofOption (kindTy k ts)
    | none => .none

namespace Const

/-- The SMT type of a constant, for the constants `Const.ty` covers. -/
def ty : Const → Option Smtm.SmtType
  | .boolean _ => some .Bool
  | .integer _ => some .Int
  | .rational _ => some .Real
  | .string w => some (SmtEval.native_ite (SmtEval.native_string_valid w) (.Seq .Char) .None)
  | .bitVector w v => some (SmtEval.native_ite (SmtEval.native_and (SmtEval.native_zleq 0 w)
      (SmtEval.native_zeq v (SmtEval.native_mod_total v (SmtEval.native_int_pow2 w))))
      (.BitVec (SmtEval.native_int_to_nat w)) .None)
  | .emptySet T => some (setEmptyTy (TypeNode.set T).sortTyping.type)
  | .emptySeq T => some (seqEmptyTy (TypeNode.sequence T).sortTyping.type)
  | .dtCons (.datatype s d) i => some (constructorTy s d i)
  | .dtSel (.datatype _ _) _ _ => some .None
  | _ => none

end Const

namespace Node

def termKept (k : Kind) (f : Node) (fk : KeptTy) (ks : List KeptTy) : KeptTy :=
  if k == .APPLY_UF then fk.apply ks
  else
    match k, f, ks with
    | .APPLY_CONSTRUCTOR, .const (.dtCons (.datatype _ _) _), ks =>
      match KeptTy.tys ks, fk with
      | some ts, .ty C => .ty (ts.foldl Smtm.__smtx_typeof_apply C)
      | _, _ => .none
    | .APPLY_SELECTOR, .const (.dtSel (.datatype s d) i j), [k₁] =>
      match k₁.ty? with
      | some X => .ty (selectorTy s d i j X)
      | none => .none
    | .APPLY_UPDATER, .const (.dtSel (.datatype s d) i j), [k₁, k₂] =>
      match k₁.ty?, k₂.ty? with
      | some X, some Y => .ty (updaterTy s d i j X Y)
      | _, _ => .none
    | .APPLY_TESTER, .const (.dtCons (.datatype s d) i), [k₁] =>
      match k₁.ty? with
      | some X => .ty (testerType (SmtEval.native_string_lit s) d.smtLayout i X)
      | none => .none
    | _, _, _ => .none

def indexedKept (k : Kind) (is : Array Int) (ks : List KeptTy) : KeptTy :=
  match KeptTy.tys ks with
  | some ts => .ofOption (indexedTy k is.toList ts)
  | none => .none

/-- Partial typing information for a node. `.none` means these rules do not
cover the node. An invalid SMT type is a separate result. -/
def kept : Node → KeptTy
  | .const c =>
    match c with
    | .integer i => .num i
    | c => .ofOption c.ty
  | .var _ T =>
    match varTy T with
    | some S => .uf S
    | none => .none
  | .boundVar _ T =>
    match varTy T with
    | some S => .bvar S
    | none => .none
  | .skolem id cs => skolemKept id (cs.attach.toList.map fun ⟨c, _⟩ => c.kept)
  | .app (.kind k) cs => appKept k (cs.attach.toList.map fun ⟨c, _⟩ => c.kept)
  | .app (.indexed k is) cs => indexedKept k is (cs.attach.toList.map fun ⟨c, _⟩ => c.kept)
  | .app (.node k f) cs => termKept k f f.kept (cs.attach.toList.map fun ⟨c, _⟩ => c.kept)

end Node

end Telos
