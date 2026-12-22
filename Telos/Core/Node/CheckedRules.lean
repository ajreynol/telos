import Telos.Core.Node.TypeNode
import Telos.Core.Node.SkolemId

/-!
# Typing rules on sorts

The type of an application from the checked types of its operator and
operands. `Node.checkType` (`Telos/Core/Node/Node.lean`) applies these rules
once, when a node is built, and keeps the result in the node.
`CheckedTypeSound` proves agreement with the specification.
-/

namespace Telos

/-- Checks frequently compare the very same declared sort on two operands. -/
private def TypeNode.decEqPtr (a b : TypeNode) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

@[csimp] private theorem TypeNode.decEqPtr_eq : @instDecidableEqTypeNode = @TypeNode.decEqPtr :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

namespace Node

/-- An operator with one fixed signature. -/
def fixedArgs (args : List TypeNode) (res : TypeNode) (ts : List TypeNode) : Option TypeNode :=
  if ts == args then some res else none

/-- The n-ary operators have at least two arguments. -/
def sameArgs (t res : TypeNode) : List TypeNode → Option TypeNode
  | a :: b :: ts => if a == t && b == t && ts.all (· == t) then some res else none
  | _ => none

def checkArith (res : Option TypeNode) : List TypeNode → Option TypeNode
  | [.integer, .integer] => some (res.getD .integer)
  | [.real, .real] => some (res.getD .real)
  | _ => none

def checkBvUnary (res : Option TypeNode) : List TypeNode → Option TypeNode
  | [t@(.bitVector _)] => some (res.getD t)
  | _ => none

def checkBvBinary (res : Option TypeNode) : List TypeNode → Option TypeNode
  | [t@(.bitVector _), u] => if t == u then some (res.getD t) else none
  | _ => none

def concatWidth (ts : List TypeNode) : Option Nat :=
  ts.foldlM (fun w t => match t with
    | .bitVector i => some (w + i.toNat)
    | _ => none) 0

def checkSeqArgs (res : TypeNode → TypeNode) (args : TypeNode → List TypeNode) :
    List TypeNode → Option TypeNode
  | .string :: ts => fixedArgs (args .string) (res .string) ts
  | t@(.sequence _) :: ts => fixedArgs (args t) (res t) ts
  | _ => none

/-- Check arity and operand sorts, including overloaded operators. A typed
empty terminator needs a valid element sort even if no such term appears
among the children. -/
def checkKind : Kind → List TypeNode → Option TypeNode
  | .NOT => fixedArgs [.boolean] .boolean
  | .IMPLIES | .XOR => fixedArgs [.boolean, .boolean] .boolean
  | .AND | .OR => sameArgs .boolean .boolean
  | .EQUAL => fun
    | [t, u] => if t == u then some .boolean else none
    | _ => none
  | .DISTINCT => fun
    | t :: ts => if t.valid then sameArgs t .boolean (t :: ts) else none
    | _ => none
  | .ITE => fun
    | [.boolean, t, u] => if t == u then some t else none
    | _ => none
  | .ADD | .MULT => fun
    | .integer :: ts => sameArgs .integer .integer (.integer :: ts)
    | .real :: ts => sameArgs .real .real (.real :: ts)
    | _ => none
  | .ABS | .NEG => fun
    | [.integer] => some .integer
    | [.real] => some .real
    | _ => none
  | .SUB => checkArith none
  | .LT | .LEQ | .GT | .GEQ => checkArith (some .boolean)
  | .DIVISION | .DIVISION_TOTAL => checkArith (some .real)
  | .DIVISIBLE => fixedArgs [.integer, .integer] .boolean
  | .INTS_DIVISION | .INTS_MODULUS | .INTS_DIVISION_TOTAL | .INTS_MODULUS_TOTAL =>
    fixedArgs [.integer, .integer] .integer
  | .POW2 | .INTS_LOG2 => fixedArgs [.integer] .integer
  | .INTS_ISPOW2 => fixedArgs [.integer] .boolean
  | .TO_REAL => fixedArgs [.integer] .real
  | .TO_INTEGER => fixedArgs [.real] .integer
  | .IS_INTEGER => fixedArgs [.real] .boolean
  | .BITVECTOR_ADD | .BITVECTOR_MULT | .BITVECTOR_AND | .BITVECTOR_OR | .BITVECTOR_XOR => fun
    | t@(.bitVector _) :: ts => sameArgs t t (t :: ts)
    | _ => none
  | .BITVECTOR_CONCAT => fun
    | ts@(_ :: _ :: _) => (concatWidth ts).map fun w => .bitVector w
    | _ => none
  | .BITVECTOR_NOT | .BITVECTOR_NEG => checkBvUnary none
  | .BITVECTOR_NEGO => checkBvUnary (some .boolean)
  | .BITVECTOR_SBV_TO_INT | .BITVECTOR_UBV_TO_INT | .BITVECTOR_SIZE =>
    checkBvUnary (some .integer)
  | .BITVECTOR_REDOR | .BITVECTOR_REDAND => checkBvUnary (some (.bitVector 1))
  | .BITVECTOR_SUB | .BITVECTOR_NAND | .BITVECTOR_NOR | .BITVECTOR_XNOR
  | .BITVECTOR_UDIV | .BITVECTOR_UREM | .BITVECTOR_SDIV | .BITVECTOR_SREM
  | .BITVECTOR_SMOD | .BITVECTOR_SHL | .BITVECTOR_LSHR | .BITVECTOR_ASHR =>
    checkBvBinary none
  | .BITVECTOR_COMP | .BITVECTOR_ULTBV | .BITVECTOR_SLTBV =>
    checkBvBinary (some (.bitVector 1))
  | .BITVECTOR_ULT | .BITVECTOR_ULE | .BITVECTOR_UGT | .BITVECTOR_UGE
  | .BITVECTOR_SLT | .BITVECTOR_SLE | .BITVECTOR_SGT | .BITVECTOR_SGE
  | .BITVECTOR_UADDO | .BITVECTOR_SADDO | .BITVECTOR_UMULO | .BITVECTOR_SMULO
  | .BITVECTOR_USUBO | .BITVECTOR_SSUBO | .BITVECTOR_SDIVO => checkBvBinary (some .boolean)
  | .BITVECTOR_ITE => fun
    | [.bitVector 1, t, u] => if t == u then some t else none
    | _ => none
  | .STRING_LENGTH => checkSeqArgs (fun _ => .integer) (fun _ => [])
  | .STRING_REV => checkSeqArgs id (fun _ => [])
  | .STRING_CHARAT => checkSeqArgs id (fun _ => [.integer])
  | .STRING_SUBSTR => checkSeqArgs id (fun _ => [.integer, .integer])
  | .STRING_UPDATE => checkSeqArgs id (fun t => [.integer, t])
  | .STRING_CONTAINS | .STRING_PREFIX | .STRING_SUFFIX =>
    checkSeqArgs (fun _ => .boolean) (fun t => [t])
  | .STRING_INDEXOF => checkSeqArgs (fun _ => .integer) (fun t => [t, .integer])
  | .STRING_REPLACE | .STRING_REPLACE_ALL => checkSeqArgs id (fun t => [t, t])
  | .STRING_CONCAT => fun
    | .string :: ts => sameArgs .string .string (.string :: ts)
    | t@(.sequence _) :: ts => if t.valid then sameArgs t t (t :: ts) else none
    | _ => none
  | .STRING_LT | .STRING_LEQ => fixedArgs [.string, .string] .boolean
  | .STRING_INDEXOF_RE => fixedArgs [.string, .regExp, .integer] .integer
  | .STRING_REPLACE_RE | .STRING_REPLACE_RE_ALL => fixedArgs [.string, .regExp, .string] .string
  | .STRING_IS_DIGIT => fixedArgs [.string] .boolean
  | .STRING_ITOS | .STRING_FROM_CODE => fixedArgs [.integer] .string
  | .STRING_STOI | .STRING_TO_CODE => fixedArgs [.string] .integer
  | .STRING_TO_LOWER | .STRING_TO_UPPER => fixedArgs [.string] .string
  | .STRING_TO_REGEXP => fixedArgs [.string] .regExp
  | .STRING_IN_REGEXP => fixedArgs [.string, .regExp] .boolean
  | .REGEXP_NONE | .REGEXP_ALL | .REGEXP_ALLCHAR => fixedArgs [] .regExp
  | .REGEXP_DIFF => fixedArgs [.regExp, .regExp] .regExp
  | .REGEXP_STAR | .REGEXP_PLUS | .REGEXP_OPT | .REGEXP_COMPLEMENT => fixedArgs [.regExp] .regExp
  | .REGEXP_RANGE => fixedArgs [.string, .string] .regExp
  | .REGEXP_CONCAT | .REGEXP_INTER | .REGEXP_UNION => sameArgs .regExp .regExp
  | .SEQ_UNIT => fun
    | [t] => if (TypeNode.sequence t).valid then some (.sequence t) else none
    | _ => none
  | .SEQ_NTH => fun
    | [.sequence t, .integer] => if t.valid then some t else none
    | _ => none
  | .SET_SINGLETON => fun
    | [t] => if (TypeNode.set t).valid then some (.set t) else none
    | _ => none
  | .SET_UNION | .SET_INTER | .SET_MINUS => fun
    | [t@(.set _), u] => if t == u then some t else none
    | _ => none
  | .SET_SUBSET => fun
    | [t@(.set _), u] => if t == u then some .boolean else none
    | _ => none
  | .SET_MEMBER => fun
    | [t, .set u] => if t == u then some .boolean else none
    | _ => none
  | .SET_INSERT => fun
    | [t, s@(.set u)] => if t == u && s.valid then some s else none
    | _ => none
  | .SET_CHOOSE => fun
    | [s@(.set t)] => if s.valid then some t else none
    | _ => none
  | .SET_IS_EMPTY | .SET_IS_SINGLETON => fun
    | [s@(.set _)] => if s.valid then some .boolean else none
    | _ => none
  | .SELECT => fun
    | [.array i e, j] => if i == j then some e else none
    | _ => none
  | .STORE => fun
    | [t@(.array i e), j, v] => if i == j && e == v then some t else none
    | _ => none
  | .TUPLE_UNIT => fixedArgs [] .unitTuple
  | .TUPLE => fun
    | [h, r] => if (TypeNode.tuple h r).valid then some (.tuple h r) else none
    | _ => none
  | _ => fun _ => none

/-- Select and update share the same bounds check. -/
def tupleField (t : TypeNode) (i : Int) : Option TypeNode := do
  guard (0 ≤ i && t.valid)
  let fields ← t.tupleFields?
  fields[i.toNat]?

def checkIndexed : Kind → List Int → List TypeNode → Option TypeNode
  | .REGEXP_REPEAT, [i], [.regExp] => if 0 ≤ i then some .regExp else none
  | .REGEXP_LOOP, [i, j], [.regExp] => if 0 ≤ i ∧ 0 ≤ j then some .regExp else none
  | .BITVECTOR_EXTRACT, [hi, lo], [.bitVector w] =>
    if 0 ≤ lo ∧ lo ≤ hi ∧ hi < w then some (.bitVector (hi + 1 - lo)) else none
  | .BITVECTOR_REPEAT, [i], [.bitVector w] =>
    if 1 ≤ i ∧ 0 ≤ w then some (.bitVector (i * w)) else none
  | .BITVECTOR_ZERO_EXTEND, [i], [.bitVector w]
  | .BITVECTOR_SIGN_EXTEND, [i], [.bitVector w] =>
    if 0 ≤ i ∧ 0 ≤ w then some (.bitVector (i + w)) else none
  | .BITVECTOR_ROTATE_LEFT, [i], [.bitVector w]
  | .BITVECTOR_ROTATE_RIGHT, [i], [.bitVector w] =>
    if 0 ≤ i then some (.bitVector w) else none
  | .INT_TO_BITVECTOR, [i], [.integer] => if 0 ≤ i then some (.bitVector i) else none
  | .TUPLE_SELECT, [i], [t] => tupleField t i
  | .TUPLE_UPDATE, [i], [t, u] => if tupleField t i == some u then some t else none
  | _, _, _ => none

/-- Intermediate results for a bottom-up check. A binder list or a skolem
that can only occur in operator position is not itself a well-typed term.
Some operators also need the precise shape of a typed child. -/
inductive Checked where
  | invalid
  | term (t : TypeNode)
  | symbol (t : TypeNode)
  | bound (t : TypeNode)
  | binder (ts : List TypeNode)
  | universal (ts : List TypeNode)
  | numeral (i : Int)
  | reConcat (n : Nat)
  | skolemFn (arg res : TypeNode)
  deriving Inhabited

namespace Checked

def type? : Checked → Option TypeNode
  | .term t | .bound t | .symbol t => some t
  | .universal _ => some .boolean
  | .numeral _ => some .integer
  | .reConcat _ => some .regExp
  | _ => none

def ofType : Option TypeNode → Checked
  | some t => .term t
  | none => .invalid

def bound? : Checked → Option TypeNode
  | .bound t => some t
  | _ => none

/-- Skolems with type-dependent results use the checked cache arguments.
In particular, function skolems must subsequently be applied. -/
def skolemArgs : SkolemId → List TypeNode → Checked
  | .PURIFY, [t] => .term t
  | .INT_DIV_BY_ZERO, [] | .MOD_BY_ZERO, [] => .skolemFn .integer .integer
  | .DIV_BY_ZERO, [] => .skolemFn .real .real
  | .STRINGS_STOI_NON_DIGIT, [.string] => .term .integer
  | .STRINGS_STOI_RESULT, [.string] | .STRINGS_ITOS_RESULT, [.integer] =>
    .skolemFn .integer .integer
  | .STRINGS_NUM_OCCUR, [.string, .string] | .STRINGS_NUM_OCCUR_RE, [.string, .regExp]
  | .STRINGS_DEQ_DIFF, [.string, .string] => .term .integer
  | .STRINGS_NUM_OCCUR, [.sequence t, .sequence u]
  | .STRINGS_DEQ_DIFF, [.sequence t, .sequence u] =>
    if t == u then .term .integer else .invalid
  | .STRINGS_OCCUR_INDEX, [.string, .string] | .STRINGS_OCCUR_INDEX_RE, [.string, .regExp] =>
    .skolemFn .integer .integer
  | .STRINGS_OCCUR_INDEX, [.sequence t, .sequence u] =>
    if t == u then .skolemFn .integer .integer else .invalid
  | .STRINGS_REPLACE_ALL_RESULT, [.string, .string, .string]
  | .STRINGS_REPLACE_RE_ALL_RESULT, [.string, .regExp, .string] => .skolemFn .integer .string
  | .STRINGS_REPLACE_ALL_RESULT, [.sequence t, .sequence u, .sequence v] =>
    if t == u && t == v then .skolemFn .integer (.sequence t) else .invalid
  | .SETS_DEQ_DIFF, [.set t, .set u] => if t == u then .term t else .invalid
  | .ARRAY_DEQ_DIFF, [.array i t, .array j u] =>
    if i == j && t == u then .term i else .invalid
  | _, _ => .invalid

def skolem : SkolemId → List Checked → Checked
  | .QUANTIFIERS_SKOLEMIZE, [.universal ts, .numeral i] =>
    if 0 ≤ i then ofType ts[i.toNat]? else .invalid
  | .RE_UNFOLD_POS_COMPONENT, [x, .reConcat n, .numeral i] =>
    if x.type? == some .string && 0 ≤ i && i.toNat < n then .term .string else .invalid
  | id, cs =>
    match cs.mapM type? with
    | some ts => skolemArgs id ts
    | none => .invalid

def app : Kind → List Checked → Checked
  | .BOUND_VAR_LIST, cs =>
    match cs.mapM bound? with
    | some ts => .binder ts
    | none => .invalid
  | .FORALL, [.binder ts@(_ :: _), b] | .FORALL, [.binder ts@(_ :: _), b, _] =>
    if b.type? == some .boolean then .universal ts else .invalid
  | .EXISTS, [.binder (_ :: _), b] | .EXISTS, [.binder (_ :: _), b, _] =>
    if b.type? == some .boolean then .term .boolean else .invalid
  | k, cs =>
    match cs.mapM type? with
    | none => .invalid
    | some ts =>
      match checkKind k ts with
      | none => .invalid
      | some t => if k == .REGEXP_CONCAT && t == .regExp then .reConcat ts.length else .term t

def indexed (k : Kind) (is : Array Int) (cs : List Checked) : Checked :=
  ofType ((cs.mapM type?).bind (checkIndexed k is.toList))

def applyArgs : TypeNode → List TypeNode → Option TypeNode
  | t, [] => some t
  | .function a r, t :: ts => if a == t then applyArgs r ts else none
  | _, _ => none

def applySymbol : Checked → List TypeNode → Checked
  | .symbol f, ts@(_ :: _) | .bound f, ts@(_ :: _) => ofType (applyArgs f ts)
  | .skolemFn a r, [t] => if a == t then .term r else .invalid
  | _, _ => .invalid

end Checked
end Node
end Telos
