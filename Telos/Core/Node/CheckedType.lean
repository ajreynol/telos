import Std.Data.HashSet
import Telos.Core.Node.NodeEq

/-!
# Checked types on nodes

Validate a declared sort and check operator arguments directly on Telos
data. A strategy may assume well-typed input when asking for a type hint.
Here a successful check must establish the type without that assumption.
`CheckedTypeSound` proves agreement with the specification.
-/

namespace Telos

/-- The prefix `@` is reserved for internal datatypes, including tuples. -/
def DtDecl.userName (s : String) : Bool :=
  match s.toList with
  | [] => true
  | c :: _ => c != '@'

def DtDecl.names : DtDecl → Std.HashSet String
  | .nil => {}
  | .cons s _ ds => ds.names.insert s

/-- A constructor can supply a witness if each recursive field already
has one. Other fields are checked separately as component sorts. -/
def DtCons.productive (known : Std.HashSet String) : DtCons → Bool
  | .unit => true
  | .cons (.typeRef s) rest => known.contains s && rest.productive known
  | .cons _ rest => rest.productive known

def Dt.productive (known : Std.HashSet String) : Dt → Bool
  | .null => false
  | .sum c rest => c.productive known || rest.productive known

/-- Function and regular language sorts are only legal at the outer level
of a type or in a function's range. -/
def TypeNode.componentKind : TypeNode → Bool
  | .function .. | .regExp => false
  | _ => true

def TypeNode.isTuple : TypeNode → Bool
  | .unitTuple | .tuple .. => true
  | _ => false

mutual

def TypeNode.valid : TypeNode → Bool
  | .boolean | .integer | .real | .string | .regExp | .unitTuple | .sort _ => true
  | .typeRef _ => false
  | .bitVector w => 0 ≤ w
  | .array i e => i.componentKind && i.valid && e.componentKind && e.valid
  | .sequence e | .set e => e.componentKind && e.valid
  | .function a r => a.componentKind && a.valid && r.valid
  | .tuple h r => h.componentKind && h.valid && r.isTuple && r.valid
  | .datatype s d =>
    DtDecl.userName s && (d.checkNames d.names).any (·.contains s)

/-- Declarations are ordered by the reader. A field can refer to any name
in the block, but a witness may only use names from the checked suffix. -/
def DtDecl.checkNames (full : Std.HashSet String) : DtDecl → Option (Std.HashSet String)
  | .nil => some {}
  | .cons s d rest => do
    let known ← rest.checkNames full
    guard (DtDecl.userName s && !known.contains s && d.checkFields full && d.productive known)
    return known.insert s

def Dt.checkFields (full : Std.HashSet String) : Dt → Bool
  | .null => true
  | .sum c rest => c.checkFields full && rest.checkFields full

def DtCons.checkFields (full : Std.HashSet String) : DtCons → Bool
  | .unit => true
  | .cons t rest =>
    (match t with
     | .typeRef s => DtDecl.userName s && full.contains s
     | _ => t.componentKind && t.valid) && rest.checkFields full

end

/-- Checks frequently compare the very same declared sort on two operands. -/
private def TypeNode.decEqPtr (a b : TypeNode) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

@[csimp] private theorem TypeNode.decEqPtr_eq : @instDecidableEqTypeNode = @TypeNode.decEqPtr :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

namespace Node

private abbrev ValidOf (t : TypeNode) := { b : Bool // b = t.valid }
private instance (t : TypeNode) : Inhabited (ValidOf t) := ⟨⟨t.valid, rfl⟩⟩

private partial def readValid (t : TypeNode) : StateM (PtrMemo TypeNode.valid) (ValidOf t) :=
  PtrMemo.memo id (fun s g => g s) t
    (TypeNode.decEqPtr · t) fun _ => do
      match h : t with
      | .array i e =>
        let ⟨a, ha⟩ ← readValid i
        let ⟨b, hb⟩ ← readValid e
        return ⟨i.componentKind && a && e.componentKind && b, by rw [h, TypeNode.valid, ha, hb]⟩
      | .function a r =>
        let ⟨x, hx⟩ ← readValid a
        let ⟨y, hy⟩ ← readValid r
        return ⟨a.componentKind && x && y, by rw [h, TypeNode.valid, hx, hy]⟩
      | .tuple a r =>
        let ⟨x, hx⟩ ← readValid a
        let ⟨y, hy⟩ ← readValid r
        return ⟨a.componentKind && x && r.isTuple && y, by rw [h, TypeNode.valid, hx, hy]⟩
      | .sequence e | .set e =>
        let ⟨b, hb⟩ ← readValid e
        return ⟨e.componentKind && b, by rw [h, TypeNode.valid, hb]⟩
      | _ => return ⟨t.valid, rfl⟩

/-- Sorts in implicit list terminators can share subtrees, just like the
sorts of declared symbols. Use the same traversal for both. -/
private def validShared (t : TypeNode) : ValidOf t :=
  if t matches .array .. | .function .. | .tuple .. | .sequence .. | .set .. then
    (readValid t).run' {}
  else ⟨t.valid, rfl⟩

private def validSort (t : TypeNode) : Bool := (validShared t).1

@[csimp] private theorem valid_csimp : @TypeNode.valid = @validSort :=
  funext fun t => (validShared t).property.symm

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

def constant : Const → Checked
  | .boolean _ => .term .boolean
  | .integer i => .numeral i
  | .rational _ => .term .real
  | .string xs => if xs.all (· ≤ 0x2ffff) then .term .string else .invalid
  | .bitVector w v =>
    if 0 ≤ w ∧ 0 ≤ v ∧ v < (2 : Int) ^ w.toNat then .term (.bitVector w) else .invalid
  | .emptySet t => if t.set.valid then .term t.set else .invalid
  | .emptySeq t => if t.sequence.valid then .term t.sequence else .invalid
  | .dtCons t@(.datatype ..) i => if t.valid && t.dtFields? i == some [] then .term t else .invalid
  | _ => .invalid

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

/-- An operator carries its own declaration. The symbol need not be a
well-typed term on its own (e.g., a non-nullary constructor). -/
def datatypeApp : Kind → Node → List TypeNode → Checked
  | .APPLY_CONSTRUCTOR, .const (.dtCons t@(.datatype ..) i), ts =>
    if t.valid && t.dtFields? i == some ts then .term t else .invalid
  | .APPLY_TESTER, .const (.dtCons t@(.datatype ..) i), [u] =>
    if t == u && t.valid && (t.dtFields? i).isSome then .term .boolean else .invalid
  | .APPLY_SELECTOR, .const (.dtSel t@(.datatype ..) i j), [u] =>
    if t == u && t.valid then ofType ((t.dtFields? i).bind (·[j]?)) else .invalid
  | .APPLY_UPDATER, .const (.dtSel t@(.datatype ..) i j), [u, v] =>
    if t == u && t.valid && (t.dtFields? i).bind (·[j]?) == some v then .term t else .invalid
  | _, _, _ => .invalid

def termApp (k : Kind) (f : Node) (op : Checked) (cs : List Checked) : Checked :=
  match cs.mapM type? with
  | none => .invalid
  | some ts => if k == .APPLY_UF then applySymbol op ts else datatypeApp k f ts

end Checked

def checkType : Node → Checked
  | .const c => .constant c
  | .var _ t => if t.valid then .symbol t else .invalid
  | .boundVar _ t => if t.valid then .bound t else .invalid
  | .skolem id cs => .skolem id (cs.attach.toList.map fun ⟨c, _⟩ => checkType c)
  | .app (.kind k) cs => .app k (cs.attach.toList.map fun ⟨c, _⟩ => checkType c)
  | .app (.indexed k is) cs => .indexed k is (cs.attach.toList.map fun ⟨c, _⟩ => checkType c)
  | .app (.node k f) cs => .termApp k f (checkType f) (cs.attach.toList.map fun ⟨c, _⟩ => checkType c)

/-- Reuse the result for each shared subterm and each declared sort across
the formulas in a batch. The cache carries only native checks. -/
structure CheckCache where
  nodes : PtrMemo checkType := {}
  sorts : PtrMemo TypeNode.valid := {}

instance : Subsingleton CheckCache :=
  ⟨fun ⟨a, b⟩ ⟨c, d⟩ => by rw [Subsingleton.elim a c, Subsingleton.elim b d]⟩

private abbrev CheckM := StateM CheckCache
private abbrev CheckedOf (t : Node) := { c : Checked // c = t.checkType }
private abbrev CheckedList (ns : List Node) (acc : List Checked) :=
  { cs : List Checked // cs = acc.reverse ++ ns.map checkType }

private instance (n : Node) : Inhabited (CheckedOf n) := ⟨⟨n.checkType, rfl⟩⟩
private instance (ns : List Node) (acc : List Checked) : Inhabited (CheckedList ns acc) :=
  ⟨⟨acc.reverse ++ ns.map checkType, rfl⟩⟩

private def checkSort (t : TypeNode) : CheckM (ValidOf t) := fun state =>
  let (r, sorts) := (readValid t).run state.sorts
  (r, { state with sorts })

mutual

private partial def checkTypeM (n : Node) : CheckM (CheckedOf n) :=
  PtrMemo.memo (·.nodes) (fun s g => { s with nodes := g s.nodes }) n (Node.same n) fun _ => do
    match h : n with
    | .var _ t =>
      let ⟨b, hb⟩ ← checkSort t
      return ⟨if b then .symbol t else .invalid, by rw [h, checkType, hb]⟩
    | .boundVar _ t =>
      let ⟨b, hb⟩ ← checkSort t
      return ⟨if b then .bound t else .invalid, by rw [h, checkType, hb]⟩
    | .skolem id cs =>
      let ⟨xs, hx⟩ ← checkChildrenM cs.toList []
      return ⟨.skolem id xs, by simp [h, hx, checkType]⟩
    | .app (.kind k) cs =>
      let ⟨xs, hx⟩ ← checkChildrenM cs.toList []
      return ⟨.app k xs, by simp [h, hx, checkType]⟩
    | .app (.indexed k is) cs =>
      let ⟨xs, hx⟩ ← checkChildrenM cs.toList []
      return ⟨.indexed k is xs, by simp [h, hx, checkType]⟩
    | .app (.node k f) cs =>
      let ⟨xs, hx⟩ ← checkChildrenM cs.toList []
      if hk : k = .APPLY_UF then
        let ⟨op, ho⟩ ← checkTypeM f
        return ⟨.termApp k f op xs, by simp [h, ho, hx, checkType]⟩
      else
        return ⟨.termApp k f .invalid xs, by simp [h, hx, checkType, Checked.termApp, hk]⟩
    | .const _ => return ⟨n.checkType, rfl⟩

-- Tail call even for very wide applications.
private partial def checkChildrenM : (ns : List Node) → (acc : List Checked) →
    CheckM (CheckedList ns acc)
  | [], acc => pure ⟨acc.reverse, by simp⟩
  | n :: ns, acc => do
    let ⟨c, hc⟩ ← checkTypeM n
    cast (by simp [CheckedList, hc]) (checkChildrenM ns (c :: acc))

end

def readChecked (n : Node) : StateM CheckCache { c // c = n.checkType } := checkTypeM n

private def queryChecked (n : Node) : CheckedOf n :=
  if n matches .const _ then ⟨n.checkType, rfl⟩ else (checkTypeM n).run' {}

private def checkShared (n : Node) : Checked := (queryChecked n).1

@[csimp] theorem checkType_csimp : @checkType = @checkShared :=
  funext fun n => (queryChecked n).property.symm

/-- Return a checked Telos sort. Unsupported or malformed nodes fail closed. -/
def checkedType (t : Node) : Option TypeNode := t.checkType.type?

/-- The explicit sort must also be legal as a variable declaration. -/
def typedAs (n : Node) (t : TypeNode) : Bool := n.checkedType == some t && t.valid

/-- Two successful checks with the same sort. A pair of failures is
never a certificate that the two terms are interchangeable. -/
def sameCheckedType (n m : Node) : Bool :=
  n.checkedType.any fun t => m.checkedType == some t

def checkedBool (t : Node) : Bool := t.checkedType == some .boolean

def checkedWidth (n : Node) : Option Nat :=
  match n.checkedType with
  | some (.bitVector w) => some w.toNat
  | _ => none

/-- Share a single traversal across all the operands checked by a rule. -/
private def checkAllM (p : Option TypeNode → Bool) :
    (ns : List Node) → CheckM { b // b = ns.all (fun n => p n.checkedType) }
  | [] => pure ⟨true, rfl⟩
  | n :: ns => do
    let ⟨c, hc⟩ ← checkTypeM n
    if h : p c.type? then
      cast (by simp [checkedType, ← hc, h]) (checkAllM p ns)
    else
      return ⟨false, by simp [checkedType, ← hc, h]⟩

def allCheckedAs (t : TypeNode) (ns : List Node) : Bool :=
  ((checkAllM (· == some t) ns).run' {}).1

theorem allCheckedAs_eq (t : TypeNode) (ns : List Node) :
    allCheckedAs t ns = ns.all (fun n => n.checkedType == some t) :=
  ((checkAllM (· == some t) ns).run' {}).2

def allCheckedBool (ns : List Node) : Bool := allCheckedAs .boolean ns

theorem allCheckedBool_eq (ns : List Node) : allCheckedBool ns = ns.all checkedBool :=
  allCheckedAs_eq .boolean ns

def allChecked (ns : List Node) : Bool := ((checkAllM Option.isSome ns).run' {}).1

theorem allChecked_eq (ns : List Node) : allChecked ns = ns.all (·.checkedType.isSome) :=
  ((checkAllM Option.isSome ns).run' {}).2

end Node
end Telos
