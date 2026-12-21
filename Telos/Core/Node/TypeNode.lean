import Std.Data.HashSet
import Telos.Core.Node.Kind

/-!
# Types

cvc5 represents types as `TypeNode`s, which are nodes of type kinds
(`BOOLEAN_TYPE`, `BITVECTOR_TYPE`, `FUNCTION_TYPE`, `SORT_TYPE`, …). Here they are a
separate inductive with one constructor per type kind, so a type cannot be confused
with a term. The constructors cover the types that Logos gives a semantics to.
Parametric datatypes need no constructor: Logos's parser instantiates them, and
each instance is a datatype of its own (named `.par_k_D`).

Datatypes mirror Logos's `Term.DatatypeType` exactly: a datatype is its name and
the whole block of (mutually recursive) datatypes it was declared in, each a list
of constructors, each a list of field types, in which the block's own datatypes
are `typeRef`s. Constructors and selectors have no names here, as in Logos;
their names are only for printing (`DtNames`, `Telos/Core/Node/Print.lean`).

A sort stores the result of its native validity check. Each datatype in a
mutually recursive block shares the block's checked names. CPC translation
and SMT validation remain separate operations in `TypeToEo`.
-/

namespace Telos

/-- The prefix `@` is reserved for internal datatypes, including tuples. -/
def DtDecl.userName (s : String) : Bool :=
  s.front? != some '@'

/-- A field can refer to any name in the block, but a witness may only
use names from the already checked suffix. -/
def DtDecl.checkCons (s : String) (fields productive : Std.HashSet String → Bool)
    (suffix : Std.HashSet String → Option (Std.HashSet String)) (full : Std.HashSet String) :
    Option (Std.HashSet String) := do
  let known ← suffix full
  guard (DtDecl.userName s && !known.contains s && fields full && productive known)
  return known.insert s

mutual

inductive TypeNode where
  | boolean
  | integer
  | real
  /-- `String`, which is `(Seq Char)` in Logos. -/
  | string
  | regExp
  /-- Bit-vectors of width `width`. The width is an `Int`, as in Logos's
  `(BitVec w)`; a negative width is rejected by `Node.WellTyped`. -/
  | bitVector (width : Int)
  | array (index : TypeNode) (elem : TypeNode)
  | sequence (elem : TypeNode)
  | set (elem : TypeNode)
  /-- A function type `(-> arg range)`. As in Logos and Eunoia, `(-> A B C)` is
  curried to `(-> A (-> B C))`; `mkFunctionType` and `getArgTypes` give cvc5's
  flat view (`FUNCTION_TYPE` with children `A B C`). -/
  | function (arg : TypeNode) (range : TypeNode)
  /-- An uninterpreted sort (cvc5 `SORT_TYPE`). Logos numbers uninterpreted sorts
  (`Term.USort`), so the sort is identified by that number. -/
  | sort (id : Nat)
  /-- The datatype `name` of the block `decl` (cvc5 `DATATYPE_TYPE`; Logos's
  `Term.DatatypeType`). -/
  | datatype (name : String) (decl : DtDecl)
  /-- Inside a block, a reference to one of its datatypes (Logos's
  `Term.DatatypeTypeRef`). -/
  | typeRef (name : String)
  /-- The tuple type with no fields (Logos's `UnitTuple`). -/
  | unitTuple
  /-- The tuple type with first field `head` and the fields of the tuple type
  `rest` after it, as Eunoia writes `(Tuple T₁ … Tₙ)`: `(Tuple T₁ (Tuple T₂ …
  UnitTuple))` (Logos's `Tuple`, a `:right-assoc-nil` type constructor). -/
  | tuple (head : TypeNode) (rest : TypeNode)
with
  /-- Function and regular language sorts are only legal at the outer level
  of a type or in a function's range. -/
  @[computed_field] componentKind : TypeNode → Bool
    | .function .. | .regExp => false
    | _ => true
  @[computed_field] isTuple : TypeNode → Bool
    | .unitTuple | .tuple .. => true
    | _ => false
  @[computed_field] valid : TypeNode → Bool
    | .boolean | .integer | .real | .string | .regExp | .unitTuple | .sort _ => true
    | .typeRef _ => false
    | .bitVector w => 0 ≤ w
    | .array i e => i.componentKind && i.valid && e.componentKind && e.valid
    | .sequence e | .set e => e.componentKind && e.valid
    | .function a r => a.componentKind && a.valid && r.valid
    | .tuple h r => h.componentKind && h.valid && r.isTuple && r.valid
    | .datatype s d =>
      DtDecl.userName s && d.checkedNames.get.any (·.contains s)

/-- A block of datatypes, by name (Logos's `DatatypeDecl`). -/
inductive DtDecl where
  | nil
  | cons (name : String) (dt : Dt) (rest : DtDecl)
with
  /-- Delay the traversal to avoid keeping a set for every suffix. -/
  @[computed_field] collectNames : DtDecl → Unit → Std.HashSet String
    | .nil => fun _ => {}
    | .cons s _ ds => fun _ => (ds.collectNames ()).insert s
  @[computed_field] checkNames : DtDecl → Std.HashSet String → Option (Std.HashSet String)
    | .nil => fun _ => some {}
    | .cons s d rest => DtDecl.checkCons s d.checkFields d.productive rest.checkNames
  /-- Force the check once for the whole block when constructing its first sort. -/
  @[computed_field] checkedNames : DtDecl → Thunk (Option (Std.HashSet String))
    | .nil => .pure (some {})
    | .cons s d rest => Thunk.mk fun _ =>
      DtDecl.checkCons s d.checkFields d.productive rest.checkNames ((rest.collectNames ()).insert s)

/-- The constructors of a datatype (Logos's `Datatype`). -/
inductive Dt where
  | null
  | sum (c : DtCons) (rest : Dt)
with
  /-- A constructor supplies a witness if each recursive field already has one. -/
  @[computed_field] productive : Dt → Std.HashSet String → Bool
    | .null => fun _ => false
    | .sum c rest => fun known => c.productive known || rest.productive known
  @[computed_field] checkFields : Dt → Std.HashSet String → Bool
    | .null => fun _ => true
    | .sum c rest => fun full => c.checkFields full && rest.checkFields full

/-- The field types of a constructor (Logos's `DatatypeCons`). -/
inductive DtCons where
  | unit
  | cons (field : TypeNode) (rest : DtCons)
with
  @[computed_field] productive : DtCons → Std.HashSet String → Bool
    | .unit => fun _ => true
    | .cons t rest => fun known =>
      (match t with
       | .typeRef s => known.contains s
       | _ => true) && rest.productive known
  @[computed_field] checkFields : DtCons → Std.HashSet String → Bool
    | .unit => fun _ => true
    | .cons t rest => fun full =>
      (match t with
       | .typeRef s => DtDecl.userName s && full.contains s
       | _ => t.componentKind && t.valid) && rest.checkFields full

end

deriving instance DecidableEq, Repr, Inhabited, Hashable, Ord for TypeNode, DtDecl, Dt, DtCons

namespace DtDecl

def names (d : DtDecl) : Std.HashSet String := d.collectNames ()

theorem checkedNames_eq (d : DtDecl) : d.checkedNames.get = d.checkNames d.names := by
  cases d <;> rfl

/-- The datatype of this name. -/
def lookup? : DtDecl → String → Option Dt
  | .nil, _ => none
  | .cons n d rest, s => if n == s then some d else rest.lookup? s

end DtDecl

namespace Dt

def toList : Dt → List DtCons
  | .null => []
  | .sum c rest => c :: rest.toList

def numConstructors (d : Dt) : Nat := d.toList.length

end Dt

def DtCons.toList : DtCons → List TypeNode
  | .unit => []
  | .cons f rest => f :: rest.toList

namespace TypeNode

def isBoolean : TypeNode → Bool
  | .boolean => true
  | _ => false

def isBitVector : TypeNode → Bool
  | .bitVector _ => true
  | _ => false

def isFunction : TypeNode → Bool
  | .function _ _ => true
  | _ => false

/-- cvc5's `NodeManager::mkFunctionType(args, range)`. -/
def mkFunctionType (args : List TypeNode) (range : TypeNode) : TypeNode :=
  args.foldr .function range

/-- cvc5's `getArgTypes`: the argument types of a (curried) function type. -/
def getArgTypes : TypeNode → List TypeNode
  | .function a r => a :: r.getArgTypes
  | _ => []

/-- cvc5's `getRangeType`. -/
def getRangeType : TypeNode → TypeNode
  | .function _ r => r.getRangeType
  | t => t

def isDatatype : TypeNode → Bool
  | .datatype .. => true
  | _ => false

/-- The field types of a tuple type. -/
def tupleFields? : TypeNode → Option (List TypeNode)
  | .unitTuple => some []
  | .tuple h rest => (h :: ·) <$> rest.tupleFields?
  | _ => none

/-- The tuple type with these fields. -/
def mkTuple (fields : List TypeNode) : TypeNode := fields.foldr .tuple .unitTuple

/-- The constructors of a datatype type. -/
def dtConstructors? : TypeNode → Option (List DtCons)
  | .datatype s decl => (decl.lookup? s).map Dt.toList
  | _ => none

/-- A field type of a constructor of the datatype block `decl`, with a reference
to one of the block's datatypes resolved to that datatype. -/
def resolveIn (decl : DtDecl) : TypeNode → TypeNode
  | .typeRef r => .datatype r decl
  | T => T

/-- The field types of constructor `i` of a datatype type, resolved. -/
def dtFields? (T : TypeNode) (i : Nat) : Option (List TypeNode) := do
  let .datatype _ decl := T | none
  let c ← (← T.dtConstructors?)[i]?
  return c.toList.map (resolveIn decl)

/-- Constructor fields in application order. Tuple sorts have one
implicit constructor, indexed by zero. -/
def constructorFields? (T : TypeNode) (i : Nat) : Option (List TypeNode) :=
  if T.isTuple then
    if i == 0 then T.tupleFields? else none
  else T.dtFields? i

end TypeNode

end Telos

namespace Telos

/-- cvc5's `Theory::theoryOf(TypeNode)`: the theory that owns a type. -/
def TypeNode.theoryId : TypeNode → TheoryId
  | .boolean => .THEORY_BOOL
  | .integer | .real => .THEORY_ARITH
  | .bitVector _ => .THEORY_BV
  | .string | .regExp | .sequence _ => .THEORY_STRINGS
  | .array _ _ => .THEORY_ARRAYS
  | .set _ => .THEORY_SETS
  | .function _ _ | .sort _ => .THEORY_UF
  | .datatype .. | .typeRef _ | .unitTuple | .tuple .. => .THEORY_DATATYPES

end Telos
