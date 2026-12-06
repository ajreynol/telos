import Telos.Core.Node.Kind
import Cpc.SmtTranslate
import Cpc.SmtTyping
import Std.Data.HashMap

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

A type keeps its CPC term (`eo`): a computed field, built with the type from
those of its parts, so that translating a datatype does not rebuild the term of
its whole block at each use. It is what `TypeNode.toEo` computes (`@[csimp]`,
`Telos/Core/Node/TypeToEo.lean`).
-/

namespace Telos

open Smtm SmtEval

/-- The translated type and its checks as a variable type and as a component
of a larger type. Logos allows additional types at the outermost position. -/
structure SortTyping where
  type : SmtType
  inhabited : Bool
  component : Bool
  wellFormed : Bool

namespace SortTyping

def atomic (T : SmtType) : SortTyping :=
  ⟨T, __smtx_inhabited_type T, __smtx_type_wf_component T, __smtx_type_wf T⟩

def invalid : SortTyping := ⟨.None, false, false, false⟩

def container (wrap : SmtType → SmtType) (e : SortTyping) : SortTyping :=
  if e.type = .None then invalid else ⟨wrap e.type, true, e.component, e.component⟩

def map (i e : SortTyping) : SortTyping :=
  if i.type = .None || e.type = .None then invalid
  else ⟨.Map i.type e.type, e.inhabited, i.component && e.component, i.component && e.component⟩

def function (a r : SortTyping) : SortTyping :=
  if a.type = .None || r.type = .None then invalid
  else ⟨.FunType a.type r.type, true, false, a.component && r.wellFormed⟩

end SortTyping

/-- The datatype names and their inhabitation in an instantiated block. -/
abbrev DatatypeNames := Std.HashMap native_String Bool

/-- A translated part of a declaration, with its field checks and inhabitation
parameterized by the resolution of recursive references. -/
structure DatatypeLayout (α : Type) where
  smt : α
  check : DatatypeNames → Bool
  inhabited : DatatypeNames → Bool

structure DatatypeBlock where
  smt : SmtDatatypeDecl
  names : DatatypeNames
  check : DatatypeNames → Bool
  valid : Thunk Bool

def DatatypeBlock.cons (name : native_String) (dt : DatatypeLayout SmtDatatype) (rest : DatatypeBlock) :
    DatatypeBlock :=
  -- Logos's inhabitation of a declaration resolves its references in the
  -- suffix after that declaration. Compute it once, from that suffix.
  let smt := SmtDatatypeDecl.cons name dt.smt rest.smt
  let names := rest.names.insert name (dt.inhabited rest.names)
  let check (full : DatatypeNames) :=
    dt.check full && (full[name]?.getD false) && rest.check full && !rest.names.contains name
  ⟨smt, names, check, Thunk.mk fun _ => check names⟩

def SortTyping.datatype (s : native_String) (block : DatatypeBlock) : SortTyping :=
  if __eo_to_smt_reserved_datatype_name s then .invalid
  else
    let name := block.names[s]?
    let valid := block.valid.get && name.isSome
    ⟨.Datatype s block.smt, name.getD false, valid, valid⟩

def DatatypeLayout.field (f : SortTyping) (rest : DatatypeLayout SmtDatatypeCons) :
    DatatypeLayout SmtDatatypeCons :=
  match f.type with
  | .TypeRef s => ⟨.cons f.type rest.smt,
      fun full => full.contains s && rest.check full,
      fun suffix => suffix[s]?.getD false && rest.inhabited suffix⟩
  | _ => ⟨.cons f.type rest.smt,
      fun full => f.component && rest.check full,
      fun suffix => f.inhabited && rest.inhabited suffix⟩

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
  /-- The CPC term of the type (`TypeNode.toEo`), computed when the type is built. -/
  @[computed_field] eo : TypeNode → Eo.Term
    | .boolean => Eo.Term.Bool
    | .integer => Eo.Term.UOp Eo.UserOp.Int
    | .real => Eo.Term.UOp Eo.UserOp.Real
    | .string => Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) (Eo.Term.UOp Eo.UserOp.Char)
    | .regExp => Eo.Term.UOp Eo.UserOp.RegLan
    | .bitVector w => Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.BitVec) (Eo.Term.Numeral w)
    | .array i e =>
      Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Array) i.eo) e.eo
    | .sequence e => Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Seq) e.eo
    | .set e => Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Set) e.eo
    | .function a r => Eo.Term.Apply (Eo.Term.Apply Eo.Term.FunType a.eo) r.eo
    | .sort id => Eo.Term.USort id
    | .datatype s d => Eo.Term.DatatypeType (SmtEval.native_string_lit s) d.eo
    | .typeRef s => Eo.Term.DatatypeTypeRef (SmtEval.native_string_lit s)
    | .unitTuple => Eo.Term.UOp Eo.UserOp.UnitTuple
    | .tuple h rest =>
      Eo.Term.Apply (Eo.Term.Apply (Eo.Term.UOp Eo.UserOp.Tuple) h.eo) rest.eo
  /-- Translation and validation shared by all variables of a type. -/
  @[computed_field] sortTyping : TypeNode → Thunk SortTyping
    | .boolean => .pure (.atomic .Bool)
    | .integer => .pure (.atomic .Int)
    | .real => .pure (.atomic .Real)
    | .string => .pure (.atomic (.Seq .Char))
    | .regExp => .pure (.atomic .RegLan)
    | .bitVector w => .pure (.atomic (__eo_to_smt_type (.Apply (.UOp .BitVec) (.Numeral w))))
    | .array i e => Thunk.mk fun _ => .map i.sortTyping.get e.sortTyping.get
    | .sequence e => Thunk.mk fun _ => .container .Seq e.sortTyping.get
    | .set e => Thunk.mk fun _ => .container .Set e.sortTyping.get
    | .function a r => Thunk.mk fun _ => .function a.sortTyping.get r.sortTyping.get
    | .sort id => .pure (.atomic (.USort id))
    | .datatype s d => Thunk.mk fun _ => .datatype (native_string_lit s) d.smtLayout.get
    | .typeRef s => .pure (.atomic (__eo_to_smt_type (.DatatypeTypeRef (native_string_lit s))))
    | .unitTuple => .pure (.atomic (__eo_to_smt_type (.UOp .UnitTuple)))
    | .tuple h r => Thunk.mk fun _ =>
      let T := __eo_to_smt_type_tuple h.sortTyping.get.type r.sortTyping.get.type
      .atomic (if __smtx_type_wf T then T else .None)

/-- A block of datatypes, by name (Logos's `DatatypeDecl`). -/
inductive DtDecl where
  | nil
  | cons (name : String) (dt : Dt) (rest : DtDecl)
with
  /-- The CPC declaration (`DtDecl.toEo`), computed when the block is built. -/
  @[computed_field] eo : DtDecl → Eo.DatatypeDecl
    | .nil => .nil
    | .cons s d rest => .cons (SmtEval.native_string_lit s) d.eo rest.eo
  /-- Check each field through its shared type and resolve references in the
  entire instantiated declaration. -/
  @[computed_field] smtLayout : DtDecl → Thunk DatatypeBlock
    | .nil => .pure ⟨.nil, {}, fun _ => true, .pure true⟩
    | .cons s d rest => Thunk.mk fun _ =>
      .cons (native_string_lit s) d.smtLayout.get rest.smtLayout.get

/-- The constructors of a datatype (Logos's `Datatype`). -/
inductive Dt where
  | null
  | sum (c : DtCons) (rest : Dt)
with
  /-- The CPC datatype (`Dt.toEo`), computed when it is built. -/
  @[computed_field] eo : Dt → Eo.Datatype
    | .null => .null
    | .sum c rest => .sum c.eo rest.eo

  @[computed_field] smtLayout : Dt → Thunk (DatatypeLayout SmtDatatype)
    | .null => .pure ⟨.null, fun _ => true, fun _ => false⟩
    | .sum c rest => Thunk.mk fun _ =>
      let head := c.smtLayout.get
      let tail := rest.smtLayout.get
      ⟨.sum head.smt tail.smt, fun full => head.check full && tail.check full,
        fun suffix => head.inhabited suffix || tail.inhabited suffix⟩

/-- The field types of a constructor (Logos's `DatatypeCons`). -/
inductive DtCons where
  | unit
  | cons (field : TypeNode) (rest : DtCons)
with
  /-- The CPC constructor (`DtCons.toEo`), computed when it is built. -/
  @[computed_field] eo : DtCons → Eo.DatatypeCons
    | .unit => .unit
    | .cons f rest => .cons f.eo rest.eo
  @[computed_field] smtLayout : DtCons → Thunk (DatatypeLayout SmtDatatypeCons)
    | .unit => .pure ⟨.unit, fun _ => true, fun _ => true⟩
    | .cons f rest => Thunk.mk fun _ => DatatypeLayout.field f.sortTyping.get rest.smtLayout.get

end

deriving instance DecidableEq, Repr, Inhabited, Hashable, Ord for TypeNode, DtDecl, Dt, DtCons

namespace DtDecl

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
