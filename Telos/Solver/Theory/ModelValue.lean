import Telos.Solver.Expr.DType
import Telos.Core.Node.CheckedType
import Std.Data.HashMap
import Std.Data.HashSet
import Telos.Core.Node.Key
import Telos.Core.Node.FastType
import Telos.Core.Node.ToEo
import Telos.Solver.Theory.Strings.Regex

/-!
# The values of models

A `sat` answer is certified by a model: a value for each free constant of the
input (a substitution), under which every input assertion evaluates to `true`
(`Telos/Solver/Theory/ModelEval.lean`). This module has the values (`MVal`) and
models (`Model`); the model is built in `Telos/Solver/Theory/Model.lean`.

The values are those of the theories telos solves: Booleans, the elements of
uninterpreted sorts (numbered), functions, datatype values, numbers, sets,
strings and regular expressions (`TRe`, membership by derivatives as Logos's).
A function is
given by a finite table (`FunTable`) with a default, curried as in Logos: a
function of two arguments maps the first to a function of one. A datatype
value is shaped as Logos's: a constructor (`dtc`) applied to its arguments
one at a time (`app`).

Constants, auxiliary symbols and function tables store the declared Telos
sorts. A function value and its table carry the same validated domain and
range. The interpretation of those sorts belongs to the model soundness
proof (`verification/TelosProofs/Solver/Theory/Model.lean`).

These values are telos's own: cvc5's model (`TheoryModel`,
`src/theory/theory_model.cpp`) holds nodes.
-/

open Eo Smtm SmtEval

namespace Telos.Solver

/-- Compute the SMT type of a sort without a CPC translation. -/
def tyS (T : TypeNode) : SmtType := T.sortTyping.type

theorem tyS_eq (T : TypeNode) : tyS T = __eo_to_smt_type T.toEo :=
  congrArg SortTyping.type (TypeNode.sortTyping_eq T)

/-- The name of the Logos symbol of the constant `x` (`native_uconst_id`). -/
def keyName (x : String) : native_String := native_uconst_id (constId x)

/-- Function values are compared structurally, so each sort must round trip
through the interpretation. The proof of validity is erased. -/
abbrev ModelSort := { t : TypeNode // t.valid = true }

instance : Inhabited ModelSort := ⟨⟨.boolean, rfl⟩⟩

/-- A checked user datatype or tuple. Only the Telos sort is stored. -/
abbrev ModelDatatype := { t : TypeNode // t.valid = true ∧ (t.isDatatype || t.isTuple) = true }

def ModelDatatype.of? (T : TypeNode) : Option ModelDatatype :=
  if h : T.valid && (T.isDatatype || T.isTuple) then some ⟨T, Bool.and_eq_true_iff.mp h⟩
  else none

/-- A value of a model. -/
inductive MVal where
  | bool (b : Bool)
  /-- The `i`-th element of the uninterpreted sort `s` (Logos's `UValue`). -/
  | uval (s : Nat) (i : Nat)
  /-- The function of the table `fid` (`FunTable`), of type `dom → rng`. -/
  | fn (fid : Nat) (dom rng : ModelSort)
  /-- Constructor `i` of the datatype or tuple `D`. -/
  | dtc (D : ModelDatatype) (i : Nat)
  /-- A value applied to another: a constructor to its arguments, one at a
  time (Logos's `Apply`). -/
  | app (f a : MVal)
  /-- An integer (Logos's `Numeral`). -/
  | int (i : Int)
  /-- A real, rational (Logos's `Real` of a rational). -/
  | rat (q : Rat)
  /-- A bit-vector's width and unsigned payload. -/
  | bv (width value : Nat) (fits : value < 2 ^ width)
  /-- The empty set of elements of Logos type `T` (Logos's `Set` of the map
  with default `false`). -/
  | sempty (T : SmtType)
  /-- The set `s` with the element `e` (Logos's map `s` updated at `e` to
  `true`). A set is compared with another by its elements, as Logos compares
  them (`MVal.veq`), not structurally. -/
  | sins (e s : MVal)
  /-- A string, of code points (Logos's `Seq` of `Char`s). -/
  | str (w : List Nat)
  /-- The empty sequence of elements of Logos type `T` (Logos's `Seq`). -/
  | qempty (T : SmtType)
  /-- The sequence of the element `e`, then the sequence `s` (anything else in its
  place is as the empty sequence of type `None`). -/
  | qcons (e s : MVal)
  /-- A regular expression (Logos's `RegLan`). Two are compared structurally
  (`TRe.ceq`), as Logos's values are, but `=` on them is not evaluated: Logos's
  is the equality of their languages. -/
  | re (r : TRe)
  /-- The array of index sort `I` whose every element is `d`
  (Logos's map with default `d`). -/
  | aconst (I : TypeNode) (d : MVal)
  /-- The array `a` stored to at the index `i` with `e` (Logos's map `a` updated
  at `i` to `e`). An array is compared with another by its elements, as Logos
  compares them (`MVal.veq`), not structurally. -/
  | astore (a i e : MVal)
  deriving DecidableEq, Inhabited

/-- A character as Logos has it: one that is not valid (`native_char_valid`)
is `0`. The model's strings are of valid characters; the clamp makes every
`str` a well-typed Logos string. -/
def MVal.clampChar (c : Nat) : Nat := if c < 196608 then c else 0

/-- The Logos type of constructor `i` of the datatype `s` of `dd`. -/
def consType (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) : SmtType :=
  __smtx_typeof_dt_cons_value_rec (SmtType.Datatype s dd) (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i

/-- Whether a value is a set. -/
def MVal.isSet : MVal → Bool
  | .sempty _ | .sins .. => true
  | _ => false

/-- Whether a value is an array. -/
def MVal.isArr : MVal → Bool
  | .aconst .. | .astore .. => true
  | _ => false

/-- A value compared structurally, suitable as an array index. -/
def MVal.isAtom : MVal → Bool
  | .bool _ | .int _ | .rat _ | .uval .. | .bv .. => true
  | .str w => w.all (fun c => decide (c < 196608))
  | _ => false

/-- The index types supported by the array evaluator. -/
def arrIdxOk : TypeNode → Bool
  | .integer | .real | .sort _ | .boolean | .string => true
  | .bitVector w => 0 ≤ w
  | _ => false

/-- Canonical arrays over finite index types use the default of the element
type as their map default. -/
def finiteArrIdx : TypeNode → Bool
  | .boolean | .bitVector _ => true
  | _ => false

/-- Logos's default value of the value's type (`__smtx_type_default`), for the
types whose default is an atom, and arrays of them. -/
def MVal.isTypeDefault : MVal → Bool
  | .bool b => !b
  | .int i => i == 0
  | .rat q => q == 0
  | .uval _ i => i == 0
  | .bv _ v _ => v == 0
  | .aconst _ d => d.isTypeDefault
  | _ => false

/-- The type of an array that is not well typed (Logos's map of default
`NotValue`, which no well-typed array has). -/
def badArrTy : SmtType := .Map .None .None

/-- Whether a value is a sequence (but a string). -/
def MVal.isSeqV : MVal → Bool
  | .qempty _ | .qcons .. => true
  | _ => false

/-- The Logos type of a value; a set whose elements are not all of its element
type has none. -/
def MVal.ty : MVal → SmtType
  | .bool _ => .Bool
  | .uval s _ => .USort s
  | .fn _ d r => .FunType (tyS d.val) (tyS r.val)
  | .dtc D i =>
    match tyS D.val with
    | .Datatype s dd => consType s dd i
    | _ => .None
  | .app f a => __smtx_typeof_apply_value f.ty a.ty
  | .int _ => .Int
  | .rat _ => .Real
  | .bv w .. => .BitVec w
  | .str _ => .Seq .Char
  | .re _ => .RegLan
  | .qempty T => .Seq T
  | .qcons e s =>
    let U := if s.isSeqV then s.ty else .Seq .None
    if SmtType.Seq e.ty == U then U else .None
  | .sempty T => .Set T
  | .sins e s =>
    if s.isSet then
      match s.ty with
      | .Set T => if e.ty == T then .Set T else .None
      | _ => .None
    else .None
  | .aconst I d =>
    if arrIdxOk I && d.ty != .None && d.ty != badArrTy && (!finiteArrIdx I || d.isTypeDefault) then .Map (tyS I) d.ty
    else badArrTy
  | .astore a i e =>
    match a.ty with
    | .Map I U =>
      if a.isArr && I != .None && i.isAtom && i.ty == I && e.ty == U then .Map I U else badArrTy
    | _ => badArrTy

/-- Primitive values that are canonical independently of the interpretation. -/
def MVal.isPrim : MVal → Bool
  | .bool _ | .int _ | .rat _ | .bv .. | .str _ => true
  | _ => false

/-- The elements of a set (of `sins`), in order of insertion, last first. -/
def MVal.elems : MVal → List MVal
  | .sins e s => e :: s.elems
  | _ => []

theorem MVal.sizeOf_lt_of_mem_elems : ∀ {s e : MVal}, e ∈ s.elems → sizeOf e < sizeOf s
  | .sins a s, e, h => by
    simp only [MVal.elems, List.mem_cons] at h
    rcases h with rfl | h
    · simp; omega
    · have := MVal.sizeOf_lt_of_mem_elems h; simp; omega
  | .sempty _, _, h | .bool _, _, h | .uval .., _, h | .fn .., _, h | .dtc .., _, h | .app .., _, h
  | .int _, _, h | .rat _, _, h | .bv .., _, h | .str _, _, h | .re _, _, h | .qempty _, _, h | .qcons .., _, h
  | .aconst .., _, h | .astore .., _, h => by simp [MVal.elems] at h

/-- The element of an array at an index (an atom: indices are compared
structurally). -/
def MVal.aget : MVal → MVal → MVal
  | .astore a i e, k => if i == k then e else a.aget k
  | .aconst _ d, _ => d
  | v, _ => v

/-- The default element of an array. -/
def MVal.adflt : MVal → MVal
  | .astore a _ _ => a.adflt
  | .aconst _ d => d
  | v => v

/-- The indices stored to in an array. -/
def MVal.akeys : MVal → List MVal
  | .astore a i _ => i :: a.akeys
  | _ => []

theorem MVal.sizeOf_aget_lt : ∀ {a : MVal} (k : MVal), a.isArr = true → sizeOf (a.aget k) < sizeOf a
  | .astore a i e, k, _ => by
    simp only [MVal.aget]
    split
    · simp; omega
    · by_cases h : a.isArr = true
      · have := MVal.sizeOf_aget_lt k h; simp; omega
      · cases a <;> simp_all [MVal.isArr, MVal.aget] <;> omega
  | .aconst _ d, _, _ => by simp [MVal.aget]; omega

theorem MVal.sizeOf_adflt_lt : ∀ {a : MVal}, a.isArr = true → sizeOf a.adflt < sizeOf a
  | .astore a _ _, _ => by
    simp only [MVal.adflt]
    by_cases h : a.isArr = true
    · have := MVal.sizeOf_adflt_lt h; simp; omega
    · cases a <;> simp_all [MVal.isArr, MVal.adflt] <;> omega
  | .aconst _ d, _ => by simp [MVal.adflt]; omega

/-- **Equality of values, as Logos's** (`native_veq` of their Logos values):
two well-typed sets are equal when they have the same element type and the
same elements, two ill-typed ones are both `NotValue`; the others are
compared structurally. -/
def MVal.veq (a b : MVal) : Bool :=
  if hA : a.isArr || b.isArr then
    if hb : a.isArr && b.isArr then
      let wa := a.ty != badArrTy
      let wb := b.ty != badArrTy
      if wa && wb then
        have ha : a.isArr = true := by simp_all
        have hb : b.isArr = true := by simp_all
        a.ty == b.ty && MVal.veq a.adflt b.adflt &&
          (a.akeys ++ b.akeys).all (fun k => MVal.veq (a.aget k) (b.aget k))
      else !wa && !wb
    else false
  else if a.isSet || b.isSet then
    if !(a.isSet && b.isSet) then false else
    let wa := a.ty != .None
    let wb := b.ty != .None
    if wa && wb then
      a.ty == b.ty &&
        a.elems.attach.all (fun ⟨e, _⟩ => b.elems.attach.any fun ⟨f, _⟩ => MVal.veq e f) &&
        b.elems.attach.all (fun ⟨f, _⟩ => a.elems.attach.any fun ⟨e, _⟩ => MVal.veq f e)
    else !wa && !wb
  else match a, b with
    | .app f x, .app g y => MVal.veq f g && MVal.veq x y
    | .str x, .str y => x.map MVal.clampChar == y.map MVal.clampChar
    | .re x, .re y => x.ceq y
    | .qempty T, .qempty U => T == U
    | .qcons e s, .qcons f t => MVal.veq e f &&
      (if s.isSeqV then (if t.isSeqV then MVal.veq s t else s == .qempty .None)
       else if t.isSeqV then t == .qempty .None else true)
    | .str w, .qempty T | .qempty T, .str w => w.isEmpty && T == .Char
    | a, b => a == b
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := MVal.sizeOf_adflt_lt ha; have := MVal.sizeOf_adflt_lt hb; omega)
    | (have := MVal.sizeOf_aget_lt k ha; have := MVal.sizeOf_aget_lt k hb; omega)
    | (have := MVal.sizeOf_lt_of_mem_elems ‹_ ∈ a.elems›; have := MVal.sizeOf_lt_of_mem_elems ‹_ ∈ b.elems›; omega)
    | omega

/-- The effective entries of an array, oldest first: the last store at each
index, and none whose element is the default. -/
def MVal.aentries (a : MVal) : List (MVal × MVal) :=
  let rec go : MVal → List (MVal × MVal)
    | .astore b i e => (go b).filter (·.1 != i) ++ [(i, e)]
    | _ => []
  (go a).filter fun (_, e) => !e.veq a.adflt

/-- Whether a value is a regular expression. -/
def MVal.isRe : MVal → Bool
  | .re _ => true
  | _ => false

/-- A well-typed bit-vector literal. -/
def MVal.ofBvLiteral (width value : Int) : Option MVal :=
  if h : 0 ≤ width ∧ 0 ≤ value ∧ value.toNat < 2 ^ width.toNat then
    some (.bv width.toNat value.toNat h.2.2)
  else none

def MVal.bvZero (width : Nat) : MVal :=
  .bv width 0 (Nat.pow_pos (by decide))

def MVal.bvOfInt (width : Nat) (value : Int) : MVal :=
  let word := BitVec.ofInt width value
  .bv width word.toNat word.isLt

/-- An ill-typed set, whose Logos value is `NotValue`: no function or
constructor applies to it (Logos's application of anything to `NotValue` is
`NotValue`). -/
def MVal.notValue (v : MVal) : Bool := v.isSet && v.ty == .None

/-- The set with the elements `es` added to `s`. -/
def MVal.insAll (s : MVal) (es : List MVal) : MVal := es.foldr .sins s

/-- The element type and the elements of a sequence. -/
def MVal.seqElems : MVal → Option (SmtType × List MVal)
  | .qempty T => some (T, [])
  | .qcons e s => s.seqElems.map fun (T, l) => (T, e :: l)
  | _ => none

/-- The sequence of the elements `l`, of type `T`. -/
def MVal.mkSeq (T : SmtType) (l : List MVal) : MVal := l.foldr .qcons (.qempty T)

/-- Constructor `i` of `D` applied to `args`. -/
def MVal.mkDt (D : ModelDatatype) (i : Nat) (args : List MVal) : MVal :=
  args.foldl .app (.dtc D i)

/-- The head of an application (`__smtx_apply_head_value`). -/
def MVal.head : MVal → MVal
  | .app f _ => f.head
  | v => v

/-- The argument at position `n` of an application of `npos` arguments
(`__smtx_apply_arg_nth_value`). -/
def MVal.argNth : MVal → Nat → Nat → Option MVal
  | .app f a, n, npos + 1 => if n == npos then some a else f.argNth n npos
  | _, _, _ => none

structure FunTable where
  dom : ModelSort
  rng : ModelSort
  entries : List (MVal × MVal)
  default : MVal
  deriving Inhabited

structure Model where
  /-- Declared sorts and values indexed by symbol name. -/
  consts : Std.HashMap native_String (TypeNode × MVal) := {}
  funs : Array FunTable := #[]
  /-- Other symbols of the model, by name and type: the functions that give
  the values of selectors applied to the wrong constructor
  (`native_wrong_apply_sel_id`). -/
  others : Array (native_String × TypeNode × MVal) := #[]
  /-- The values of out-of-bounds sequence reads, grouped by sequence value. -/
  oobSeqNth : List (MVal × List (Int × MVal)) := []
  /-- In a finite model certificate, the elements of each uninterpreted sort
  besides its default element `0`. -/
  usortElements : Std.HashMap Nat (List Nat) := {}
  deriving Inhabited

end Telos.Solver
