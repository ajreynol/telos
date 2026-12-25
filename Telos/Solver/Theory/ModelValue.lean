import Std.Data.HashMap
import Telos.Core.Node.CheckedType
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

namespace Telos.Solver

/-- Function values are compared structurally, so each sort must round trip
through the interpretation. The proof of validity is erased. -/
abbrev ModelSort := { t : TypeNode // t.valid = true }

instance : Inhabited ModelSort := ⟨⟨.boolean, rfl⟩⟩

/-- A checked user datatype or tuple. Only the Telos sort is stored. -/
abbrev ModelDatatype := { t : TypeNode // t.valid = true ∧ (t.isDatatype || t.isTuple) = true }

def ModelDatatype.of? (T : TypeNode) : Option ModelDatatype :=
  if h : T.valid && (T.isDatatype || T.isTuple) then some ⟨T, Bool.and_eq_true_iff.mp h⟩
  else none

/-- A set or sequence element sort, checked once at its introduction. -/
abbrev ModelElement := { t : TypeNode // (t.componentKind && t.valid) = true }

def ModelElement.of? (T : TypeNode) : Option ModelElement :=
  if h : T.componentKind && T.valid then some ⟨T, h⟩ else none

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
  /-- The empty set of elements of sort `T` (Logos's `Set` of the map
  with default `false`). -/
  | sempty (T : ModelElement)
  /-- The set `s` with the element `e` (Logos's map `s` updated at `e` to
  `true`). A set is compared with another by its elements, as Logos compares
  them (`MVal.veq`), not structurally. -/
  | sins (e s : MVal)
  /-- A string, of code points (Logos's `Seq` of `Char`s). -/
  | str (w : List Nat)
  /-- The empty sequence of elements of sort `T` (Logos's `Seq`). -/
  | qempty (T : ModelElement)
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

/-- Logos's default value of the value's type (`__smtx_type_default`), for
atoms, empty collections and arrays of them. -/
def MVal.isTypeDefault : MVal → Bool
  | .bool b => !b
  | .int i => i == 0
  | .rat q => q == 0
  | .uval _ i => i == 0
  | .bv _ v _ => v == 0
  | .str w => w.isEmpty
  | .sempty _ | .qempty _ => true
  | .aconst _ d => d.isTypeDefault
  | _ => false

/-- Whether a value is a sequence (but a string). -/
def MVal.isSeqV : MVal → Bool
  | .qempty _ | .qcons .. => true
  | _ => false

/-- Check a value with the argument sorts collected so far. Only constructors
can take arguments. A completed application has its constructor's result sort. -/
def MVal.sortWith : MVal → List TypeNode → Option TypeNode
  | .dtc D i, args => if D.val.constructorFields? i == some args then some D.val else none
  | .app f x, args => (x.sortWith []).bind fun t => f.sortWith (t :: args)
  | .bool _, [] => some .boolean
  | .uval s _, [] => some (.sort s)
  | .fn _ d r, [] => if d.val.componentKind then some (.function d.val r.val) else none
  | .int _, [] => some .integer
  | .rat _, [] => some .real
  | .bv w .., [] => some (.bitVector w)
  | .str _, [] => some .string
  | .re _, [] => some .regExp
  | .qempty E, [] => some (.sequence E.val)
  | .qcons e s, [] =>
    match s.sortWith [] with
    | some (.sequence t) =>
      if s.isSeqV && e.sortWith [] == some t then some (.sequence t) else none
    | _ => none
  | .sempty E, [] => some (.set E.val)
  | .sins e s, [] =>
    match s.sortWith [] with
    | some (.set t) => if s.isSet && e.sortWith [] == some t then some (.set t) else none
    | _ => none
  | .aconst I d, [] =>
    match d.sortWith [] with
    | some E =>
      if arrIdxOk I && E.componentKind && (!finiteArrIdx I || d.isTypeDefault) then some (.array I E)
      else none
    | none => none
  | .astore a i e, [] =>
    match a.sortWith [] with
    | some (.array I E) =>
      if a.isArr && i.isAtom && i.sortWith [] == some I && e.sortWith [] == some E then some (.array I E)
      else none
    | _ => none
  | _, _ => none

/-- The Telos sort of a complete, well-typed model value. -/
def MVal.sort? (v : MVal) : Option TypeNode := v.sortWith []

private theorem idx_valid {I : TypeNode} (h : arrIdxOk I = true) :
    I.componentKind = true ∧ I.valid = true := by
  cases I <;> first | contradiction | exact ⟨rfl, rfl⟩ | exact ⟨rfl, h⟩

theorem MVal.sortWith_valid {v : MVal} {args : List TypeNode} {T : TypeNode}
    (h : v.sortWith args = some T) : T.valid = true := by
  induction v generalizing args T with
  | dtc D i =>
    rw [MVal.sortWith] at h
    split at h <;> cases h
    exact D.property.1
  | app f a ihf _ =>
    rw [MVal.sortWith, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, hf⟩ := h
    exact ihf hf
  | fn _ d r =>
    cases args with
    | cons => contradiction
    | nil =>
      rw [MVal.sortWith] at h
      split at h <;> cases h
      rename_i hd
      simp [TypeNode.valid, hd, d.property, r.property]
  | qcons _ _ _ ih | sins _ _ _ ih | astore _ _ _ ih _ _ =>
    cases args with
    | cons => contradiction
    | nil =>
      rw [MVal.sortWith] at h
      split at h
      · rename_i ht
        split at h <;> cases h
        exact ih ht
      · cases h
  | aconst I d ih =>
    cases args with
    | cons => contradiction
    | nil =>
      rw [MVal.sortWith] at h
      split at h
      · rename_i E he
        split at h <;> cases h
        rename_i hg
        simp only [Bool.and_eq_true] at hg
        obtain ⟨hi, ht⟩ := idx_valid hg.1.1
        simp [TypeNode.valid, hi, ht, hg.1.2, ih he]
      · cases h
  | sempty E | qempty E =>
    cases args <;> simp only [MVal.sortWith, Option.some.injEq, reduceCtorEq] at h
    subst T
    exact E.property
  | _ =>
    cases args <;> simp only [MVal.sortWith, Option.some.injEq, reduceCtorEq] at h
    subst T
    simp [TypeNode.valid]

/-- The result of a successful sort check may be reused without validating
a datatype block again. -/
theorem MVal.sort_valid {v : MVal} {T : TypeNode} (h : v.sort? = some T) :
    T.valid = true := MVal.sortWith_valid (args := []) h

/-- Use the value's validated sort for a new collection, checking just
the restriction on which kinds of sort may be components. -/
def MVal.elementSort? (v : MVal) : Option ModelElement :=
  match h : v.sort? with
  | some t =>
    if hc : t.componentKind then some ⟨t, by rw [hc, Bool.true_and, sort_valid h]⟩
    else none
  | none => none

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
      let wa := a.sort?.isSome
      let wb := b.sort?.isSome
      if wa && wb then
        have ha : a.isArr = true := by simp_all
        have hb : b.isArr = true := by simp_all
        a.sort? == b.sort? && MVal.veq a.adflt b.adflt &&
          (a.akeys ++ b.akeys).all (fun k => MVal.veq (a.aget k) (b.aget k))
      else !wa && !wb
    else false
  else if a.isSet || b.isSet then
    if !(a.isSet && b.isSet) then false else
    let wa := a.sort?.isSome
    let wb := b.sort?.isSome
    if wa && wb then
      a.sort? == b.sort? &&
        a.elems.attach.all (fun ⟨e, _⟩ => b.elems.attach.any fun ⟨f, _⟩ => MVal.veq e f) &&
        b.elems.attach.all (fun ⟨f, _⟩ => a.elems.attach.any fun ⟨e, _⟩ => MVal.veq f e)
    else !wa && !wb
  else match a, b with
    | .app f x, .app g y => MVal.veq f g && MVal.veq x y
    | .str x, .str y => x.map MVal.clampChar == y.map MVal.clampChar
    | .re x, .re y => x.ceq y
    | .qempty T, .qempty U => T == U
    | .qcons e s, .qcons f t => MVal.veq e f &&
      (if s.isSeqV then t.isSeqV && MVal.veq s t else !t.isSeqV)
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
def MVal.notValue (v : MVal) : Bool := v.isSet && v.sort?.isNone

/-- The set with the elements `es` added to `s`. -/
def MVal.insAll (s : MVal) (es : List MVal) : MVal := es.foldr .sins s

/-- The element type and the elements of a sequence. -/
def MVal.seqElems : MVal → Option (ModelElement × List MVal)
  | .qempty T => some (T, [])
  | .qcons e s => s.seqElems.map fun (T, l) => (T, e :: l)
  | _ => none

/-- The sequence of the elements `l`, of type `T`. -/
def MVal.mkSeq (T : ModelElement) (l : List MVal) : MVal := l.foldr .qcons (.qempty T)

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

/-- Symbol keys in a model. Auxiliary functions are distinguished by their
operation and indices. Only verification assigns Logos names to these keys. -/
inductive ModelSymbol where
  | const (name : String)
  | wrongSel (constructor field : Nat)
  | divByZero
  | modByZero
  | qdivByZero
  | oobSeqNth
  deriving DecidableEq, Hashable, Inhabited

structure Model where
  /-- Declared sorts and values indexed by symbol name. The other values of an
  overloaded name are in `others`. -/
  consts : Std.HashMap ModelSymbol (TypeNode × MVal) := {}
  funs : Array FunTable := #[]
  /-- Sort-specific entries, including selectors on the wrong constructor
  and the functions of division by zero. -/
  others : Array (ModelSymbol × TypeNode × MVal) := #[]
  /-- The values of out-of-bounds sequence reads, grouped by sequence value. -/
  oobSeqNth : List (MVal × List (Int × MVal)) := []
  /-- In a finite model certificate, the elements of each uninterpreted sort
  besides its default element `0`. -/
  usortElements : Std.HashMap Nat (List Nat) := {}
  /-- How to read the uninterpreted sorts: they have just the elements of
  `usortElements` and `0`, or else infinitely many. -/
  finite : Bool := false
  deriving Inhabited

def Model.sortElements (M : Model) (s : Nat) : List Nat :=
  0 :: (M.usortElements.get? s).getD []

/-- The values that are canonical in the finite interpretation. Values that only
the evaluator builds (`sins`, `astore`) are left out. -/
def Model.finiteValueOk (M : Model) : MVal → Bool
  | .bool _ | .fn .. | .int _ | .rat _ | .bv .. | .str _ | .dtc .. | .sempty _ | .qempty _ => true
  | .uval s i => (M.sortElements s).contains i
  | .app f a => M.finiteValueOk f && M.finiteValueOk a
  | .qcons e s => M.finiteValueOk e && M.finiteValueOk s
  -- an array over a finite sort has the default element as its map's default
  | .aconst (.sort _) d => d.isTypeDefault && M.finiteValueOk d
  | .aconst _ d => M.finiteValueOk d
  | .re _ | .sins .. | .astore .. => false

/-! ## Default values -/

/-- Resolve recursive fields against their declaration block. Tuples have
one constructor whose fields are the tuple components. -/
def consesOf (T : TypeNode) : List (List TypeNode) :=
  match T with
  | .datatype _ dd =>
    (T.dtConstructors?.getD []).map fun c => c.toList.map (TypeNode.resolveIn dd)
  | _ => T.tupleFields?.toList

/-- Construct a value with the resolved Telos datatype or tuple sort. -/
def dtValue (T : TypeNode) (i : Nat) (args : List MVal) : Option MVal := do
  return MVal.mkDt (← ModelDatatype.of? T) i args

/-- Only a valid component sort can label a collection. -/
def Model.seqEmptyValue (E : TypeNode) : Option MVal := (ModelElement.of? E).map .qempty

def Model.setEmptyValue (E : TypeNode) : Option MVal := (ModelElement.of? E).map .sempty

/-- Build a default from the sort, using `ground` at datatype and tuple fields. -/
private def defaultWith (ground : TypeNode → Option MVal) (T : TypeNode) : Option MVal :=
  match T with
  | .boolean => some (.bool false)
  | .sort s => some (.uval s 0)
  | .integer => some (.int 0)
  | .real => some (.rat 0)
  | .bitVector w => if w < 0 then none else some (MVal.bvZero w.toNat)
  | .datatype .. | .unitTuple | .tuple .. => ground T
  | .set E => Model.setEmptyValue E
  | .string => some (.str [])
  | .sequence E => Model.seqEmptyValue E
  | .array I E => (defaultWith ground E).bind fun d =>
    let v := MVal.aconst I d
    if v.sort?.isSome then some v else none
  | _ => none

mutual
  /-- Build a value using at most `d + 1` levels of constructors. Fields of
  other sorts use the same defaults as top-level declarations. -/
  def groundAt : Nat → TypeNode → Option MVal
    | 0, T => defaultWith (fun D =>
        (consesOf D).zipIdx.findSome? fun (fs, i) =>
          if fs.isEmpty then dtValue D i [] else none) T
    | d + 1, T => defaultWith (fun D =>
        (consesOf D).zipIdx.findSome? fun (fs, i) =>
          (fs.mapM (groundMin d)).bind (dtValue D i)) T
  termination_by d _ => (d, 0)

  /-- A value of a type of least depth, at most `d + 1`. -/
  def groundMin : Nat → TypeNode → Option MVal
    | 0, T => groundAt 0 T
    | d + 1, T => (groundMin d T).orElse fun _ => groundAt (d + 1) T
  termination_by d _ => (d, 1)
end

/-- A value of least constructor depth within `fuel`, preferring the first
constructor among those of that depth. -/
def groundValue : Nat → TypeNode → Option MVal
  | 0, _ => none
  | f + 1, T => groundMin f T

/-- The default value of a type, if it has one in the model. -/
def defaultValue (T : TypeNode) : Option MVal := defaultWith (groundValue 16) T

/-- Return a default only when the native sort and the canonical value
both agree. In particular, an arbitrary inhabitant of a datatype is
insufficient for an unrecorded read. -/
def canonicalDefault? (T : TypeNode) : Option MVal := do
  let v ← defaultValue T
  if v.isTypeDefault && v.sort? == some T then some v else none

/-- A function gets one fresh table per argument. Its default is built
from the range, using the same construction for every declaration. A finite
model gets only values of its interpretation. -/
def Model.tableDefault (T : ModelSort) : StateM Model (Option MVal) := do
  match T with
  | ⟨.function d r, h⟩ =>
    have hv : (d.componentKind = true ∧ d.valid = true) ∧ r.valid = true := by
      simpa only [TypeNode.valid, Bool.and_eq_true] using h
    let dom : ModelSort := ⟨d, hv.1.2⟩
    let rng : ModelSort := ⟨r, hv.2⟩
    let some dflt ← Model.tableDefault rng | return none
    modifyGet fun m =>
      let v := MVal.fn m.funs.size dom rng
      (some v, { m with funs := m.funs.push ⟨dom, rng, [], dflt⟩ })
  | _ =>
    let m ← get
    return (defaultValue T.val).filter fun v => !m.finite || m.finiteValueOk v
termination_by T.val
decreasing_by simp; omega

/-- Set the value of the constant `x` of sort `T`. An overloaded name has a value
for each of its sorts. -/
def Model.setConst (m : Model) (x : String) (T : TypeNode) (v : MVal) : Model :=
  match m.consts.get? (.const x) with
  | some (U, _) =>
    if U == T then { m with consts := m.consts.insert (.const x) (T, v) } else
      { m with others := (m.others.filter fun (y, U, _) => !(y == .const x && U == T)).push (.const x, T, v) }
  | none => { m with consts := m.consts.insert (.const x) (T, v) }

/-- Complete the interpretation of declarations and auxiliary functions absent from the assertions.
The solver's assignments and table indices are preserved. -/
def Model.withDefaults (M : Model) (declared : List (String × Node))
    (aux : Array (ModelSymbol × TypeNode) := #[]) : Model := Id.run do
  let mut m := M
  for (x, n) in declared do
    let .var _ T := n | continue
    if (m.consts.get? (.const x)).any (·.1 == T) then continue
    if m.others.any (fun (y, U, _) => y == .const x && U == T) then continue
    m := add m (.const x) T
  for (key, T) in aux do
    if m.others.any (fun (k, U, _) => k == key && U == T) then continue
    m := add m key T
  return m
where
  add (m : Model) (key : ModelSymbol) (T : TypeNode) : Model :=
    if h : T.valid then
      let (v, m) := (Model.tableDefault ⟨T, h⟩).run m
      match v with
      | none => m
      | some v =>
        match key with
        | .const x => m.setConst x T v
        | _ => { m with others := m.others.push (key, T, v) }
    else m

/-- Shared lookup for constructing and applying a curried function. -/
@[inline] def FunTable.entry? (t : FunTable) (a : MVal) : Option (MVal × MVal) :=
  t.entries.find? (·.1.veq a)

/-! ## Building function tables -/

structure Builder where
  model : Model := {}
  /-- Only the root of a curried function needs a symbol. Its entries
  themselves link each argument value to the corresponding subtable. -/
  tables : Std.HashMap (ModelSymbol × TypeNode) Nat := {}

/-- Set the value of a constant. -/
def setConst (x : String) (T : TypeNode) (v : MVal) (b : Builder) : Builder :=
  { b with model := b.model.setConst x T v }

private def newTable (T : ModelSort) : StateM Builder (Option MVal) :=
  modifyGet fun b =>
    let (v, model) := (Model.tableDefault T).run b.model
    (v, { b with model })

/-- Get or create the root table of a function of the given sort. -/
def tableOf (f : ModelSymbol) (T : TypeNode) : StateM Builder (Option Nat) := do
  if let some fid := (← get).tables.get? (f, T) then return some fid
  let .function .. := T | return none
  if h : T.valid then
    let some (.fn fid ..) ← newTable ⟨T, h⟩ | return none
    modify fun b => { b with tables := b.tables.insert (f, T) fid }
    return some fid
  else return none

/-- Append a previously unseen argument, retaining declaration order. -/
private def appendEntry (fid : Nat) (a v : MVal) : StateM Builder Unit := do
  let funs ← modifyGet fun b => (b.model.funs, { b with model := { b.model with funs := #[] } })
  let funs := funs.modify fid fun t => { t with entries := t.entries ++ [(a, v)] }
  modify fun b => { b with model := { b.model with funs } }

/-- Record an application, following existing entries with the same value
equality as `Model.apply`. Allocate a subtable only for a new prefix. -/
def addEntry (f : ModelSymbol) (T : TypeNode) (args : List MVal) (v : MVal) : StateM Builder Unit := do
  if args.isEmpty then return
  let some fid ← tableOf f T | return
  go fid args
where
  go (fid : Nat) : List MVal → StateM Builder Unit
    | [] => pure ()
    | a :: rest => do
      let some t := (← get).model.funs[fid]? | return
      match t.entry? a with
      | some (_, .fn sub ..) => go sub rest
      | some _ => return
      | none =>
        if rest.isEmpty then appendEntry fid a v
        else
          let .function .. := t.rng.val | return
          let some child@(.fn sub ..) ← newTable t.rng | return
          appendEntry fid a child
          go sub rest

end Telos.Solver
