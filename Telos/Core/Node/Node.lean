import Telos.Core.Node.Kind
import Telos.Core.Node.TypeNode
import Telos.Core.Node.SkolemId
import Telos.Core.Node.CheckedRules

/-!
# Nodes

The term datatype, modelled on cvc5's `Node`. Its shape follows cvc5's metakinds,
so that adding a theory only adds `Kind`s and `toEo` cases, never new `Node`
constructors:

| cvc5 metakind                  | here                                  |
|--------------------------------|---------------------------------------|
| `CONSTANT` (`CONST_*`)         | `const c`                             |
| `VARIABLE` (free constants)    | `var name type`                       |
| `VARIABLE` (`BOUND_VARIABLE`)  | `boundVar name type`                  |
| `VARIABLE` (`SKOLEM`)          | `skolem id cacheVals`                 |
| `OPERATOR`                     | `app (.kind k) children`              |
| `PARAMETERIZED`, indexed       | `app (.indexed k indices) children`   |
| `PARAMETERIZED`, term operator | `app (.node k f) children`            |

A skolem is atomic, as in cvc5, where it is a variable: its cache values are
not children, so traversals of children (rewriting, congruence, substitution)
do not enter it. Its meaning is that of its CPC term (`(@purify t)`), so the
functions that must see the cache values (`toEo`, `vars`, printing) handle
`skolem` explicitly. Skolems that are functions, such as `@int_div_by_zero`,
are applied with `APPLY_UF`, as in cvc5, and their arguments are children.

Binders follow cvc5: `FORALL` has children `[BOUND_VAR_LIST(x₁ … xₙ), body]`,
optionally followed by an `INST_PATTERN_LIST`.

Differences from cvc5, on purpose:

* No hash-consing through a `NodeManager`. `Node` is a plain tree with structural
  equality, so the specification does not depend on a global table's invariants.
* Variables carry their name and type in the node instead of in the
  `NodeManager`'s attribute table. Two variables with the same name and type are
  the same variable, as they are in Logos. cvc5 instead distinguishes variables by
  identity, so code that creates fresh variables must pick fresh names.
* `Op` is cvc5's API `Op`. Internally cvc5 stores a parameterized kind's operator
  as an extra first child (`getOperator()`).

Numeric payloads (bit-vector widths and values, indices) use the types Logos uses,
`Int`, so `toEo` copies them unchanged. Values that are out of range (a negative
width, a value `≥ 2 ^ width`, `hi < lo` for extract) are not excluded by the
datatype; `Node.WellTyped` rejects them.
-/

namespace Telos

/-- Constant payloads (cvc5's `Rational`, `BitVector`, `String`, and so on). -/
inductive Const where
  | boolean (b : Bool)
  | integer (n : Int)
  | rational (q : Rat)
  /-- A bit-vector of width `width` with value `value`, as Logos's
  `Term.Binary`. Well typed only when `0 ≤ width` and `0 ≤ value < 2 ^ width`. -/
  | bitVector (width : Int) (value : Int)
  /-- A string, as a list of code points (cvc5's `String`, Logos's
  `native_String`). Well typed only when every code point is valid. -/
  | string (codePoints : List Nat)
  /-- The empty set whose elements have type `elem` (cvc5's `EmptySet`, of type
  `(Set elem)`). -/
  | emptySet (elem : TypeNode)
  /-- The empty sequence whose elements have type `elem`, which is not `Char` (the
  empty string is `string []`). cvc5 has constants for all sequences of values
  (`CONST_SEQUENCE`); here the others are concatenations of units, as in CPC. -/
  | emptySeq (elem : TypeNode)
  /-- Constructor `index` of the datatype `dt` (Logos's `Term.DtCons`). It is the
  operator of `APPLY_CONSTRUCTOR` and `APPLY_TESTER` applications. -/
  | dtCons (dt : TypeNode) (index : Nat)
  /-- Selector `sel` of constructor `cons` of the datatype `dt` (Logos's
  `Term.DtSel`). It is the operator of `APPLY_SELECTOR` and `APPLY_UPDATER`
  applications. -/
  | dtSel (dt : TypeNode) (cons sel : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Const

def kind : Const → Kind
  | .boolean _ => .CONST_BOOLEAN
  | .integer _ => .CONST_INTEGER
  | .rational _ => .CONST_RATIONAL
  | .bitVector _ _ => .CONST_BITVECTOR
  | .string _ => .CONST_STRING
  | .emptySet _ => .SET_EMPTY
  | .emptySeq _ => .SEQ_EMPTY
  | .dtCons .. | .dtSel .. => .DT_SYMBOL

/-- A hash of an integer that depends on more than its low bits: `Hashable Int`
keeps the low 64 only, so that large numbers that differ above them collide (as
the model values of nonlinear arithmetic do). Its low 64 bits, its length, and
its top 64 bits: linear in its size (one shift), as model values can be huge.
(Lean's runtime panics on a shift by 2^32 or more, so a number of that many bits
is hashed without its top ones.) -/
def intHashFull (i : Int) : UInt64 :=
  let n := i.natAbs
  let l := n.log2
  let top := if l ≤ 4294967295 then n >>> (l - 63) else 0
  mixHash (mixHash (if i < 0 then 3 else 5) (UInt64.ofNat n))
    (mixHash (UInt64.ofNat l) (UInt64.ofNat top))

/-- `2 ^ 62`, as a constant: a literal of 2^32 or more is parsed from a string
at each evaluation. -/
@[noinline] def pow62 : Nat := 2 ^ 62

/-- The hash of a constant in a node: `Hashable.hash c`, but for integers,
rationals and bit-vectors of 62 bits or more, which are hashed by more than their
low bits (`intHashFull`). -/
def hashFull (c : Const) : UInt64 :=
  match c with
  | .integer i => if i.natAbs < pow62 then hash c else mixHash 1 (intHashFull i)
  | .rational q =>
    if q.num.natAbs < pow62 && q.den < pow62 then hash c
    else mixHash 2 (mixHash (intHashFull q.num) (intHashFull q.den))
  | .bitVector w v => if v < pow62 then hash c else mixHash 3 (mixHash (hash w) (intHashFull v))
  | _ => hash c

/-- A string constant from a Lean string. -/
def ofString (s : String) : Const := .string (s.toList.map Char.toNat)

end Const

namespace Node.Checked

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

/-- An operator carries its own declaration. The symbol need not be a
well-typed term on its own (e.g., a non-nullary constructor). -/
def datatypeApp : Kind → Const → List TypeNode → Checked
  | .APPLY_CONSTRUCTOR, .dtCons t@(.datatype ..) i, ts =>
    if t.valid && t.dtFields? i == some ts then .term t else .invalid
  | .APPLY_TESTER, .dtCons t@(.datatype ..) i, [u] =>
    if t == u && t.valid && (t.dtFields? i).isSome then .term .boolean else .invalid
  | .APPLY_SELECTOR, .dtSel t@(.datatype ..) i j, [u] =>
    if t == u && t.valid then ofType ((t.dtFields? i).bind (·[j]?)) else .invalid
  | .APPLY_UPDATER, .dtSel t@(.datatype ..) i j, [u, v] =>
    if t == u && t.valid && (t.dtFields? i).bind (·[j]?) == some v then .term t else .invalid
  | _, _, _ => .invalid

/-- The application of a term operator, of type `op`. Datatype operators are
constants (`sym`). -/
def termApp (k : Kind) (op : Checked) (sym : Option Const) (cs : List Checked) : Checked :=
  match cs.mapM type? with
  | none => .invalid
  | some ts =>
    if k == .APPLY_UF then applySymbol op ts
    else match sym with
      | some c => datatypeApp k c ts
      | none => .invalid

end Node.Checked

/-- The number of the declared constant `name` (`Term.UConst`). Different names
have different numbers, so constants are identified by name, as in SMT-LIB: an
ASCII name is twice the numeral of its codes in bijective base `128` (digits `1`
to `128`), and another name twice that of its code points in bijective base
`0x110000`, plus one. Logos names a constant by its number in decimal
(`native_uconst_id`), which is fast below `2^64`: so ASCII names of up to 8
characters, the usual ones, have small numbers. -/
def constId (name : String) : Nat :=
  if name.toList.all (fun c : Char => c.toNat < 128) then 2 * name.toList.foldl (fun acc c => acc * 128 + (c.toNat + 1)) 0
  else 2 * name.toList.foldl (fun acc c => acc * 0x110000 + (c.toNat + 1)) 0 + 1

mutual

inductive Node where
  /-- A constant (cvc5 `CONST_*` kinds). -/
  | const (c : Const)
  /-- A free constant or function symbol (cvc5 `VARIABLE`). -/
  | var (name : String) (type : TypeNode)
  /-- A bound variable (cvc5 `BOUND_VARIABLE`). -/
  | boundVar (name : String) (type : TypeNode)
  /-- A skolem (cvc5 `SKOLEM`): `SkolemManager::mkSkolemFunction id cacheVals`.
  Two skolems are the same when their identifiers and cache values are, as in
  cvc5's skolem cache. Its type is determined by them (`typeHint`). -/
  | skolem (id : SkolemId) (cacheVals : Array Node)
  /-- An operator application with n-ary children, as in cvc5. -/
  | app (op : Op) (children : Array Node)
with
  /-- The hash of a node, computed once, when the node is built (a computed
  field, stored in the node, as cvc5 keeps an id in each node). So hashing a
  node is constant time, however large the term it shares. -/
  @[computed_field] hash : Node → UInt64
    | .const c => mixHash 11 c.hashFull
    | .var n T => mixHash 13 (mixHash (Hashable.hash n) (Hashable.hash T))
    | .boundVar n T => mixHash 17 (mixHash (Hashable.hash n) (Hashable.hash T))
    | .skolem id cs => cs.foldl (fun h c => mixHash h c.hash) (mixHash 19 (Hashable.hash id))
    | .app op cs =>
      let ho := match op with
        | .kind k => Hashable.hash k
        | .indexed k is => mixHash (Hashable.hash k) (Hashable.hash is)
        | .node k f => mixHash (Hashable.hash k) f.hash
      cs.foldl (fun h c => mixHash h c.hash) (mixHash 23 ho)
  /-- Whether the node has an integral rational constant (`(>= s 2.0)`), not as
  an operator: computed once, when the node is built, so that the term order
  (`NodeOrder.hasIntegralRat`) asks it in constant time. -/
  @[computed_field] intRat : Node → Bool
    | .const c =>
      match c with
      | .rational q => q.den == 1
      | _ => false
    | .var _ _ => false
    | .boundVar _ _ => false
    | .skolem _ _ => false
    | .app _ cs => cs.any (·.intRat)
  /-- Whether the node has an `int_to_bv` application (`hasIntToBv`), computed
  once, when the node is built. -/
  @[computed_field] intToBv : Node → Bool
    | .const _ => false
    | .var _ _ => false
    | .boundVar _ _ => false
    | .skolem _ _ => false
    | .app op cs =>
      match op with
      | .indexed .INT_TO_BITVECTOR _ => true
      | _ => cs.any (·.intToBv)
  /-- The type of a node, checked once, when the node is built, from those of
  its children (`Telos/Core/Node/CheckedRules.lean`). So typing a node is
  constant time, however large the term it shares, as cvc5 keeps a type in
  each node. -/
  @[computed_field] checkType : Node → Node.Checked
    | .const c => .constant c
    | .var _ t => if t.valid then .symbol t else .invalid
    | .boundVar _ t => if t.valid then .bound t else .invalid
    | .skolem id cs => .skolem id (cs.foldr (fun c acc => c.checkType :: acc) [])
    | .app op cs =>
      let ts := cs.foldr (fun c acc => c.checkType :: acc) []
      match op with
      | .kind k => .app k ts
      | .indexed k is => .indexed k is ts
      | .node k f =>
        .termApp k f.checkType (match f with | .const c => some c | _ => none) ts

/-- The operator of an application (cvc5's API `Op`). -/
inductive Op where
  /-- An operator kind with no payload, such as `AND`. -/
  | kind (k : Kind)
  /-- A parameterized kind with integer indices: `((_ extract 7 4) x)` is
  `app (.indexed BITVECTOR_EXTRACT #[7, 4]) #[x]`. -/
  | indexed (k : Kind) (indices : Array Int)
  /-- A parameterized kind whose operator is a term: `(f a b)` is
  `app (.node APPLY_UF f) #[a, b]`. -/
  | node (k : Kind) (op : Node)

end

deriving instance Repr for Node

instance : Hashable Node := ⟨Node.hash⟩

instance : Inhabited Node := ⟨.const (.boolean false)⟩
instance : Inhabited Op := ⟨.kind .EQUAL⟩

/-! ## Equality

Structural equality, decided in constant time for nodes that are the same in
memory (`withPtrEqDecEq`, from Lean's core library), and for nodes whose hashes
differ; the children are compared the same way. So comparing terms that share
their subterms does not traverse them as trees. -/

mutual

def Node.decEq (a b : Node) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if hh : a.hash = b.hash then Node.decEqCore a b
    else isFalse fun e => hh (e ▸ rfl)
termination_by (sizeOf a, 1)

def Node.decEqCore : (a b : Node) → Decidable (a = b)
  | .const c, .const d =>
      if h : c = d then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .var n T, .var m U =>
      if h : n = m ∧ T = U then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
      else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .boundVar n T, .boundVar m U =>
      if h : n = m ∧ T = U then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
      else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .skolem i cs, .skolem j ds =>
      if h : i = j then
        match Node.decEqArray cs ds with
        | isTrue h₂ => isTrue (h ▸ h₂ ▸ rfl)
        | isFalse h₂ => isFalse fun e => by cases e; exact h₂ rfl
      else isFalse fun e => by cases e; exact h rfl
  | .app o cs, .app p ds =>
      match Op.decEq o p, Node.decEqArray cs ds with
      | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
      | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
      | _, isFalse h => isFalse fun e => by cases e; exact h rfl
  | .const _, .var _ _ | .const _, .boundVar _ _ | .const _, .skolem _ _ | .const _, .app _ _
  | .var _ _, .const _ | .var _ _, .boundVar _ _ | .var _ _, .skolem _ _ | .var _ _, .app _ _
  | .boundVar _ _, .const _ | .boundVar _ _, .var _ _ | .boundVar _ _, .skolem _ _
  | .boundVar _ _, .app _ _
  | .skolem _ _, .const _ | .skolem _ _, .var _ _ | .skolem _ _, .boundVar _ _
  | .skolem _ _, .app _ _
  | .app _ _, .const _ | .app _ _, .var _ _ | .app _ _, .boundVar _ _ | .app _ _, .skolem _ _ =>
      isFalse fun e => by cases e
termination_by a => (sizeOf a, 0)

def Op.decEq : (a b : Op) → Decidable (a = b)
  | .kind k, .kind l =>
      if h : k = l then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl
  | .indexed k is, .indexed l js =>
      if h : k = l ∧ is = js then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
      else isFalse fun e => by cases e; exact h ⟨rfl, rfl⟩
  | .node k f, .node l g =>
      if hk : k = l then
        match Node.decEq f g with
        | isTrue hf => isTrue (hk ▸ hf ▸ rfl)
        | isFalse hf => isFalse fun e => by cases e; exact hf rfl
      else isFalse fun e => by cases e; exact hk rfl
  | .kind _, .indexed _ _ | .kind _, .node _ _
  | .indexed _ _, .kind _ | .indexed _ _, .node _ _
  | .node _ _, .kind _ | .node _ _, .indexed _ _ =>
      isFalse fun e => by cases e
termination_by a => (sizeOf a, 0)

def Node.decEqArray : (a b : Array Node) → Decidable (a = b)
  | ⟨l⟩, ⟨m⟩ =>
      match Node.decEqList l m with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse fun e => by cases e; exact h rfl
termination_by a => (sizeOf a, 0)

def Node.decEqList : (a b : List Node) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match Node.decEq x y, Node.decEqList xs ys with
      | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
      | isFalse h, _ => isFalse fun e => by cases e; exact h rfl
      | _, isFalse h => isFalse fun e => by cases e; exact h rfl
  | [], _ :: _ | _ :: _, [] => isFalse fun e => by cases e
termination_by a => (sizeOf a, 0)

end

instance : DecidableEq Node := Node.decEq
instance : DecidableEq Op := Op.decEq
instance : BEq Node := ⟨fun a b => decide (a = b)⟩
instance : BEq Op := ⟨fun a b => decide (a = b)⟩

namespace Op

def getKind : Op → Kind
  | .kind k => k
  | .indexed k _ => k
  | .node k _ => k

/-- The indices of an indexed operator; empty for other operators. -/
def getIndices : Op → Array Int
  | .indexed _ is => is
  | _ => #[]

end Op

namespace Node

def getKind : Node → Kind
  | .const c => c.kind
  | .var _ _ => .VARIABLE
  | .boundVar _ _ => .BOUND_VARIABLE
  | .skolem _ _ => .SKOLEM
  | .app op _ => op.getKind

/-- The operator of an application (cvc5's `getOperator()`), if any. -/
def getOperator? : Node → Option Op
  | .app op _ => some op
  | _ => none

/-- The children of a node. Constants and variables have none. As in cvc5, the
operator of a parameterized kind is not a child. -/
def getChildren : Node → Array Node
  | .app _ cs => cs
  | _ => #[]

def getNumChildren (n : Node) : Nat := n.getChildren.size

/-- cvc5's `isConst`: a constant, or a constructor applied to constants. -/
def isConst : Node → Bool
  | .const _ => true
  | .app (.node .APPLY_CONSTRUCTOR _) cs => cs.attach.all fun ⟨c, _⟩ => isConst c
  -- a tuple of constants (cvc5's tuples are datatypes), and a singleton set of
  -- a constant (a set value, which cvc5 treats as a constant)
  | .app (.kind k) cs =>
    (k == .TUPLE || k == .TUPLE_UNIT || k == .SET_SINGLETON) && cs.attach.all fun ⟨c, _⟩ => isConst c
  | _ => false

/-- cvc5's `isVar`: a node of metakind `VARIABLE`, so a free or bound variable, or
a skolem. -/
def isVar : Node → Bool
  | .var _ _ | .boundVar _ _ | .skolem _ _ => true
  | _ => false

/-- The Boolean value of a `CONST_BOOLEAN` node. -/
def getConstBoolean? : Node → Option Bool
  | .const (.boolean b) => some b
  | _ => none

/-! ## Construction, after `NodeManager::mk*` -/

def mkConst (c : Const) : Node := .const c
def mkVar (name : String) (type : TypeNode) : Node := .var name type
def mkBoundVar (name : String) (type : TypeNode) : Node := .boundVar name type
def mkSkolem (id : SkolemId) (cacheVals : Array Node) : Node := .skolem id cacheVals
/-- The purification skolem of `t` (`SkolemManager::mkPurifySkolem`). -/
def mkPurifySkolem (t : Node) : Node := .skolem .PURIFY #[t]
def mkNode (k : Kind) (children : Array Node) : Node := .app (.kind k) children
def mkIndexedNode (k : Kind) (indices : Array Int) (children : Array Node) : Node :=
  .app (.indexed k indices) children

/-- The fields of a tuple, in order. -/
def tupleElems? : Node → Option (List Node)
  | .app (.kind .TUPLE_UNIT) ⟨[]⟩ => some []
  | .app (.kind .TUPLE) ⟨[a, r]⟩ => (a :: ·) <$> tupleElems? r
  | _ => none

def mkTupleNode (es : List Node) : Node :=
  es.foldr (fun a r => mkNode .TUPLE #[a, r]) (mkNode .TUPLE_UNIT #[])

def mkTrue : Node := .const (.boolean true)
def mkFalse : Node := .const (.boolean false)
def mkBool (b : Bool) : Node := .const (.boolean b)

/-- Whether `v` is a variable of the quantified formulas the theory of strings
makes (`SkolemCache::mkIndexVar`, `mkLengthVar`: reserved names). -/
def isInternalVar : Node → Bool
  | .boundVar x _ => x == "@var.str_index" || x == "@var.str_length"
  | _ => false

/-- `(forall vs body)`, as the theory of strings makes it
(`BoundedIntegers::mkBoundedForall`). -/
def mkBoundedForall (vs : Array Node) (body : Node) : Node :=
  mkNode .FORALL #[mkNode .BOUND_VAR_LIST vs, body]

/-- `QuantAttributes::isQuantBounded`: cvc5 marks these formulas by an
attribute; their variables, whose names CPC's rules fix, say the same. -/
def isBoundedForall : Node → Bool
  | .app (.kind .FORALL) #[.app (.kind .BOUND_VAR_LIST) vs, _] => !vs.isEmpty && vs.all isInternalVar
  | _ => false

def notNode (n : Node) : Node := mkNode .NOT #[n]
def eqNode (a b : Node) : Node := mkNode .EQUAL #[a, b]
def andNode (a b : Node) : Node := mkNode .AND #[a, b]
def orNode (a b : Node) : Node := mkNode .OR #[a, b]
def iteNode (c t e : Node) : Node := mkNode .ITE #[c, t, e]
def extractNode (hi lo : Int) (x : Node) : Node :=
  mkIndexedNode .BITVECTOR_EXTRACT #[hi, lo] #[x]
def applyUF (f : Node) (args : Array Node) : Node := .app (.node .APPLY_UF f) args
def forallNode (vars : Array Node) (body : Node) : Node :=
  mkNode .FORALL #[mkNode .BOUND_VAR_LIST vars, body]
def existsNode (vars : Array Node) (body : Node) : Node :=
  mkNode .EXISTS #[mkNode .BOUND_VAR_LIST vars, body]

/-- The conjuncts of `n`: the conjuncts of a conjunction, flattened, without
`true`; any other node is its own conjunct. -/
def conjuncts : Node → List Node
  | .app (.kind .AND) cs => cs.attach.toList.flatMap fun ⟨c, _⟩ => conjuncts c
  | .const (.boolean true) => []
  | n => [n]
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- The conjuncts of `n`, then `acc`. -/
private def conjunctsInto : Node → List Node → List Node
  | .app (.kind .AND) cs, acc => cs.attach.foldr (fun ⟨c, _⟩ acc => conjunctsInto c acc) acc
  | .const (.boolean true), acc => acc
  | n, acc => n :: acc
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

private theorem conjunctsInto_eq (n : Node) (acc : List Node) :
    conjunctsInto n acc = conjuncts n ++ acc := by
  fun_induction conjuncts n generalizing acc with
  | case1 cs ih =>
    rw [conjunctsInto, ← Array.foldr_toList]
    have key : ∀ (l : List {c // c ∈ cs}) (acc : List Node),
        l.foldr (fun ⟨c, _⟩ acc => conjunctsInto c acc) acc =
          (l.flatMap fun ⟨c, _⟩ => conjuncts c) ++ acc := by
      intro l acc
      induction l with
      | nil => rfl
      | cons c l hl => simp [hl, ih c.1 c.2]
    exact key _ _
  | case2 => simp [conjunctsInto]
  | case3 n h₁ h₂ => simp [conjunctsInto]

private def conjunctsFast (n : Node) : List Node := conjunctsInto n []

/-- Compiled code collects the conjuncts in one list: `flatMap` copies them once
for each conjunction they are below, which is quadratic in deep ones. -/
@[csimp] private theorem conjuncts_eq_fast : @conjuncts = @conjunctsFast := by
  funext n; simp [conjunctsFast, conjunctsInto_eq]

/-- Every conjunction of `n`, at the conjunction levels, has at least two
conjuncts (as a conjunction must, to translate). -/
def andShapeOk : Node → Bool
  | .app (.kind .AND) cs => 2 ≤ cs.size && cs.attach.all fun ⟨c, _⟩ => andShapeOk c
  | _ => true
termination_by n => sizeOf n
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- Whether `n` is a conjunction `(and …)`. -/
def isAndApp : Node → Bool
  | .app (.kind .AND) _ => true
  | _ => false

end Node

end Telos
