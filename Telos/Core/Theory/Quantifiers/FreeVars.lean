import Telos.Core.Node.NodeEq
import Telos.Core.Node.CheckedType
import Std.Data.HashSet

/-!
# Checking for absent bound variables

Visit each node once in its binding context. Variables are identified by name
and their native type. The arguments of a quantifier skolem (its source)
and of a regular expression unfolding's component must also be closed, so the
scan checks them in a fresh scope.

`closed`, the scan in the empty scope, is how the solver checks that its
conflicts' literals have no free variables, as Logos's checker asks of each
assumption (`__eo_is_closed`), on the nodes.
-/

namespace Telos.QuantFreeVars

open Node

structure BinderKey where
  name : String
  /-- Only non-variables use the absent sort. -/
  sort : Option TypeNode
  deriving DecidableEq

instance : BEq BinderKey := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq BinderKey where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl
@[noinline] private def hashBinderKey (k : BinderKey) : UInt64 :=
  mixHash (hash k.name) (hash k.sort)

instance : Hashable BinderKey := ⟨hashBinderKey⟩
instance : LawfulHashable BinderKey where
  hash_eq {_ _} h := congrArg (Hashable.hash : BinderKey → UInt64) (eq_of_beq h)

def isBoundVar : Node → Bool
  | .boundVar .. => true
  | _ => false

def binderKey : Node → BinderKey
  | .boundVar x T => ⟨x, some T⟩
  | _ => ⟨"", none⟩

inductive Scope where
  | excluding (vars localVars : Std.HashSet BinderKey)
  | bound (vars : Std.HashSet BinderKey)
  /-- Only the targets must be bound. Extend the scope under each binder. -/
  | avoiding (targets boundVars : Std.HashSet BinderKey)

def Scope.accepts : Scope → BinderKey → Bool
  | .excluding vs localVars, v => !vs.contains v || localVars.contains v
  | .bound vs, v => vs.contains v
  | .avoiding targets vs, v => !targets.contains v || vs.contains v

def Scope.bind : Scope → List Node → Scope
  | s@(.excluding ..), _ => s
  | .bound vs, bs => .bound (vs ∪ Std.HashSet.ofList (bs.map binderKey))
  | .avoiding ts vs, bs => .avoiding ts (vs ∪ Std.HashSet.ofList (bs.map binderKey))

/-- Kinds encoded with an implicit, sort-dependent list terminator. -/
def _root_.Telos.Kind.hasTypedList : Kind → Bool
  | .ADD | .MULT | .BITVECTOR_CONCAT | .BITVECTOR_AND | .BITVECTOR_OR | .BITVECTOR_XOR
  | .BITVECTOR_ADD | .BITVECTOR_MULT | .STRING_CONCAT | .DISTINCT => true
  | _ => false

def _root_.Telos.Kind.hasFixedList : Kind → Bool
  | .AND | .OR | .REGEXP_CONCAT | .REGEXP_INTER | .REGEXP_UNION => true
  | _ => false

def _root_.Telos.Kind.isRightAssocNil (k : Kind) : Bool :=
  k.hasFixedList || (k.hasTypedList && k != .DISTINCT)

/-- Only a typed list needs the first operand's sort. The other
arguments are scanned for free variables in the usual way. -/
def firstChecked (cs : Array Node) : Option TypeNode := cs[0]?.bind checkedType

def acceptsHead : Kind → TypeNode → Bool
  | .ADD, .integer | .ADD, .real | .MULT, .integer | .MULT, .real => true
  | .STRING_CONCAT, .string => true
  | .STRING_CONCAT, t@(.sequence _) | .DISTINCT, t => t.valid
  | .BITVECTOR_CONCAT, .bitVector _ | .BITVECTOR_AND, .bitVector _
  | .BITVECTOR_OR, .bitVector _ | .BITVECTOR_XOR, .bitVector _
  | .BITVECTOR_ADD, .bitVector _ | .BITVECTOR_MULT, .bitVector _ => true
  | _, _ => false

/-- Check the child count for an ordinary application. Lists and indexed
operators have their own checks. `fixedArityOk_eq` in the verification project
relates this table to `kindOp`. -/
def fixedArityOk (k : Kind) (n : Nat) : Bool :=
  match k with
  | .TUPLE_UNIT | .REGEXP_NONE | .REGEXP_ALL | .REGEXP_ALLCHAR => n == 0
  | .NOT | .NEG | .ABS | .TO_REAL | .TO_INTEGER | .IS_INTEGER | .POW2 | .INTS_LOG2
  | .INTS_ISPOW2 | .STRING_LENGTH | .STRING_IS_DIGIT | .STRING_ITOS | .STRING_STOI
  | .STRING_TO_CODE | .STRING_FROM_CODE | .STRING_TO_LOWER | .STRING_TO_UPPER
  | .STRING_REV | .SEQ_UNIT | .STRING_TO_REGEXP | .REGEXP_STAR | .REGEXP_PLUS
  | .REGEXP_OPT | .REGEXP_COMPLEMENT | .SET_SINGLETON | .SET_CHOOSE | .SET_IS_EMPTY
  | .SET_IS_SINGLETON | .BITVECTOR_UBV_TO_INT | .BITVECTOR_SBV_TO_INT | .BITVECTOR_NOT
  | .BITVECTOR_NEG | .BITVECTOR_REDOR | .BITVECTOR_REDAND | .BITVECTOR_NEGO
  | .BITVECTOR_SIZE => n == 1
  | .EQUAL | .TUPLE | .IMPLIES | .XOR | .SUB | .DIVISION | .INTS_DIVISION
  | .INTS_MODULUS | .DIVISION_TOTAL | .INTS_DIVISION_TOTAL | .INTS_MODULUS_TOTAL | .LT
  | .LEQ | .GT | .GEQ | .DIVISIBLE | .SELECT | .STRING_CHARAT | .STRING_CONTAINS
  | .STRING_LT | .STRING_LEQ | .STRING_PREFIX | .STRING_SUFFIX | .SEQ_NTH
  | .STRING_IN_REGEXP | .REGEXP_DIFF | .REGEXP_RANGE | .SET_UNION | .SET_INTER
  | .SET_MINUS | .SET_MEMBER | .SET_SUBSET | .SET_INSERT | .BITVECTOR_NAND
  | .BITVECTOR_NOR | .BITVECTOR_XNOR | .BITVECTOR_COMP | .BITVECTOR_SUB
  | .BITVECTOR_UDIV | .BITVECTOR_UREM | .BITVECTOR_SDIV | .BITVECTOR_SREM
  | .BITVECTOR_SMOD | .BITVECTOR_SHL | .BITVECTOR_LSHR | .BITVECTOR_ASHR
  | .BITVECTOR_ULT | .BITVECTOR_ULE | .BITVECTOR_UGT | .BITVECTOR_UGE | .BITVECTOR_SLT
  | .BITVECTOR_SLE | .BITVECTOR_SGT | .BITVECTOR_SGE | .BITVECTOR_ULTBV
  | .BITVECTOR_SLTBV | .BITVECTOR_UADDO | .BITVECTOR_SADDO | .BITVECTOR_UMULO
  | .BITVECTOR_SMULO | .BITVECTOR_USUBO | .BITVECTOR_SSUBO | .BITVECTOR_SDIVO => n == 2
  | .ITE | .STRING_SUBSTR | .STRING_UPDATE | .STRING_INDEXOF | .STRING_INDEXOF_RE
  | .STRING_REPLACE | .STRING_REPLACE_ALL | .STRING_REPLACE_RE | .STRING_REPLACE_RE_ALL
  | .STORE | .BITVECTOR_ITE => n == 3
  | _ => false

/-- During substitution the rebuilt application must preserve the
implicit sort. A scan of a single application needs no second operand list. -/
def kindOk (k : Kind) (cs : Array Node) (other : Option (Array Node) := none) : Bool :=
  if k.hasTypedList then
    2 ≤ cs.size && (firstChecked cs).any fun t =>
      acceptsHead k t && other.all (fun ds => firstChecked ds == some t)
  else if k.hasFixedList then 2 ≤ cs.size
  else fixedArityOk k cs.size

/-- Check only the number of integer indices and children. -/
def indexedOk : Kind → List Int → Nat → Bool
  | .BITVECTOR_EXTRACT, [_, _], 1 | .REGEXP_LOOP, [_, _], 1
  | .REGEXP_REPEAT, [_], 1 | .INT_TO_BITVECTOR, [_], 1
  | .TUPLE_SELECT, [_], 1 | .TUPLE_UPDATE, [_], 2
  | .BITVECTOR_REPEAT, [_], 1 | .BITVECTOR_ZERO_EXTEND, [_], 1
  | .BITVECTOR_SIGN_EXTEND, [_], 1 | .BITVECTOR_ROTATE_LEFT, [_], 1
  | .BITVECTOR_ROTATE_RIGHT, [_], 1 => true
  | _, _, _ => false

def constOk : Const → Bool
  | .dtCons (.datatype ..) _ | .dtSel (.datatype ..) _ _ => true
  | .dtCons .. | .dtSel .. => false
  | _ => true

def binderOk : List Node → Bool
  | .app (.kind .BOUND_VAR_LIST) vs :: _ :: rest => rest.length ≤ 1 && vs.toList.all isBoundVar
  | _ => false

def nodeOpOk (op : Kind) (f : Node) (size : Nat) : Bool :=
  match op with
  | .APPLY_UF =>
    match f with
    | .var .. | .boundVar .. => 1 ≤ size
    | _ => size == 1
  | .APPLY_CONSTRUCTOR => true
  | .APPLY_SELECTOR | .APPLY_TESTER => size == 1
  | .APPLY_UPDATER => size == 2
  | _ => false

def appChildren (op : Op) (cs : Array Node) :
    List {c : Node // sizeOf c < sizeOf (Node.app op cs)} :=
  cs.attach.toList.map fun ⟨c, h⟩ => ⟨c, by
    have := Array.sizeOf_lt_of_mem h
    simp [Node.app.sizeOf_spec]
    omega⟩

def skolemChildren (id : SkolemId) (cs : Array Node) :
    List {c : Node // sizeOf c < sizeOf (Node.skolem id cs)} :=
  cs.attach.toList.map fun ⟨c, h⟩ => ⟨c, by
    have := Array.sizeOf_lt_of_mem h
    simp [Node.skolem.sizeOf_spec]
    omega⟩

/-- The nodes to inspect, and `none` for a form the scan does not support. -/
def children (scope : Scope) : (n : Node) → Option (List {c : Node // sizeOf c < sizeOf n})
  | .const c => if constOk c then some [] else none
  | .var .. => some []
  | v@(.boundVar ..) => if scope.accepts (binderKey v) then some [] else none
  | .skolem id cs =>
    if cs.size == id.numCacheVals then some (skolemChildren id cs) else none
  | .app (.kind k) cs =>
    let args := appChildren (.kind k) cs
    if k == .FORALL || k == .EXISTS then
      if binderOk cs.toList then some ((args.drop 1).take 1) else none
    else if kindOk k cs then some args else none
  | .app (.indexed k is) cs =>
    if indexedOk k is.toList cs.size then some (appChildren (.indexed k is) cs)
    else none
  | .app (.node k f) cs =>
    if nodeOpOk k f cs.size then
      some (⟨f, by simp [Node.app.sizeOf_spec, Op.node.sizeOf_spec]; omega⟩ :: appChildren (.node k f) cs)
    else none

def childScope? (scope : Scope) : Node → Option Scope
  | .skolem id _ =>
    if id == .QUANTIFIERS_SKOLEMIZE || id == .RE_UNFOLD_POS_COMPONENT then some (.bound {}) else none
  | .app (.kind k) cs => match scope, cs.toList with
    | .bound _, .app (.kind .BOUND_VAR_LIST) bs :: _
    | .avoiding .., .app (.kind .BOUND_VAR_LIST) bs :: _ =>
      if k == .FORALL || k == .EXISTS then some (scope.bind bs.toList) else none
    | _, _ => none
  | _ => none

def scan (scope : Scope) (n : Node) : Bool :=
  match children scope n with
  | none => false
  | some cs => cs.all (fun c => scan ((childScope? scope n).getD scope) c.1)
termination_by sizeOf n
decreasing_by exact c.2

private abbrev Cache (scope : Scope) := PtrMemo (scan scope)

private instance (scope : Scope) (n : Node) : Inhabited {b // b = scan scope n} :=
  ⟨⟨_, rfl⟩⟩

private abbrev AllResult (scope : Scope) {n : Node}
    (args : List {c : Node // sizeOf c < sizeOf n}) :=
  {b // b = args.all (fun c => scan scope c.1)}

private instance (scope : Scope) (n : Node) (args : List {c : Node // sizeOf c < sizeOf n}) :
    Inhabited (AllResult scope args) := ⟨⟨_, rfl⟩⟩

private partial def scanM (scope : Scope) (n : Node) :
    StateM (Cache scope) {b // b = scan scope n} :=
  PtrMemo.memo id (fun c f => f c) n (Node.same n) fun _ => do
    match h : children scope n with
    | none => pure ⟨false, by rw [scan, h]⟩
    | some cs =>
      let next := (childScope? scope n).getD scope
      let visit (c : Node) : StateM (Cache scope) {b // b = scan next c} :=
        match ht : childScope? scope n with
        | none => do
          let ⟨b, hb⟩ ← scanM scope c
          pure ⟨b, by simp [next, ht, hb]⟩
        | some s =>
          let ⟨b, hb⟩ := (scanM s c).run' {}
          pure ⟨b, by simp [next, ht, hb]⟩
      let rec all : (args : List {c : Node // sizeOf c < sizeOf n}) →
          StateM (Cache scope) (AllResult next args)
        | [] => pure ⟨true, rfl⟩
        | c :: args => do
          let ⟨ok, hc⟩ ← visit c.1
          if h : ok = true then
            let ⟨r, hr⟩ ← all args
            pure ⟨r, by rw [List.all_cons, ← hc, h, hr]; rfl⟩
          else
            pure ⟨false, by rw [List.all_cons, ← hc, Bool.eq_false_iff.mpr h]; rfl⟩
      let ⟨r, hr⟩ ← all cs
      pure ⟨r, by rw [scan, h, hr]⟩

private def scanCached (scope : Scope) (n : Node) : Bool :=
  ((scanM scope n).run' {}).1

@[csimp] private theorem scan_csimp : @scan = @scanCached :=
  funext fun scope => funext fun n => ((scanM scope n).run' {}).2.symm

/-- Whether Logos's occurrence check will find none of these variables. -/
def check (removed : Std.HashSet BinderKey) (n : Node) : Bool :=
  scan (.excluding removed {}) n

/-- The same check, allowing the local binders of one disjunct. -/
def checkExcept (vars localVars : Std.HashSet BinderKey) (n : Node) : Bool :=
  scan (.excluding vars localVars) n

/-- No free occurrence of a target variable. Bound occurrences are allowed. -/
def noFree (targets : Std.HashSet BinderKey) (n : Node) : Bool :=
  scan (.avoiding targets {}) n

/-- The node has no free variables: Logos's `__eo_is_closed` finds its CPC term
closed (`QuantFreeVars.closed_sound`). -/
def closed (n : Node) : Bool :=
  scan (.bound {}) n

end Telos.QuantFreeVars
